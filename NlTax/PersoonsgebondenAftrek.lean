import NlTax.Box1.Tarief

/-!
# Personal deductions: the persoonsgebonden aftrek (hoofdstuk 6 Wet IB 2001)

How much someone can deduct for alimony, care costs and gifts. `NlTax.Inkomstenbelasting` then
subtracts it from the income of box 1, box 3 and box 2 (art. 6.2).

In this file
1. The figures of the year: `p2027`, `p2026` and `p2025`.
2. Onderhoudsverplichtingen, such as partner alimony (art. 6.3).
3. Specifieke zorgkosten: the amount per kind of cost (art. 6.17; UR IB 2001 art. 37 and 38), the
   increase of 40% or 113% (art. 6.19) and the threshold (art. 6.20).
4. Weekenduitgaven, the cost of having a disabled person at home (art. 6.26; UR IB 2001 art. 40).
5. Giften: periodieke giften (art. 6.38), andere giften (art. 6.39), volunteers (art. 6.36) and the
   extra 25% for cultural institutions (art. 6.39a).
6. The total with what earlier years left (art. 6.1), the split between partners (art. 2.17) and
   what is left for next year.

How to use it
* Every income test uses the verzamelinkomen before this aftrek, so nothing is circular
  (`NlTax.Inkomstenbelasting.drempelinkomen`).
* With a partner all year (or by the choice of art. 2.17 lid 7), every amount and the
  verzamelinkomen are the sum of both partners. Otherwise each person is computed alone.
* Amounts are never negative, belong to the year in which they were paid (art. 6.40) and are net of
  reimbursements received or obtainable (art. 6.1 lid 1 a: «drukkende»).

Left out (the caller decides these facts)
* What qualifies: care costs (art. 6.16 to 6.18), family duties (art. 6.3 to 6.7), institutions,
  deeds and receipts (art. 6.32 to 6.39), which diets overlap.
* Procedure (art. 6.2a), the order of art. 6.2 lid 5, repayments (art. 3.139, box 1 income),
  foreign taxpayers, and the tegemoetkoming specifieke zorgkosten.
* Two ended items that survive only for old cases: scholingsuitgaven for study years up to
  2014/2015 (art. 10a.16) and losses on durfkapitaal loans from before 2011 (art. 10a.9 lid 2).

Open legal questions (the docstring named gives the choice made)
* How the € 1.250 is divided between periodieke and andere giften (`verhogingAndereGiften`).
* The 10% maximum with a negative verzamelinkomen (`aftrekAndereGiften`).
* Whether «naar tijdsgelang» means days or months (`naarTijdsgelang`).
* When two diets partly overlap (`dieetkosten`).

Rounding: hoofdstuk 6 has none, except UR IB 2001 art. 40 lid 2 (`weekenduitgavenHelft`).

Quotes and amounts in the docstrings are those of 2026, unless another year is named.
-/

namespace NlTax.PersoonsgebondenAftrek

/-! ## 1. The figures of the year -/

/-- The diets of the table of UR IB 2001 art. 37 lid 1 (text 2026). In the 2025 and 2026 tables
the amount depends only on the diet, not on the disease. The caller checks that the table lists
the diet for the person's disease. -/
@[artikel "UR IB 2001" "37 lid 1"]
inductive Dieet where
  | energieverrijktEiwitverrijkt
  | energieverrijkt
  | eiwitverrijkt
  | lactosebeperkt
  | glutenvrij
  | glutenvrijLactosebeperkt
  /-- Short bowel syndroom. -/
  | energieverrijktMctVetverrijkt
  | fodmapBeperkt
  | eiwitverrijktSterkZoutbeperkt
  | energieverrijktEiwitverrijktLactosebeperkt
  /-- «fyto/plantensterolenverrijkt bij verzadigd vetbeperkt» (hypercholesterolemie). -/
  | plantensterolenverrijkt
  | vetbeperktMctVetverrijkt
  | galactosebeperkt
  | sucrosebeperktMaltosebeperkt
  /-- PKU, hyperlysinemie. -/
  | sterkEiwitbeperkt
  /-- Glycogeenstapelingsziekte. -/
  | sucroseFructoseLactoseEnVetbeperkt
  /-- «sterk koolhydraatbeperkt zonder energiebeperking» (insulineresistentie). -/
  | sterkKoolhydraatbeperkt
  /-- Sitosterolemie; not in the 2025 table. -/
  | sitosterolenbeperkt
  /-- Ziekte van Refsum, AMACR, RCDP; not in the 2025 table. -/
  | fytaanzuurbeperkt
  | sterkZoutbeperkt
  | koemelkeiwitvrij
  | kippeneiEiwitvrij
  | tarwevrij
  | tarwevrijKippeneiEiwitvrij
  | koemelkeiwitvrijKippeneiEiwitvrij
  | koemelkeiwitvrijSojaEiwitvrij
  | koemelkeiwitvrijKippeneiEiwitvrijSojaEiwitvrij
  | koemelkeiwitvrijKippeneiEiwitvrijSojaEiwitvrijTarwevrij
  | koemelkeiwitvrijGlutenvrij
  /-- «eiwitverrijkt in combinatie met sterk (LCT-)vetbeperkt en MCT-vetverrijkt»
  (lymfelekkage). -/
  | eiwitverrijktSterkVetbeperktMctVetverrijkt
  /-- «sterk koolhydraatbeperkt in combinatie met eiwitbeperkt en vetverrijkt» (epilepsie). -/
  | sterkKoolhydraatbeperktEiwitbeperktVetverrijkt

/-- The year-dependent figures of hoofdstuk 6 and its regulation. Amounts the law never indexes
(the € 60, 1%, 10%, 25% and € 1.250 for gifts; the 40% and 113%; the 1%, 2% and 3% for
gezinshulp) stand in the functions. -/
@[modelkeuze "bundel van de jaarafhankelijke bedragen van hoofdstuk 6 en de uitvoeringsregeling"]
structure Parameters where
  /-- Per kilometre by car (2026: 0,25). -/
  kilometerbedrag : Euro
  /-- The fixed transport amount for who cannot walk more than 100 metres (925 per year). -/
  vervoerLoopbeperking : Euro
  /-- Gezinshulp: up to this verzamelinkomen no threshold (2026: 39.701). -/
  gezinshulpGrens1 : Euro
  /-- Gezinshulp: up to this verzamelinkomen 1% (2026: 59.549). -/
  gezinshulpGrens2 : Euro
  /-- Gezinshulp: up to this verzamelinkomen 2%, above it 3% (2026: 79.387). -/
  gezinshulpGrens3 : Euro
  /-- The amount of each diet for a full year. -/
  dieetbedrag : Dieet → Euro
  /-- Extra clothing and bedding: the normal amount (2026: 330). -/
  kledingbedrag : Euro
  /-- Extra clothing and bedding: costs above this give the higher amount (2026: 660). -/
  kledinggrens : Euro
  /-- Extra clothing and bedding: the higher amount (2026: 825). -/
  kledingbedragHoog : Euro
  /-- Up to this verzamelinkomen the care costs are increased (2026: 41.123). -/
  verhogingsgrens : Euro
  /-- Care costs threshold: up to this verzamelinkomen a fixed amount (2026: 9.680). -/
  drempelgrens : Euro
  /-- The fixed threshold amount (2026: 166). -/
  drempelbedrag : Euro
  /-- The same limit for partners together (2026: 19.360). -/
  drempelgrensPartners : Euro
  /-- The fixed threshold amount for partners together (2026: 332). -/
  drempelbedragPartners : Euro
  /-- Care costs threshold: above this verzamelinkomen the higher percentage (2026: 51.411). -/
  drempelgrensHoog : Euro
  /-- The percentage up to `drempelgrensHoog` (1,65%). -/
  drempelpercentage : ℚ
  /-- The percentage above `drempelgrensHoog` (5,75%). -/
  drempelpercentageHoog : ℚ
  /-- Weekenduitgaven per day of care (13). -/
  weekendDagbedrag : Euro
  /-- The most that counts of the periodieke giften in a year (1.500.000). -/
  maximumPeriodiekeGiften : Euro
  /-- Periodieke giften under an obligation from before 4 October 2022 count without that maximum:
  true through 2026, false from 2027. -/
  oudeVerplichtingZonderMaximum : Bool

attribute [artikel "Wet IB 2001" "6.17 lid 6 a, 6.36 lid 2; UR IB 2001 40 lid 1 b"]
  Parameters.kilometerbedrag
attribute [artikel "Wet IB 2001" "6.17 lid 7"] Parameters.vervoerLoopbeperking
attribute [artikel "Wet IB 2001" "6.17 lid 3"] Parameters.gezinshulpGrens1
  Parameters.gezinshulpGrens2 Parameters.gezinshulpGrens3
attribute [artikel "UR IB 2001" "37 lid 1"] Parameters.dieetbedrag
attribute [artikel "UR IB 2001" "38 lid 1"] Parameters.kledingbedrag Parameters.kledinggrens
  Parameters.kledingbedragHoog
attribute [artikel "Wet IB 2001" "6.19 lid 1 met 2.10a lid 1"] Parameters.verhogingsgrens
attribute [artikel "Wet IB 2001" "6.20 lid 1"] Parameters.drempelgrens Parameters.drempelbedrag
  Parameters.drempelgrensHoog Parameters.drempelpercentage Parameters.drempelpercentageHoog
attribute [artikel "Wet IB 2001" "6.20 lid 2"] Parameters.drempelgrensPartners
  Parameters.drempelbedragPartners
attribute [artikel "UR IB 2001" "40 lid 1 a"] Parameters.weekendDagbedrag
attribute [artikel "Wet IB 2001" "6.38 lid 4"] Parameters.maximumPeriodiekeGiften
attribute [artikel "Belastingplan 2023" "LIIa"] Parameters.oudeVerplichtingZonderMaximum

/-- The diet amounts for 2026 (Stcrt. 2025, 42873).

«De extra kosten van een op voorschrift van een arts of een diëtist gehouden dieet [...] worden
bepaald aan de hand van de navolgende tabel:» -/
@[artikel "UR IB 2001" "37 lid 1 (tekst per 2026-01-01)"]
def dieetbedrag2026 : Dieet → Euro
  | .energieverrijktEiwitverrijkt => 1050
  | .energieverrijkt => 850
  | .eiwitverrijkt => 400
  | .lactosebeperkt => 250
  | .glutenvrij => 900
  | .glutenvrijLactosebeperkt => 1100
  | .energieverrijktMctVetverrijkt => 2900
  | .fodmapBeperkt => 1200
  | .eiwitverrijktSterkZoutbeperkt => 450
  | .energieverrijktEiwitverrijktLactosebeperkt => 1100
  | .plantensterolenverrijkt => 150
  | .vetbeperktMctVetverrijkt => 1250
  | .galactosebeperkt => 250
  | .sucrosebeperktMaltosebeperkt => 200
  | .sterkEiwitbeperkt => 4100
  | .sucroseFructoseLactoseEnVetbeperkt => 350
  | .sterkKoolhydraatbeperkt => 600
  | .sitosterolenbeperkt => 1600
  | .fytaanzuurbeperkt => 150
  | .sterkZoutbeperkt => 50
  | .koemelkeiwitvrij => 250
  | .kippeneiEiwitvrij => 150
  | .tarwevrij => 900
  | .tarwevrijKippeneiEiwitvrij => 1000
  | .koemelkeiwitvrijKippeneiEiwitvrij => 300
  | .koemelkeiwitvrijSojaEiwitvrij => 550
  | .koemelkeiwitvrijKippeneiEiwitvrijSojaEiwitvrij => 700
  | .koemelkeiwitvrijKippeneiEiwitvrijSojaEiwitvrijTarwevrij => 1500
  | .koemelkeiwitvrijGlutenvrij => 1050
  | .eiwitverrijktSterkVetbeperktMctVetverrijkt => 1350
  | .sterkKoolhydraatbeperktEiwitbeperktVetverrijkt => 350

/-- The diet amounts for 2025 (Stcrt. 2023, 34571). The two diets that only the 2026 table lists
are nil: «Voor overige diëten worden de extra kosten gesteld op nihil.» Two rows that only the
2025 table had are left out: «met vitaminepreparaat», € 1.450 and € 550. -/
@[artikel "UR IB 2001" "37 lid 1 (tekst per 2025-01-01)"]
def dieetbedrag2025 : Dieet → Euro
  | .energieverrijktEiwitverrijkt => 650
  | .energieverrijkt => 500
  | .eiwitverrijkt => 300
  | .lactosebeperkt => 200
  | .glutenvrij => 1200
  | .glutenvrijLactosebeperkt => 1350
  | .energieverrijktMctVetverrijkt => 1350
  | .fodmapBeperkt => 1350
  | .eiwitverrijktSterkZoutbeperkt => 900
  | .energieverrijktEiwitverrijktLactosebeperkt => 750
  | .plantensterolenverrijkt => 450
  | .vetbeperktMctVetverrijkt => 1350
  | .galactosebeperkt => 400
  | .sucrosebeperktMaltosebeperkt => 200
  | .sterkEiwitbeperkt => 3450
  | .sucroseFructoseLactoseEnVetbeperkt => 250
  | .sterkKoolhydraatbeperkt => 1300
  | .sitosterolenbeperkt => 0
  | .fytaanzuurbeperkt => 0
  | .sterkZoutbeperkt => 300
  | .koemelkeiwitvrij => 550
  | .kippeneiEiwitvrij => 100
  | .tarwevrij => 1200
  | .tarwevrijKippeneiEiwitvrij => 1200
  | .koemelkeiwitvrijKippeneiEiwitvrij => 600
  | .koemelkeiwitvrijSojaEiwitvrij => 950
  | .koemelkeiwitvrijKippeneiEiwitvrijSojaEiwitvrij => 1000
  | .koemelkeiwitvrijKippeneiEiwitvrijSojaEiwitvrijTarwevrij => 2000
  | .koemelkeiwitvrijGlutenvrij => 1700
  | .eiwitverrijktSterkVetbeperktMctVetverrijkt => 1350
  | .sterkKoolhydraatbeperktEiwitbeperktVetverrijkt => 1050

/-- The 2026 figures (Stcrt. 2025, 40487 and 42873). The limit of the increase is the first limit of
the table of art. 2.10a (€ 41.123), for everyone.

The € 0,25 per kilometre came later and works back to 1 January 2026. Until then the text said
€ 0,23. Belastingplan 2027 (Stb. 2026, 484), art. I onderdeel H: «In artikel 6.17, zesde lid,
onderdeel a, wordt «€ 0,23» vervangen door «€ 0,25».» Onderdeel I does the same in art. 6.36 lid 2.
Art. LXIII lid 1 a lets both «terugwerken tot en met 1 januari 2026». For the weekenduitgaven:
Stcrt. 2026, 43531, art. I onderdeel D 2 and art. XXIII lid 1 a. -/
@[artikel "Wet IB 2001" "6.17, 6.19, 6.20, 6.38 (2026); UR IB 2001 37, 38, 40 (2026)"]
def p2026 : Parameters where
  kilometerbedrag := 0.25
  vervoerLoopbeperking := 925
  gezinshulpGrens1 := 39701
  gezinshulpGrens2 := 59549
  gezinshulpGrens3 := 79387
  dieetbedrag := dieetbedrag2026
  kledingbedrag := 330
  kledinggrens := 660
  kledingbedragHoog := 825
  verhogingsgrens := Box1.tarief2026Voor1946.grensEersteSchijf
  drempelgrens := 9680
  drempelbedrag := 166
  drempelgrensPartners := 19360
  drempelbedragPartners := 332
  drempelgrensHoog := 51411
  drempelpercentage := pct 1.65
  drempelpercentageHoog := pct 5.75
  weekendDagbedrag := 13
  maximumPeriodiekeGiften := 1500000
  oudeVerplichtingZonderMaximum := true

/-- The 2025 figures, all law (text in force on 1 January 2025). -/
@[artikel "Wet IB 2001" "6.17, 6.19, 6.20, 6.38 (2025); UR IB 2001 37, 38, 40 (2025)"]
def p2025 : Parameters where
  kilometerbedrag := 0.23
  vervoerLoopbeperking := 925
  gezinshulpGrens1 := 39102
  gezinshulpGrens2 := 58650
  gezinshulpGrens3 := 78189
  dieetbedrag := dieetbedrag2025
  kledingbedrag := 340
  kledinggrens := 680
  kledingbedragHoog := 850
  verhogingsgrens := Box1.tarief2025Voor1946.grensEersteSchijf
  drempelgrens := 9534
  drempelbedrag := 164
  drempelgrensPartners := 19068
  drempelbedragPartners := 328
  drempelgrensHoog := 50635
  drempelpercentage := pct 1.65
  drempelpercentageHoog := pct 5.75
  weekendDagbedrag := 13
  maximumPeriodiekeGiften := 1500000
  oudeVerplichtingZonderMaximum := true

/-- The 2027 figures: those of 2026, except the ones listed.

Art. 6.17 lid 3 and 6.20: Stcrt. 2026, 43889, art. I onderdelen Y en Z. The limit of the increase is
the first limit of the 2027 table of art. 2.10a (€ 41.763). Weekend care, UR IB 2001 art. 40
lid 1 a: «wordt ‘€ 13’ vervangen door ‘€ 14’» (Stcrt. 2026, 43531, art. I onderdeel D 1), from 2027
only. The diets of UR IB 2001 art. 37 keep the amounts of 2026. Belastingplan 2023 art. LIIa, on
gifts under an old obligation, holds «tot en met 31 december 2026». -/
@[artikel "Wet IB 2001" "6.17, 6.19, 6.20, 6.38 (2027); UR IB 2001 37, 38, 40 (2027)"]
def p2027 : Parameters :=
  { p2026 with
    gezinshulpGrens1 := 40319
    gezinshulpGrens2 := 60475
    gezinshulpGrens3 := 80622
    verhogingsgrens := Box1.tarief2027Voor1946.grensEersteSchijf
    drempelgrens := 9831
    drempelbedrag := 168
    drempelgrensPartners := 19662
    drempelbedragPartners := 336
    drempelgrensHoog := 52211
    weekendDagbedrag := 14
    oudeVerplichtingZonderMaximum := false }

/-- The taxpayer, or the taxpayer and the partner together. -/
@[modelkeuze "invoer: de belastingplichtige alleen, of beide partners samen"]
structure Huishouden where
  /-- The verzamelinkomen (art. 2.18) before the persoonsgebonden aftrek and before losses of other
  years; with a partner the sum of both. Can be negative. -/
  verzamelinkomen : Euro
  /-- A partner during the whole calendar year, or by the choice of art. 2.17 lid 7. -/
  partner : Bool := false
  /-- The taxpayer had reached the AOW age at the start of the calendar year. -/
  aowLeeftijd : Bool := false
  /-- The partner had reached the AOW age at the start of the calendar year. -/
  aowLeeftijdPartner : Bool := false

attribute [artikel "Wet IB 2001" "2.18, 6.17 lid 4, 6.19 lid 2, 6.20 lid 2, 6.39 lid 4 a"]
  Huishouden.verzamelinkomen
attribute [artikel "Wet IB 2001" "6.19 lid 2 en 3, 6.20 lid 2, 2.17 lid 7"] Huishouden.partner
attribute [artikel "Wet IB 2001" "6.19 lid 1 a"] Huishouden.aowLeeftijd
attribute [artikel "Wet IB 2001" "6.19 lid 2, tweede volzin"] Huishouden.aowLeeftijdPartner

/-! ## 2. Onderhoudsverplichtingen (afdeling 6.2) -/

/-- The value of housing the taxpayer provides to the ex-partner in a home he (partly) owns.

Art. 6.3 lid 2: «[...] bij hem in aanmerking genomen voor het bedrag waarvoor die verstrekkingen
bij degene die deze geniet, in aanmerking worden genomen op de voet van artikel 3.101, tweede lid.»
Art. 3.101 lid 2: «[...] gesteld op de huurwaarde respectievelijk een evenredig deel van de
huurwaarde berekend volgens artikel 3.112.»
`forfait` is the eigenwoningforfait of the whole home (`EigenWoning.eigenwoningforfait`), for part
of a year that part of it; `aandeel` is the taxpayer's share in the home. -/
@[artikel "Wet IB 2001" "6.3 lid 2, 3.101 lid 2"]
def huisvestingExpartner (forfait : Euro) (aandeel : ℚ) : Euro := aandeel * forfait

/-- The deduction for maintenance: everything paid, without threshold, maximum or percentage.

Art. 6.3 lid 1: «Onderhoudsverplichtingen zijn: a. periodieke uitkeringen en verstrekkingen op
grond van een rechtstreeks uit het familierecht voortvloeiende verplichting, tenzij deze worden
gedaan aan bloed- of aanverwanten in de rechte lijn of in de tweede graad van de zijlijn;
b. afkoopsommen van dergelijke uitkeringen of verstrekkingen die worden gedaan aan de gewezen
echtgenoot; [...]»
So partner alimony counts and child alimony does not. `uitkeringen` holds onderdeel a and c to f,
`afkoopsommen` onderdeel b, `huisvesting` is `huisvestingExpartner`. -/
@[artikel "Wet IB 2001" "6.3 lid 1 en 2"]
def aftrekOnderhoudsverplichtingen (uitkeringen afkoopsommen huisvesting : Euro) : Euro :=
  uitkeringen + afkoopsommen + huisvesting

/-! ## 3. Specifieke zorgkosten (afdeling 6.5)

### The amount per kind of cost (art. 6.17) -/

/-- Part of a full-year amount when the conditions are met for some months only.

UR IB 2001 art. 37 lid 4 (diets): «[...] worden de met toepassing van het eerste lid bepaalde
bedragen naar tijdsgelang herrekend.» Art. 38 lid 2 (clothing): «[...] wordt dat lid naar
tijdsgelang toegepast.» Model choice: twelfths, as the Belastingdienst does («neemt u 3/12 van het
aftrekbare bedrag»); the regulation does not say days or months. -/
@[artikel "UR IB 2001" "37 lid 4, 38 lid 2",
  modelkeuze "naar tijdsgelang per maand, zoals de Belastingdienst; de regeling zwijgt"]
def naarTijdsgelang (maanden : ℕ) (jaarbedrag : Euro) : Euro := jaarbedrag * maanden / 12

/-- Transport for treatment (onderdeel b) or for visiting the sick (onderdeel i).

Art. 6.17 lid 6: «De uitgaven, bedoeld in het eerste lid, onderdelen b en i, worden in aanmerking
genomen, indien wordt gereisd: a. per auto anders dan per taxi: voor € 0,25 per kilometer,
vermeerderd met de parkeer-, veer- en tolgelden; b. op andere wijze: voor de werkelijke kosten.» -/
@[artikel "Wet IB 2001" "6.17 lid 6"]
def vervoerskosten (p : Parameters) (kilometersAuto parkeerVeerTol andersWerkelijk : Euro) :
    Euro :=
  p.kilometerbedrag * kilometersAuto + parkeerVeerTol + andersWerkelijk

/-- Visits to a sick person count only when the way there is longer than 10 kilometres.

Art. 6.17 lid 1 i: «reizen in verband met het regelmatig bezoeken van wegens ziekte of invaliditeit
langer dan een maand verpleegde personen [...], indien de afstand tussen de woning of verblijfplaats
van de bezoeker en de plaats waar de verpleging plaatsvindt, gemeten langs de meest gebruikelijke
weg meer beloopt dan 10 kilometer.» `kosten` comes from `vervoerskosten`. -/
@[artikel "Wet IB 2001" "6.17 lid 1 i"]
def reiskostenZiekenbezoek (afstand : ℚ) (kosten : Euro) : Euro :=
  if afstand ≤ 10 then 0 else kosten

/-- The fixed transport amount for a taxpayer who cannot walk more than 100 metres on his own
(onderdeel c), minus reimbursements.

Art. 6.17 lid 7: «De uitgaven, bedoeld in het eerste lid, onderdeel c, worden in aanmerking genomen
voor € 925 per jaar.» It is not reduced for part of a year (Kamerstuk 36 602, nr. 3). Partners who
both meet the condition each have one. -/
@[artikel "Wet IB 2001" "6.17 lid 1 c en lid 7, 6.1 lid 1 a"]
def vervoerBijLoopbeperking (p : Parameters) (vergoeding : Euro) : Euro :=
  verminderdTotNihil p.vervoerLoopbeperking vergoeding

/-- The part of the gezinshulp that is not «extra». The percentage applies to the WHOLE
verzamelinkomen, so the threshold jumps at each limit. Partners: the sum of both incomes, the same
limits (lid 4).

Art. 6.17 lid 3: «Gezinshulp wordt als extra aangemerkt voor zover de uitgaven voor gezinshulp meer
bedragen dan het bedrag dat volgt uit de volgende tabel.» «– | € 39.701 | 0%»
«€ 39.701 | € 59.549 | 1%» «€ 59.549 | € 79.387 | 2%» «€ 79.387 | – | 3%» -/
@[artikel "Wet IB 2001" "6.17 lid 3 en 4"]
def drempelGezinshulp (p : Parameters) (verzamelinkomen : Euro) : Euro :=
  if verzamelinkomen ≤ p.gezinshulpGrens1 then 0
  else if verzamelinkomen ≤ p.gezinshulpGrens2 then pct 1 * verzamelinkomen
  else if verzamelinkomen ≤ p.gezinshulpGrens3 then pct 2 * verzamelinkomen
  else pct 3 * verzamelinkomen

/-- The extra gezinshulp (onderdeel f): the part above `drempelGezinshulp`. -/
@[artikel "Wet IB 2001" "6.17 lid 1 f en lid 3"]
def extraGezinshulp (p : Parameters) (verzamelinkomen gezinshulp : Euro) : Euro :=
  voorZoverMeerDan gezinshulp (drempelGezinshulp p verzamelinkomen)

/-- The diet costs of one person for a full year (onderdeel g). Each inner list holds diets that
are the same or partly overlap; of those only the highest amount counts, and different diets add
up.

UR IB 2001 art. 37 lid 3: «a. eenzelfde dieettypering die meerdere keren in aanmerking zou komen
éénmaal het bedrag behorende bij die dieettypering; b. verschillende dieettyperingen die in
aanmerking zouden komen bij eenzelfde ziektebeeld en aandoening elk van de bij die dieettyperingen
behorende bedragen; c. deels overeenkomende dieettyperingen alleen het hoogste van de [...] geldende
bedragen bij die dieettypering.» Which diets overlap is for the caller; the regulation gives no
test. -/
@[artikel "UR IB 2001" "37 lid 1 en 3"]
def dieetkosten (p : Parameters) (groepen : List (List Dieet)) : Euro :=
  let hoogsteBedrag (groep : List Dieet) : Euro := (groep.map p.dieetbedrag).foldr max 0
  (groepen.map hoogsteBedrag).sum

/-- Extra clothing and bedding of one person for a full year (onderdeel h); `uitgaven` are the
extra costs that are shown.

UR IB 2001 art. 38 lid 1: «[...] worden in aanmerking genomen voor een bedrag van € 330 dan wel,
indien blijkt dat die uitgaven € 660 te boven gaan, voor een bedrag van € 825, [...]».
Exactly € 660 gives € 330. (The Belastingdienst writes «tenminste € 660».) -/
@[artikel "UR IB 2001" "38 lid 1"]
def kledingEnBeddengoed (p : Parameters) (uitgaven : Euro) : Euro :=
  if uitgaven ≤ p.kledinggrens then p.kledingbedrag else p.kledingbedragHoog

/-- The care costs of the year, by the letters of art. 6.17 lid 1. With a partner all year: of both
together.

«Uitgaven voor specifieke zorgkosten zijn de uitgaven die wegens ziekte of invaliditeit zijn gedaan
voor: [...]» -/
@[artikel "Wet IB 2001" "6.17 lid 1"]
structure Zorgkosten where
  /-- a. Genees- en heelkundige hulp: doctor, dentist, treatment. Never increased. -/
  geneeskundigeHulp : Euro := 0
  /-- b. Transport for treatment and medicines (`vervoerskosten`). -/
  vervoer : Euro := 0
  /-- c. The fixed transport amount (`vervoerBijLoopbeperking`). -/
  vervoerLoopbeperking : Euro := 0
  /-- d. Medicines prescribed by a doctor. -/
  medicijnen : Euro := 0
  /-- e. Other aids (no glasses, wheelchairs, scootmobielen or changes to the home, lid 2). -/
  hulpmiddelen : Euro := 0
  /-- f. ALL gezinshulp, before the threshold of lid 3. -/
  gezinshulp : Euro := 0
  /-- g. Diets (`dieetkosten`, `naarTijdsgelang`), the sum over the persons. -/
  dieet : Euro := 0
  /-- h. Extra clothing and bedding (`kledingEnBeddengoed`, `naarTijdsgelang`), the sum over the
  persons. -/
  kleding : Euro := 0
  /-- i. Visits to a sick person (`reiskostenZiekenbezoek`). Never increased. -/
  ziekenbezoek : Euro := 0

attribute [artikel "Wet IB 2001" "6.17 lid 1 a"] Zorgkosten.geneeskundigeHulp
attribute [artikel "Wet IB 2001" "6.17 lid 1 b"] Zorgkosten.vervoer
attribute [artikel "Wet IB 2001" "6.17 lid 1 c"] Zorgkosten.vervoerLoopbeperking
attribute [artikel "Wet IB 2001" "6.17 lid 1 d"] Zorgkosten.medicijnen
attribute [artikel "Wet IB 2001" "6.17 lid 1 e"] Zorgkosten.hulpmiddelen
attribute [artikel "Wet IB 2001" "6.17 lid 1 f"] Zorgkosten.gezinshulp
attribute [artikel "Wet IB 2001" "6.17 lid 1 g"] Zorgkosten.dieet
attribute [artikel "Wet IB 2001" "6.17 lid 1 h"] Zorgkosten.kleding
attribute [artikel "Wet IB 2001" "6.17 lid 1 i"] Zorgkosten.ziekenbezoek

/-! ### The increase and the threshold (art. 6.19, 6.20) -/

/-- The percentage by which most care costs are increased: 113% from the AOW age (of the taxpayer
or the full-year partner), else 40%, and nothing above the income limit.

Art. 6.19 lid 1: «Het bedrag aan uitgaven, bedoeld in artikel 6.17, eerste lid, onderdelen b tot en
met h, wordt verhoogd met: a. 113%, indien de belastingplichtige bij het begin van het kalenderjaar
de pensioengerechtigde leeftijd [...] heeft bereikt; b. 40%, indien [...] niet heeft bereikt; een en
ander mits het verzamelinkomen vóór toepassing van de persoonsgebonden aftrek, niet te boven gaat
het bedrag dat is genoemd in de eerste regel van de tweede kolom van de tabel in artikel 2.10a,
eerste lid.» Lid 2 tests partners on their joint income against the same limit. -/
@[artikel "Wet IB 2001" "6.19"]
def verhogingspercentage (p : Parameters) (h : Huishouden) : ℚ :=
  if p.verhogingsgrens < h.verzamelinkomen then 0
  else if h.aowLeeftijd ∨ (h.partner ∧ h.aowLeeftijdPartner) then pct 113
  else pct 40

/-- The costs that are increased: onderdelen b to h, with only the extra part of the gezinshulp. -/
@[artikel "Wet IB 2001" "6.17 lid 1 b tot en met h, 6.19 lid 1"]
def Zorgkosten.onderdelenBTotEnMetH (p : Parameters) (h : Huishouden) (z : Zorgkosten) : Euro :=
  z.vervoer + z.vervoerLoopbeperking + z.medicijnen + z.hulpmiddelen
    + extraGezinshulp p h.verzamelinkomen z.gezinshulp + z.dieet + z.kleding

/-- All care costs after the increase. Onderdelen a and i count without it. -/
@[artikel "Wet IB 2001" "6.19 lid 1"]
def Zorgkosten.naVerhoging (p : Parameters) (h : Huishouden) (z : Zorgkosten) : Euro :=
  z.geneeskundigeHulp + z.ziekenbezoek
    + z.onderdelenBTotEnMetH p h * (1 + verhogingspercentage p h)

/-- The part of the care costs that is not deductible. For partners only the first limit and the
fixed amount double; € 51.411 does not.

Art. 6.20 lid 1: «a. indien het verzamelinkomen vóór toepassing van de persoonsgebonden aftrek
€ 9.680 niet te boven gaat: € 166; b. [...] € 9.680 te boven gaat, maar € 51.411 niet te boven gaat:
1,65% van het verzamelinkomen [...]; c. [...] € 51.411 te boven gaat: de som van 1,65% van € 51.411
en 5,75% van het gedeelte van het verzamelinkomen vóór toepassing van de persoonsgebonden aftrek dat
€ 51.411 te boven gaat.» Lid 2: «[...] het bedrag van € 9.680 vervangen door € 19.360 en wordt in
het eerste lid, onderdeel a, het bedrag van € 166 vervangen door € 332.» -/
@[artikel "Wet IB 2001" "6.20"]
def drempelZorgkosten (p : Parameters) (partner : Bool) (verzamelinkomen : Euro) : Euro :=
  let grens := if partner then p.drempelgrensPartners else p.drempelgrens
  let vastBedrag := if partner then p.drempelbedragPartners else p.drempelbedrag
  if verzamelinkomen ≤ grens then vastBedrag
  else if verzamelinkomen ≤ p.drempelgrensHoog then p.drempelpercentage * verzamelinkomen
  else p.drempelpercentage * p.drempelgrensHoog
    + p.drempelpercentageHoog * (verzamelinkomen - p.drempelgrensHoog)

/-- The deduction for care costs: the costs after the increase, as far as above the threshold.

Art. 6.20 lid 1: «Uitgaven voor specifieke zorgkosten worden in aanmerking genomen voor zover zij
samen, na toepassing van de verhoging ingevolge artikel 6.19, meer bedragen dan: [...]» -/
@[artikel "Wet IB 2001" "6.20 lid 1"]
def aftrekZorgkosten (p : Parameters) (h : Huishouden) (z : Zorgkosten) : Euro :=
  voorZoverMeerDan (z.naVerhoging p h) (drempelZorgkosten p h.partner h.verzamelinkomen)

/-! ## 4. Weekenduitgaven voor gehandicapten (afdeling 6.6) -/

/-- The deduction for caring at home for one seriously disabled person of 21 or older who usually
lives in an institution. No threshold.

UR IB 2001 art. 40 lid 1: «a. € 13 per dag van verzorging van de gehandicapte door de
belastingplichtige, alsmede b. € 0,25 per kilometer voor het vervoer per auto van de gehandicapte
door de belastingplichtige over de reisafstand tussen de plaats waar de gehandicapte doorgaans
verblijft en de plaats waar de belastingplichtige doorgaans verblijft.» The days of fetching and
bringing back count too. The caller subtracts any reimbursement from the result, as the
Belastingdienst worksheet does. -/
@[artikel "Wet IB 2001" "6.26; UR IB 2001 40 lid 1"]
def weekenduitgaven (p : Parameters) (dagen : ℕ) (kilometers : ℚ) : Euro :=
  p.weekendDagbedrag * dagen + p.kilometerbedrag * kilometers

/-- What each partner deducts when both claim the same disabled person: half, rounded up to a whole
number. It matters for partners who are not partners all year and did not choose to be treated so.
Full-year partners add up their weekenduitgaven and split the one amount with `toegerekendeAftrek`,
as the Belastingdienst does (Fiscale informatie 2026, par. 20.5.1).

UR IB 2001 art. 40 lid 2: «Indien zowel de belastingplichtige als zijn partner weekenduitgaven voor
een gehandicapte in aanmerking nemen, wordt het voor die gehandicapte in aanmerking te nemen bedrag
gesteld op de helft van het volgens het eerste lid, onderdelen a en b, berekende bedrag, zonodig
naar boven af te ronden op een geheel getal.» -/
@[artikel "UR IB 2001" "40 lid 2"]
def weekenduitgavenHelft (bedrag : Euro) : Euro := ⌈bedrag / 2⌉

/-! ## 5. Giften (afdeling 6.9) -/

/-- The value of gifts in kind that counts, for one kind of gift (periodieke or andere) in a year.

Art. 6.38 lid 2 (and 6.39 lid 2 for andere giften): «Periodieke giften in natura waarvan de waarde
in het economische verkeer in totaal meer bedraagt dan € 10.000 per kalenderjaar, worden [...]
slechts in aanmerking genomen voor zover die waarde in het economische verkeer volgt uit een
onafhankelijk taxatierapport of een factuur.» For partners together € 20.000 (6.38 lid 5, 6.39
lid 4 b). `waarde` is the total value, `aangetoond` the part that follows from an appraisal or
invoice. Periodieke giften under an obligation from before 2024 fall outside this rule (Fiscale
verzamelwet 2024 art. XXXII b): use their value itself. -/
@[artikel "Wet IB 2001" "6.38 lid 2 en 5, 6.39 lid 2 en 4 b"]
def giftenInNatura (partner : Bool) (waarde aangetoond : Euro) : Euro :=
  let grens : Euro := if partner then 20000 else 10000
  if waarde ≤ grens then waarde else aangetoond

/-- The andere gift of a volunteer to one institution: the waived allowance, plus the unreimbursed
costs above it.

Art. 6.36 lid 3: «[...] kunnen giften op grond van het tweede lid aan dezelfde instelling slechts in
aanmerking worden genomen voor zover de daadwerkelijk gemaakte kosten hoger zijn dan de in het
eerste lid bedoelde vergoeding.» Car costs count for `p.kilometerbedrag` per kilometre (lid 2). -/
@[artikel "Wet IB 2001" "6.36"]
def vrijwilligersgift (vergoeding kosten : Euro) : Euro :=
  vergoeding + voorZoverMeerDan kosten vergoeding

/-- The gifts of the year; with a partner all year, of both together. -/
@[artikel "Wet IB 2001" "6.32 tot en met 6.39a"]
structure Giften where
  /-- Periodieke giften (art. 6.34), without those in the next field. -/
  periodiek : Euro := 0
  /-- Periodieke giften under an obligation from before 4 October 2022, 16.00 hours: no maximum
  through 2026. From 2027 they share the maximum with `periodiek`. -/
  periodiekOudeVerplichting : Euro := 0
  /-- The part of both kinds of periodieke giften that went to cultural institutions. -/
  periodiekCultureel : Euro := 0
  /-- Andere giften (art. 6.35), all of them. -/
  andere : Euro := 0
  /-- The part of the andere giften that went to cultural institutions. -/
  andereCultureel : Euro := 0

attribute [artikel "Wet IB 2001" "6.34, 6.38 lid 1"] Giften.periodiek
attribute [artikel "Belastingplan 2023" "LIIa"] Giften.periodiekOudeVerplichting
attribute [artikel "Wet IB 2001" "6.39a lid 1"] Giften.periodiekCultureel Giften.andereCultureel
attribute [artikel "Wet IB 2001" "6.35, 6.39 lid 1"] Giften.andere

/-- The cultural increase on the periodieke giften: 25%, at most € 1.250.

Art. 6.39a lid 1: «Het bedrag van giften aan culturele instellingen wordt voor de bepaling van het
voor de toepassing van deze afdeling in aanmerking te nemen bedrag verhoogd met 25%, doch ten
hoogste met € 1250.» For partners € 1.250 together (lid 2). -/
@[artikel "Wet IB 2001" "6.39a lid 1 en 2"]
def Giften.verhogingPeriodiek (g : Giften) : Euro := min (pct 25 * g.periodiekCultureel) 1250

/-- The cultural increase on the andere giften: 25%, at most what is left of the € 1.250.

Model choice: the periodieke giften use the € 1.250 first, as the Belastingdienst does («Vul in 25%
van E, maar maximaal € 1.250 – B.»); the law does not divide it. Any other division gives the same
or a lower deduction (`periodiek_eerst_is_nooit_slechter`). -/
@[artikel "Wet IB 2001" "6.39a lid 1 en 2",
  modelkeuze "de verhoging gaat eerst naar periodieke giften (Belastingdienst); de wet zwijgt"]
def Giften.verhogingAndereGiften (g : Giften) : Euro :=
  min (pct 25 * g.andereCultureel) (1250 - g.verhogingPeriodiek)

/-- The deduction for periodieke giften: no threshold, at most € 1.500.000 plus the cultural
increase. The maximum is the same for one person and for partners together (lid 5).

Art. 6.38 lid 4: «Voor de toepassing van het eerste lid worden periodieke giften in aanmerking
genomen tot het gezamenlijke bedrag van ten hoogste € 1.500.000 per kalenderjaar.»
The increase comes on top, which art. 6.38 and 6.39a do not say. The explanatory memorandum does,
about the maximum of that time: «dat het plafond van € 250.000 exclusief de multiplier voor giften
aan culturele ANBI’s als bedoeld in artikel 6.39a Wet IB 2001 is» (Kamerstuk 36 202, nr. 15).
Belastingplan 2023 art. LIIa: «Voor periodieke giften die berusten op een vóór 4 oktober 2022, 16.00
uur, aangegane verplichting [...] blijft artikel 6.38 van die wet zoals dat luidde op 31 december
2022, van toepassing tot en met 31 december 2026.» That text had no maximum, and these gifts do not
use up the maximum of the others (the same Kamerstuk). From 2027 all periodieke giften together have
the one maximum. -/
@[artikel "Wet IB 2001" "6.38 lid 4 en 5; Belastingplan 2023 LIIa"]
def aftrekPeriodiekeGiften (p : Parameters) (g : Giften) : Euro :=
  (if p.oudeVerplichtingZonderMaximum then
    g.periodiekOudeVerplichting + min g.periodiek p.maximumPeriodiekeGiften
  else min (g.periodiekOudeVerplichting + g.periodiek) p.maximumPeriodiekeGiften)
    + g.verhogingPeriodiek

/-- The threshold for andere giften: € 60 or 1% of the verzamelinkomen, whichever is higher. The
€ 60 is not doubled for partners. -/
@[artikel "Wet IB 2001" "6.39 lid 1 en 4"]
def drempelAndereGiften (verzamelinkomen : Euro) : Euro := max 60 (pct 1 * verzamelinkomen)

/-- The deduction for andere giften `giften` with their cultural increase `verhoging`: what is above
the threshold, then at most 10% of the verzamelinkomen plus the increase.

Art. 6.39 lid 1: «Andere giften worden in aanmerking genomen voor zover zij met schriftelijke
bescheiden kunnen worden gestaafd en voor zover zij samen zowel € 60 als 1% van het verzamelinkomen
vóór toepassing van de persoonsgebonden aftrek te boven gaan, en vervolgens tot ten hoogste 10% van
het verzamelinkomen vóór toepassing van de persoonsgebonden aftrek.»
Art. 6.39a lid 3: «Het in artikel 6.39, eerste en tweede lid, bedoelde maximum wordt verhoogd met
het bedrag waarmee het bedrag van giften als bedoeld in artikel 6.35 [...] wordt verhoogd.» Only the
increase on andere giften (art. 6.35) raises the maximum. Model choice: with a negative
verzamelinkomen the 10% is nil. -/
@[artikel "Wet IB 2001" "6.39 lid 1, 6.39a lid 3",
  modelkeuze "maximum van 10% is nihil bij een negatief verzamelinkomen; de wet zwijgt"]
def aftrekAndereGiften (verzamelinkomen giften verhoging : Euro) : Euro :=
  min (voorZoverMeerDan (giften + verhoging) (drempelAndereGiften verzamelinkomen))
    (max 0 (pct 10 * verzamelinkomen) + verhoging)

/-- The aftrekbare giften: periodieke giften plus andere giften. -/
@[artikel "Wet IB 2001" "6.1 lid 2 h, 6.32"]
def aftrekGiften (p : Parameters) (verzamelinkomen : Euro) (g : Giften) : Euro :=
  aftrekPeriodiekeGiften p g
    + aftrekAndereGiften verzamelinkomen g.andere g.verhogingAndereGiften

/-! ## 6. The persoonsgebonden aftrek (art. 6.1) and its split (art. 2.17) -/

/-- The items of the year; with a partner all year, of both together.

Art. 6.1 lid 2: «Persoonsgebonden aftrekposten zijn de: a. uitgaven voor onderhoudsverplichtingen
(afdeling 6.2); [...] d. uitgaven voor specifieke zorgkosten (afdeling 6.5); e. weekenduitgaven voor
gehandicapten (afdeling 6.6); [...] h. aftrekbare giften (afdeling 6.9).» -/
@[artikel "Wet IB 2001" "6.1 lid 2"]
structure Aftrekposten where
  /-- The result of `aftrekOnderhoudsverplichtingen`. -/
  onderhoudsverplichtingen : Euro := 0
  /-- The care costs, before increase and threshold. -/
  zorgkosten : Zorgkosten := {}
  /-- The sum of `weekenduitgaven` over the persons cared for. -/
  weekenduitgaven : Euro := 0
  /-- The gifts, before threshold and maximum. -/
  giften : Giften := {}

attribute [artikel "Wet IB 2001" "6.1 lid 2 a"] Aftrekposten.onderhoudsverplichtingen
attribute [artikel "Wet IB 2001" "6.1 lid 2 d"] Aftrekposten.zorgkosten
attribute [artikel "Wet IB 2001" "6.1 lid 2 e"] Aftrekposten.weekenduitgaven
attribute [artikel "Wet IB 2001" "6.1 lid 2 h"] Aftrekposten.giften

/-- The aftrekposten of the year added up (art. 6.1 lid 1 a): «de in het kalenderjaar op de
belastingplichtige drukkende persoonsgebonden aftrekposten». -/
@[artikel "Wet IB 2001" "6.1 lid 1 a en lid 2"]
def aftrekVanHetJaar (p : Parameters) (h : Huishouden) (a : Aftrekposten) : Euro :=
  a.onderhoudsverplichtingen + aftrekZorgkosten p h a.zorgkosten + a.weekenduitgaven
    + aftrekGiften p h.verzamelinkomen a.giften

/-- The persoonsgebonden aftrek: the items of the year plus what earlier years did not use.

Art. 6.1 lid 1: «Persoonsgebonden aftrek is het gezamenlijke bedrag van: a. de in het kalenderjaar
op de belastingplichtige drukkende persoonsgebonden aftrekposten en b. het gedeelte van de
persoonsgebonden aftrek van voorafgaande jaren dat niet eerder in aanmerking is genomen.»
There is no time limit and no indexation. `restantVorigeJaren` is last year's
`restantVolgendJaar`; with a partner all year, of both. -/
@[artikel "Wet IB 2001" "6.1 lid 1"]
def persoonsgebondenAftrek (p : Parameters) (h : Huishouden) (a : Aftrekposten)
    (restantVorigeJaren : Euro) : Euro :=
  aftrekVanHetJaar p h a + restantVorigeJaren

/-- The part of the joint aftrek that one full-year partner takes; the other takes `1 - aandeel`.

Art. 2.17 lid 5: «[...] zijn gemeenschappelijke inkomensbestanddelen: [...] c. de persoonsgebonden
aftrek.» Lid 2: «[...] in de onderlinge verhouding die zij daarvoor ieder jaar bij het doen van
aangifte kiezen.» Without a choice each takes half (lid 3), so `aandeel` is `1 / 2`. -/
@[artikel "Wet IB 2001" "2.17 lid 2, 3 en 5 c"]
def toegerekendeAftrek (aandeel : ℚ) (gezamenlijk : Euro) : Euro := aandeel * gezamenlijk

/-- What one person carries to the next year: the aftrek minus `verrekend`, the part that box 1,
box 3 and box 2 absorbed this year (art. 6.2, worked out in `NlTax.Inkomstenbelasting`). -/
@[artikel "Wet IB 2001" "6.1 lid 1 b, 6.2"]
def restantVolgendJaar (aftrek verrekend : Euro) : Euro := aftrek - verrekend

/-! ## Helpers -/

/-- The cultural increase on the andere giften is never negative. -/
lemma verhogingAndereGiften_nonneg (g : Giften) (h : 0 ≤ g.andereCultureel) :
    0 ≤ g.verhogingAndereGiften := by
  have h1 := min_le_right (pct 25 * g.periodiekCultureel) 1250
  unfold Giften.verhogingAndereGiften Giften.verhogingPeriodiek
  exact le_min (by unfold pct; positivity) (by linarith)

/-- The increase on both kinds of gifts together is 25% of all cultural gifts, at most € 1.250. -/
lemma verhoging_samen (g : Giften) (h : 0 ≤ g.andereCultureel) :
    g.verhogingPeriodiek + g.verhogingAndereGiften
      = min (pct 25 * (g.periodiekCultureel + g.andereCultureel)) 1250 := by
  have h' : 0 ≤ pct 25 * g.andereCultureel := by unfold pct; positivity
  unfold Giften.verhogingAndereGiften Giften.verhogingPeriodiek
  grind

/-- Above the threshold, the cultural increase is added in full, also when the 10% maximum
applies. -/
lemma aftrekAndereGiften_verhoging (verzamelinkomen giften verhoging : Euro)
    (hd : drempelAndereGiften verzamelinkomen ≤ giften) (hv : 0 ≤ verhoging) :
    aftrekAndereGiften verzamelinkomen giften verhoging
      = aftrekAndereGiften verzamelinkomen giften 0 + verhoging := by
  unfold aftrekAndereGiften voorZoverMeerDan
  grind

/-! ## Results -/

/-- Earning one euro more can lower the threshold for care costs: at € 9.680 it is € 166, at
€ 9.681 only € 159,74. Partners: € 332 at € 19.360 and € 319,46 at € 19.361 (art. 6.20). -/
theorem drempelZorgkosten_daalt :
    drempelZorgkosten p2026 false 9681 = 159.7365 ∧ drempelZorgkosten p2026 false 9680 = 166 ∧
      drempelZorgkosten p2026 true 19361 = 319.4565 ∧ drempelZorgkosten p2026 true 19360 = 332 := by
  decide +kernel

/-- A higher verzamelinkomen never lowers the threshold for care costs by more than € 12,56, the dip
for partners just above € 19.360 (art. 6.20, 2026). -/
theorem drempelZorgkosten_bijna_monotoon (partner : Bool) (x y : Euro) (h : x ≤ y) :
    drempelZorgkosten p2026 partner x ≤ drempelZorgkosten p2026 partner y + 12.56 := by
  cases partner <;> unfold drempelZorgkosten <;> dsimp only <;> split_ifs <;>
    norm_num [p2026, pct] at * <;> linarith

/-- Two partners with € 40.000 each have a joint threshold for care costs of € 2.492,15; apart they
would have € 660 each. The limit of € 51.411 does not double (art. 6.20 lid 2). -/
theorem drempelZorgkosten_partners_hoger :
    drempelZorgkosten p2026 true 80000 = 2492.149 ∧
      drempelZorgkosten p2026 false 40000 = 660 := by
  decide +kernel

/-- One euro of income above € 41.123 costs the whole increase of the care costs: for someone under
the AOW age with medicines of `b` (at least € 679) the deduction falls by 40% of `b`, plus € 0,0165
because the threshold rises (art. 6.19 lid 1, 6.20). -/
theorem verhoging_vervalt_boven_grens (b : Euro) (hb : 679 ≤ b) :
    aftrekZorgkosten p2026 { verzamelinkomen := 41123 } { medicijnen := b }
      - aftrekZorgkosten p2026 { verzamelinkomen := 41124 } { medicijnen := b }
      = pct 40 * b + 0.0165 := by
  norm_num [aftrekZorgkosten, Zorgkosten.naVerhoging, Zorgkosten.onderdelenBTotEnMetH,
    verhogingspercentage, drempelZorgkosten, extraGezinshulp, drempelGezinshulp, voorZoverMeerDan,
    p2026, Box1.tarief2026Voor1946, pct]
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-- From € 6.000 of income, ordinary gifts (andere giften) above 11% of the verzamelinkomen add
nothing: from there on the deduction is exactly the maximum of 10% (art. 6.39 lid 1, no cultural
gifts). -/
theorem andereGiften_maximum_vanaf_elf_procent (verzamelinkomen giften : Euro)
    (hv : 6000 ≤ verzamelinkomen) (hg : pct 11 * verzamelinkomen ≤ giften) :
    aftrekAndereGiften verzamelinkomen giften 0 = pct 10 * verzamelinkomen := by
  unfold aftrekAndereGiften drempelAndereGiften voorZoverMeerDan pct at *
  grind

/-- The cultural increase is at most € 1.250 a year, for periodieke and andere giften together and
for partners together (art. 6.39a lid 1 and 2). -/
theorem verhoging_hoogstens_1250 (g : Giften) :
    g.verhogingPeriodiek + g.verhogingAndereGiften ≤ 1250 := by
  have := min_le_right (pct 25 * g.andereCultureel) (1250 - g.verhogingPeriodiek)
  unfold Giften.verhogingAndereGiften
  linarith

/-- Once the andere giften reach the threshold, cultural gifts add their 25% (at most € 1.250) in
full, whether or not the 10% maximum applies and however the € 1.250 is divided (art. 6.39,
6.39a). -/
theorem verhoging_telt_volledig (p : Parameters) (verzamelinkomen : Euro) (g : Giften)
    (hd : drempelAndereGiften verzamelinkomen ≤ g.andere) (hc : 0 ≤ g.andereCultureel) :
    aftrekGiften p verzamelinkomen g
      = aftrekGiften p verzamelinkomen { g with periodiekCultureel := 0, andereCultureel := 0 }
        + min (pct 25 * (g.periodiekCultureel + g.andereCultureel)) 1250 := by
  have h1 := aftrekAndereGiften_verhoging verzamelinkomen g.andere _ hd
    (verhogingAndereGiften_nonneg g hc)
  have h2 := verhoging_samen g hc
  have h3 : ({ g with periodiekCultureel := 0, andereCultureel := 0 } : Giften).verhogingPeriodiek
      = 0 := by norm_num [Giften.verhogingPeriodiek]
  have h4 : ({ g with periodiekCultureel := 0, andereCultureel := 0 } :
      Giften).verhogingAndereGiften = 0 := by
    norm_num [Giften.verhogingAndereGiften, Giften.verhogingPeriodiek]
  unfold aftrekGiften aftrekPeriodiekeGiften
  rw [h1, h3, h4]
  linarith

/-- Using the € 1.250 for periodieke giften first is never worse for the taxpayer: moving an amount
`s` of the increase to the andere giften raises their deduction by at most `s`, which is what the
periodieke giften lose (art. 6.39a, the division is not in the law). -/
theorem periodiek_eerst_is_nooit_slechter (verzamelinkomen giften verhoging s : Euro)
    (hs : 0 ≤ s) :
    aftrekAndereGiften verzamelinkomen giften (verhoging + s)
      ≤ aftrekAndereGiften verzamelinkomen giften verhoging + s := by
  unfold aftrekAndereGiften voorZoverMeerDan
  grind

/-- When both partners claim the weekend costs for one person, the two rounded halves are never
less than the whole amount and less than € 2 more (UR IB 2001 art. 40 lid 2). -/
theorem weekenduitgaven_twee_helften (bedrag : Euro) :
    bedrag ≤ 2 * weekenduitgavenHelft bedrag ∧ 2 * weekenduitgavenHelft bedrag < bedrag + 2 := by
  have h1 := Int.le_ceil (bedrag / 2)
  have h2 := Int.ceil_lt_add_one (bedrag / 2)
  unfold weekenduitgavenHelft
  constructor <;> linarith

/-- However partners divide the aftrek, together they deduct the whole of it (art. 2.17 lid 2). -/
theorem verdeling_behoudt_totaal (aandeel : ℚ) (gezamenlijk : Euro) :
    toegerekendeAftrek aandeel gezamenlijk + toegerekendeAftrek (1 - aandeel) gezamenlijk
      = gezamenlijk := by
  unfold toegerekendeAftrek
  ring

/-- The aftrek of a year is never negative: a threshold can take an item down to nil, not below
(art. 6.1, 6.20, 6.39). -/
theorem aftrekVanHetJaar_nonneg (p : Parameters) (h : Huishouden) (a : Aftrekposten)
    (hp : 0 ≤ p.maximumPeriodiekeGiften) (h1 : 0 ≤ a.onderhoudsverplichtingen)
    (h2 : 0 ≤ a.weekenduitgaven) (h3 : 0 ≤ a.giften.periodiek)
    (h4 : 0 ≤ a.giften.periodiekOudeVerplichting) (h5 : 0 ≤ a.giften.periodiekCultureel)
    (h6 : 0 ≤ a.giften.andereCultureel) :
    0 ≤ aftrekVanHetJaar p h a := by
  have hz : 0 ≤ aftrekZorgkosten p h a.zorgkosten := le_max_left _ _
  have hm : 0 ≤ min a.giften.periodiek p.maximumPeriodiekeGiften := le_min h3 hp
  have hm' : 0 ≤ min (a.giften.periodiekOudeVerplichting + a.giften.periodiek)
      p.maximumPeriodiekeGiften := le_min (add_nonneg h4 h3) hp
  have hvp : 0 ≤ a.giften.verhogingPeriodiek := le_min (by unfold pct; positivity) (by norm_num)
  have hva := verhogingAndereGiften_nonneg a.giften h6
  have hA : 0 ≤ aftrekAndereGiften h.verzamelinkomen a.giften.andere
      a.giften.verhogingAndereGiften :=
    le_min (le_max_left _ _) (add_nonneg (le_max_left _ _) hva)
  unfold aftrekVanHetJaar aftrekGiften aftrekPeriodiekeGiften
  split_ifs <;> linarith

end NlTax.PersoonsgebondenAftrek
