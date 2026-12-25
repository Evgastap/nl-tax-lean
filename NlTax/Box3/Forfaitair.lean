import NlTax.Basic

/-!
# Box 3: the deemed return (afdeling 5.1 Wet IB 2001)

Box 3 taxes a deemed return, called the forfait: fixed percentages of the bank balances, the other
assets and the debts on 1 January (the peildatum), scaled down to the share of wealth above the
heffingvrij vermogen (art. 5.2). The tax is 36% of it (art. 2.13).

In this file
1. The year's figures (`Parameters`). 2026 and 2027 each have two sets: the statute text of today
   (`p2026Wettekst`, `p2027Wettekst`) and the percentages for provisional assessments
   (`p2026Voorlopig`, `p2027Voorlopig`). `p2025` is final.
2. The forfait, from wealth (`Vermogen`) to tax (`belastingBox3`), alone and with a partner.
3. The exemptions with an amount: `naVrijstellingen` turns wealth before them into a `Vermogen`.
4. Moves around 1 January (art. 5.24): `naPeildatumarbitrage`.
5. The value of a let home: `waardeVerhuurdeWoningUB`.
6. The rounding steps the Belastingdienst uses in its examples. They are practice, not law: no law
   rounds a box 3 amount, and everything in parts 1 to 5 is exact.

Of the three percentages only the one for overige bezittingen is settled for 2026 (6%) and for 2027
(6,38%). A result with bank balances or debts therefore depends on the set used. The 2,70% for debts
in 2026 is the same in both sets but not final.

The steps of part 3 to 5 come first: value each item, then `naVrijstellingen`, then
`naPeildatumarbitrage`, then the forfait, as in `voordeelUitSparenEnBeleggen p (naPeildatumarbitrage
(naVrijstellingen q s w) a)`.

Quotes and amounts in the docstrings are those of 2026, unless another year is named.

Left out (the caller passes values that already reflect them)
* exemptions by kind (art. 5.7 to 5.9, 5.10 b, c and e, 5.16 to 5.17f), art. 5.4 and 5.4a;
* valuation (afdeling 5.4) other than art. 5.20 and UB IB 2001 art. 17a and 17b;
* moves between boxes around 1 January (art. 2.14 lid 3);
* minor children (art. 2.15) and transparent entities (art. 2.14a, 2.14bis);
* non-residents (afdeling 7.4).

Open legal questions (the docstring named gives the choice made)
* The final 2026 bank and debt percentages (art. 10.6ter lid 2 and 4) were not set on 24 December
  2026. Those of 2027 follow early in 2028.
* Art. 5.10 a, 2°: whether the sum covers all rights of the holder or only those that fail 1°
  (`uitvaartverzekeringInAanmerking`).
* Art. 5.10 d: whether chip-card money and vouchers count with cash (`VermogenVoorVrijstellingen`).
* Art. 5.13 lid 2 for partners who each hold one kind of green investment
  (`groenVrijgesteldOverig`).
* Art. 2.17 lid 2: who gets the green korting when partners have the same income and age
  (`aandeelKortingGroeneBeleggingen`).
* Art. 5.24: the cap by the amount moved (`arbitrageCorrectieOverigeBezittingen`), whether borrowed
  money leaves the bank, and partners tested as one (`naPeildatumarbitrage`).
* UB IB 2001 art. 17a lid 2: a rent of nil is in no row of the table (`leegwaarderatioZonderHuur`).
* UB IB 2001 art. 17a lid 6: the Belastingdienst words the 10% test more strictly than the text
  (`marktwaardeplafond`).
-/

namespace NlTax.Box3

/-! ## 1. The figures of the year -/

/-- The figures of box 3 that change from year to year.

Model choice: the partners' heffingvrij vermogen is not a field, because it is twice the amount of
one person (`heffingvrijVermogenVan`). The partners' debt threshold is a field, because art. 5.3
lid 3 f prints it as an amount of its own (€ 7.600). -/
@[artikel "Wet IB 2001" "5.2 lid 2, 5.3 lid 3 f, 5.5, 2.13"]
structure Parameters where
  /-- The first percentage of art. 5.2 lid 2: return on banktegoeden. -/
  rendementBanktegoeden : ℚ
  /-- The second percentage of art. 5.2 lid 2: return on overige bezittingen. -/
  rendementOverigeBezittingen : ℚ
  /-- The third percentage of art. 5.2 lid 2: return on schulden. -/
  rendementSchulden : ℚ
  /-- Art. 5.3 lid 3 f, first sentence: debts count only above this amount. -/
  schuldendrempel : Euro
  /-- Art. 5.3 lid 3 f, second sentence: the threshold for full-year partners together. -/
  schuldendrempelPartners : Euro
  /-- Art. 5.5: the heffingvrij vermogen of one person. -/
  heffingvrijVermogen : Euro
  /-- Art. 2.13: the box 3 rate. -/
  tarief : ℚ

attribute [artikel "Wet IB 2001" "5.2 lid 2"] Parameters.rendementBanktegoeden
  Parameters.rendementOverigeBezittingen Parameters.rendementSchulden
attribute [artikel "Wet IB 2001" "5.3 lid 3 f"] Parameters.schuldendrempel
  Parameters.schuldendrempelPartners
attribute [artikel "Wet IB 2001" "5.5"] Parameters.heffingvrijVermogen
attribute [artikel "Wet IB 2001" "2.13"] Parameters.tarief

/-- The 2026 figures in the statute text that applies to 2026 today.

Art. 5.2 lid 2: «Het rendement is de som van 1,37% van de waarde van de banktegoeden op de peildatum
en 6% van de waarde van de overige bezittingen op de peildatum, verminderd met 2,70% van de waarde
van de schulden op de peildatum.» Art. 5.3 lid 3 f: € 3.800 and € 7.600. Art. 5.5: «Het heffingvrije
vermogen bedraagt € 59.357.» Art. 2.13: «bedraagt 36%».

The 1,37% and 2,70% are the final percentages for 2025 (Stcrt. 2026, 3708, in force since 21
February 2026). They stay in the text until a regulation under art. 10.6ter lid 2 and 4 sets the
final 2026 percentages, which had not happened on 24 December 2026. -/
@[artikel "Wet IB 2001" "5.2 lid 2 (Stcrt. 2026, 3708), 5.3 lid 3 f, 5.5, 2.13"]
def p2026Wettekst : Parameters where
  rendementBanktegoeden := pct 1.37
  rendementOverigeBezittingen := pct 6
  rendementSchulden := pct 2.70
  schuldendrempel := 3800
  schuldendrempelPartners := 7600
  heffingvrijVermogen := 59357
  tarief := pct 36

/-- The 2026 figures for provisional assessments, which the Belastingdienst also uses in its 2026
examples: 1,28% for banktegoeden and 2,70% for schulden. UR IB 2001 art. 45abis sets them under art.
9.5a (Stcrt. 2025, 42873). They do not replace the percentages of art. 5.2.

Belastingdienst: «Het percentage voor beleggingen en andere bezittingen staat al vast. De
percentages voor banktegoeden en schulden zijn nog voorlopig. Begin 2027 stellen we die percentages
vast.» The other figures are those of `p2026Wettekst`. -/
@[artikel "UR IB 2001" "45abis (2026)",
  modelkeuze "percentages voor de voorlopige aanslag, niet die van art. 5.2"]
def p2026Voorlopig : Parameters :=
  { p2026Wettekst with
    rendementBanktegoeden := pct 1.28
    rendementSchulden := pct 2.70 }

/-- The final 2025 figures, all law.

Art. 5.2 lid 2 as amended by Stcrt. 2026, 3708 (back to 1 January 2025): 1,37% for banktegoeden and
2,70% for schulden. The 5,88% for overige bezittingen, € 57.684 (art. 5.5), € 3.800 and € 7.600
(art. 5.3 lid 3 f) and 36% (art. 2.13) are in the text in force on 1 January 2025. -/
@[artikel "Wet IB 2001" "5.2 lid 2 (Stcrt. 2026, 3708), 5.3 lid 3 f, 5.5, 2.13 (tekst 2025)"]
def p2025 : Parameters where
  rendementBanktegoeden := pct 1.37
  rendementOverigeBezittingen := pct 5.88
  rendementSchulden := pct 2.70
  schuldendrempel := 3800
  schuldendrempelPartners := 7600
  heffingvrijVermogen := 57684
  tarief := pct 36

/-- The 2027 figures in the statute text on 1 January 2027 (Stcrt. 2026, 43889, art. I onderdelen U,
V en W).

Art. 5.2 lid 2: «wordt ‘6%’ vervangen door ‘6,38%’». Art. 5.3 lid 3 f: «wordt ‘€ 3.800’ vervangen
door ‘€ 3.900’ en wordt ‘€ 7.600’ vervangen door ‘€ 7.800’». Art. 5.5: «wordt ‘€ 59.357’ vervangen
door ‘€ 60.280’». Art. 2.13 stays 36%.

The 1,37% and 2,70% are still the final percentages for 2025 (Stcrt. 2026, 3708). They stay in the
text until a regulation sets newer ones; those of 2027 follow early in 2028. -/
@[artikel "Wet IB 2001" "5.2 lid 2 (Stcrt. 2026, 43889 en 3708), 5.3 lid 3 f, 5.5, 2.13 (2027)"]
def p2027Wettekst : Parameters where
  rendementBanktegoeden := pct 1.37
  rendementOverigeBezittingen := pct 6.38
  rendementSchulden := pct 2.70
  schuldendrempel := 3900
  schuldendrempelPartners := 7800
  heffingvrijVermogen := 60280
  tarief := pct 36

/-- The 2027 figures for provisional assessments: 1,27% for banktegoeden and 2,85% for schulden, the
rest as in `p2027Wettekst`.

UR IB 2001 art. 45abis, as changed by Stcrt. 2026, 43531, art. I onderdeel E: «In onderdeel a wordt
‘1,28%’ vervangen door ‘1,27%’» and «In onderdeel b wordt ‘2,70%’ vervangen door ‘2,85%’». -/
@[artikel "UR IB 2001" "45abis (2027)",
  modelkeuze "percentages voor de voorlopige aanslag, niet die van art. 5.2"]
def p2027Voorlopig : Parameters :=
  { p2027Wettekst with
    rendementBanktegoeden := pct 1.27
    rendementSchulden := pct 2.85 }

/-! ## 2. The forfait, from wealth to tax -/

/-- Whether the rules for full-year partners apply.

Art. 5.2 lid 5 and 5.3 lid 3 f: «Indien de belastingplichtige het gehele kalenderjaar dezelfde
partner heeft of voor de toepassing van artikel 2.17 geacht wordt te hebben gehad, ...». Model
simplification: who is a partner and the elections of art. 2.17 lid 7 and 8 are facts the caller
decides. -/
@[artikel "Wet IB 2001" "5.2 lid 5, 5.3 lid 3 f"]
inductive Situatie where
  /-- No full-year partner: everyone computes alone with their own assets (art. 2.17 lid 1). -/
  | zonderPartner
  /-- A full-year partner, or deemed so under art. 2.17: one joint computation. -/
  | metPartner

/-- Wealth on the peildatum (1 January), after exemptions and valuation, written `⟨banktegoeden,
overigeBezittingen, schulden⟩`.

Art. 5.2 lid 2 sorts assets into banktegoeden (the list of lid 3) and everything else. `schulden` is
the gross amount of the debts that art. 5.3 lid 3 a to e and lid 4 and art. 5.2 lid 4 let count,
before the threshold of art. 5.3 lid 3 f. For partners, pass the joint wealth (`Vermogen.tezamen`).
-/
@[artikel "Wet IB 2001" "5.2 lid 2 en 3, 5.3"]
structure Vermogen where
  /-- Banktegoeden, art. 5.2 lid 3. -/
  banktegoeden : Euro
  /-- Overige bezittingen: every bezitting of art. 5.3 lid 2 that is not a banktegoed. -/
  overigeBezittingen : Euro
  /-- Schulden of art. 5.3 lid 3, before the threshold of lid 3 f. -/
  schulden : Euro

attribute [artikel "Wet IB 2001" "5.2 lid 3"] Vermogen.banktegoeden
attribute [artikel "Wet IB 2001" "5.2 lid 2, 5.3 lid 2"] Vermogen.overigeBezittingen
attribute [artikel "Wet IB 2001" "5.3 lid 3"] Vermogen.schulden

/-- The wealth of the taxpayer and the partner together.

Art. 5.2 lid 5, third sentence: «... wordt bij de berekening van het rendement uitgegaan van de
waarde van de banktegoeden, de waarde van de overige bezittingen en de waarde van de schulden van de
belastingplichtige en zijn partner tezamen.» -/
@[artikel "Wet IB 2001" "5.2 lid 5"]
def Vermogen.tezamen (v w : Vermogen) : Vermogen where
  banktegoeden := v.banktegoeden + w.banktegoeden
  overigeBezittingen := v.overigeBezittingen + w.overigeBezittingen
  schulden := v.schulden + w.schulden

/-- The debt threshold that applies: in 2026 € 3.800 alone and € 7.600 for full-year partners
together.

Art. 5.3 lid 3 f: «... wordt het in de eerste volzin, onderdeel f, genoemde bedrag voor de
belastingplichtige en zijn partner gezamenlijk op € 7.600 gesteld.» -/
@[artikel "Wet IB 2001" "5.3 lid 3 f"]
def schuldendrempelVan (p : Parameters) : Situatie → Euro
  | .zonderPartner => p.schuldendrempel
  | .metPartner => p.schuldendrempelPartners

/-- The heffingvrij vermogen that applies; for full-year partners the sum of both amounts.

Art. 5.5: «Het heffingvrije vermogen bedraagt € 59.357.» Art. 5.2 lid 5, second sentence: «... voor
zover die gezamenlijke rendementsgrondslag meer bedraagt dan het heffingvrije vermogen van de
belastingplichtige en zijn partner.» -/
@[artikel "Wet IB 2001" "5.5, 5.2 lid 5"]
def heffingvrijVermogenVan (p : Parameters) : Situatie → Euro
  | .zonderPartner => p.heffingvrijVermogen
  | .metPartner => p.heffingvrijVermogen + p.heffingvrijVermogen

/-- The debts that count: the part above the threshold.

Art. 5.3 lid 3 f: debts count «alleen ... voorzover de gezamenlijke waarde daarvan meer bedraagt dan
€ 3.800». Because this limits what «schulden» are, the same reduced amount is used in the rendement
(art. 5.2 lid 2) and in the rendementsgrondslag (art. 5.3 lid 1). -/
@[artikel "Wet IB 2001" "5.3 lid 3 f"]
def schuldenInAanmerking (p : Parameters) (s : Situatie) (v : Vermogen) : Euro :=
  voorZoverMeerDan v.schulden (schuldendrempelVan p s)

/-- The rendementsgrondslag: assets minus the debts that count. It can be negative.

Art. 5.3 lid 1: «De rendementsgrondslag is de waarde van de bezittingen verminderd met de waarde van
de schulden.» -/
@[artikel "Wet IB 2001" "5.3 lid 1"]
def rendementsgrondslag (p : Parameters) (s : Situatie) (v : Vermogen) : Euro :=
  v.banktegoeden + v.overigeBezittingen - schuldenInAanmerking p s v

/-- The rendement: the deemed return in euros on all wealth, never below nil.

Art. 5.2 lid 2: «Het rendement is de som van 1,37% van de waarde van de banktegoeden op de peildatum
en 6% van de waarde van de overige bezittingen op de peildatum, verminderd met 2,70% van de waarde
van de schulden op de peildatum. Indien het ingevolge de tweede zin berekende rendement negatief is,
wordt het rendement op nihil gesteld.» For partners the values are those of both together (art. 5.2
lid 5). -/
@[artikel "Wet IB 2001" "5.2 lid 2"]
def rendement (p : Parameters) (s : Situatie) (v : Vermogen) : Euro :=
  max 0 (p.rendementBanktegoeden * v.banktegoeden
      + p.rendementOverigeBezittingen * v.overigeBezittingen
      - p.rendementSchulden * schuldenInAanmerking p s v)

/-- The effective return percentage, as a fraction (0,058 is 5,8%).

Art. 5.2 lid 2, first sentence: «Het effectieve rendementspercentage wordt gesteld op het rendement
gedeeld door de rendementsgrondslag.» The law does not say what happens with a rendementsgrondslag
of nil or less. Lean's `x / 0` is 0, and it does not matter: the voordeel is nil then
(`voordeelUitSparenEnBeleggen_eq_zero`). -/
@[artikel "Wet IB 2001" "5.2 lid 2"]
def effectiefRendementspercentage (p : Parameters) (s : Situatie) (v : Vermogen) : ℚ :=
  rendement p s v / rendementsgrondslag p s v

/-- The grondslag sparen en beleggen: the rendementsgrondslag above the heffingvrij vermogen.

Art. 5.2 lid 1: «De grondslag sparen en beleggen is de rendementsgrondslag aan het begin van het
kalenderjaar (peildatum) voor zover die rendementsgrondslag meer bedraagt dan het heffingvrije
vermogen.» Lid 5 says the same for the gezamenlijke grondslag of partners. -/
@[artikel "Wet IB 2001" "5.2 lid 1, 5.2 lid 5"]
def grondslagSparenEnBeleggen (p : Parameters) (s : Situatie) (v : Vermogen) : Euro :=
  voorZoverMeerDan (rendementsgrondslag p s v) (heffingvrijVermogenVan p s)

/-- The voordeel uit sparen en beleggen, the taxable deemed return, of a person without a full-year
partner.

Art. 5.2 lid 1: «Het voordeel uit sparen en beleggen wordt gesteld op het product van het effectieve
rendementspercentage, bedoeld in het tweede lid, en de grondslag sparen en beleggen.» For part-year
residence apply `naarTijdsgelang`. -/
@[artikel "Wet IB 2001" "5.2 lid 1"]
def voordeelUitSparenEnBeleggen (p : Parameters) (v : Vermogen) : Euro :=
  effectiefRendementspercentage p .zonderPartner v * grondslagSparenEnBeleggen p .zonderPartner v

/-- The part of the joint grondslag that one partner takes: the share `aandeel` (between 0 and 1)
the partners choose.

Art. 2.17 lid 2: the joint grondslag belongs to the partners «in de onderlinge verhouding die zij
daarvoor ieder jaar bij het doen van aangifte kiezen.» The other partner has `1 - aandeel`; without
a choice it is one half (`aandeelZonderKeuze`). -/
@[artikel "Wet IB 2001" "2.17 lid 2, 5.2 lid 5"]
def toegerekendeGrondslag (p : Parameters) (gezamenlijk : Vermogen) (aandeel : ℚ) : Euro :=
  aandeel * grondslagSparenEnBeleggen p .metPartner gezamenlijk

/-- The split when the partners chose none: half each.

Art. 2.17 lid 3: «... de gezamenlijke grondslag sparen en beleggen wordt geacht bij de
belastingplichtige en zijn partner voor de helft tot hun bezit te behoren ... voorzover zij daarvoor
geen onderlinge verhouding hebben gekozen.» -/
@[artikel "Wet IB 2001" "2.17 lid 3"]
def aandeelZonderKeuze : ℚ := 1 / 2

/-- The voordeel uit sparen en beleggen of one full-year partner: the effective percentage of the
joint wealth times this partner's part of the joint grondslag.

Art. 5.2 lid 5: «... wordt bij de toepassing van het eerste lid uitgegaan van het op grond van
artikel 2.17 aan hem toegerekende gedeelte van de gezamenlijke grondslag sparen en beleggen. ... Bij
de berekening van het effectieve rendementspercentage wordt hierbij uitgegaan van de gezamenlijke
rendementsgrondslag ...» `gezamenlijk` is the wealth of both (`Vermogen.tezamen`). -/
@[artikel "Wet IB 2001" "5.2 lid 1, 5.2 lid 5"]
def voordeelUitSparenEnBeleggenPartner (p : Parameters) (gezamenlijk : Vermogen) (aandeel : ℚ) :
    Euro :=
  effectiefRendementspercentage p .metPartner gezamenlijk *
    toegerekendeGrondslag p gezamenlijk aandeel

/-- The voordeel of someone who becomes or stops being a Dutch resident during the year: one twelfth
per whole calendar month.

Art. 5.2 lid 6: «... wordt het voordeel uit sparen en beleggen naar tijdsgelang herleid, waarbij
gedeelten van kalendermaanden worden verwaarloosd.» The caller counts `heleMaanden` (`Fin 13` keeps
it between 0 and 12). After a death there is no proration: the lid excepts liability that ends «door
overlijden». No official example for this lid was found; the 2025 paper form reads the same words in
art. 7.7 lid 4 the same way. -/
@[artikel "Wet IB 2001" "5.2 lid 6"]
def naarTijdsgelang (voordeel : Euro) (heleMaanden : Fin 13) : Euro :=
  voordeel * (heleMaanden : ℕ) / 12

/-- Box 3 tax: 36% of the belastbaar inkomen uit sparen en beleggen.

Art. 2.13: «De belasting op het belastbare inkomen uit sparen en beleggen (afdeling 5.1
respectievelijk afdeling 7.4) bedraagt 36%.» The belastbaar inkomen comes after the
tegenbewijsregeling and the persoonsgebonden aftrek
(`NlTax.Box3.belastbaarInkomenSparenEnBeleggen`). -/
@[artikel "Wet IB 2001" "2.13"]
def belastingBox3 (p : Parameters) (belastbaarInkomen : Euro) : Euro :=
  p.tarief * belastbaarInkomen

/-! ## 3. The exemptions with an amount (afdelingen 5.2 and 5.3) -/

/-- The amounts of the box 3 exemptions that have one, for one person and for full-year partners
together.

They are in art. 5.10 a and d, 5.13 lid 1 and 5.32a, and in Invoeringswet IB 2001, hoofdstuk 2, art.
I, onderdeel AN, which prints the same amounts for old capital insurance as art. 5.32a. Each is
quoted at the function that uses it. -/
@[artikel "Wet IB 2001" "5.10 a en d, 5.13 lid 1, 5.32a"]
structure Vrijstellingen where
  /-- Art. 5.10 a: the amount for death-cover life insurance and funeral benefits in kind. -/
  uitvaartverzekering : Euro
  /-- Art. 5.10 d, first amount: cash, chip-card money and vouchers of one person. -/
  contantGeld : Euro
  /-- Art. 5.10 d, second amount: the same for full-year partners together. -/
  contantGeldPartners : Euro
  /-- Art. 5.13 lid 1, first sentence: green investments of one person. -/
  groeneBeleggingen : Euro
  /-- Art. 5.13 lid 1, second sentence: green investments of full-year partners together. -/
  groeneBeleggingenPartners : Euro
  /-- Art. 5.32a lid 1 and Invoeringswet IB 2001 onderdeel AN lid 1: old capital insurance of one
  person. -/
  kapitaalverzekering : Euro
  /-- Art. 5.32a lid 2: the same for full-year partners together. -/
  kapitaalverzekeringPartners : Euro

attribute [artikel "Wet IB 2001" "5.10 a"] Vrijstellingen.uitvaartverzekering
attribute [artikel "Wet IB 2001" "5.10 d"] Vrijstellingen.contantGeld
  Vrijstellingen.contantGeldPartners
attribute [artikel "Wet IB 2001" "5.13 lid 1"] Vrijstellingen.groeneBeleggingen
  Vrijstellingen.groeneBeleggingenPartners
attribute [artikel "Wet IB 2001" "5.32a; Invoeringswet IB 2001 hfst. 2 art. I onderdeel AN"]
  Vrijstellingen.kapitaalverzekering
  Vrijstellingen.kapitaalverzekeringPartners

/-- The exemption amounts in the statute text in force on 1 January 2026.

Art. 5.10 a «€ 8.904», 5.10 d «€ 672» and «€ 1.344», 5.13 lid 1 «€ 26.715» and «€ 53.430» (Stcrt.
2025, 40487), 5.32a «€ 123.428» and «€ 246.856» (Stb. 2025, 195; not indexed). -/
@[artikel "Wet IB 2001" "5.10 a en d, 5.13 lid 1, 5.32a (tekst per 2026-01-01)"]
def vrijstellingen2026 : Vrijstellingen where
  uitvaartverzekering := 8904
  contantGeld := 672
  contantGeldPartners := 1344
  groeneBeleggingen := 26715
  groeneBeleggingenPartners := 53430
  kapitaalverzekering := 123428
  kapitaalverzekeringPartners := 246856

/-- The exemption amounts for 2025.

Art. 5.10 a «€ 8.769», 5.10 d «€ 661» and «€ 1.322», 5.13 lid 1 «€ 26.312» and «€ 52.624», as in
force on 1 January 2025 (Stcrt. 2024, 38492). Art. 5.32a «€ 123.428» and «€ 246.856» came in on 19
July 2025 and works back to 1 January 2023 (Stb. 2025, 195). -/
@[artikel "Wet IB 2001" "5.10 a en d, 5.13 lid 1 (tekst per 2025-01-01), 5.32a (Stb. 2025, 195)"]
def vrijstellingen2025 : Vrijstellingen where
  uitvaartverzekering := 8769
  contantGeld := 661
  contantGeldPartners := 1322
  groeneBeleggingen := 26312
  groeneBeleggingenPartners := 52624
  kapitaalverzekering := 123428
  kapitaalverzekeringPartners := 246856

/-- The exemption amounts for 2027.

Art. 5.10 a: «wordt ‘€ 8.904’ telkens vervangen door ‘€ 9.043’»; 5.10 d: «wordt ‘€ 672’ vervangen
door ‘€ 683’ en wordt ‘€ 1.344’ vervangen door ‘€ 1.366’» (Stcrt. 2026, 43889, art. I onderdeel X).
Art. 5.13 lid 1 falls to «€ 200» and «€ 400» (Stb. 2025, 444, art. II onderdeel A), so almost no
green investment is exempt any more. Art. 5.32a is not indexed. -/
@[artikel "Wet IB 2001" "5.10 a en d, 5.13 lid 1, 5.32a (tekst per 2027-01-01)"]
def vrijstellingen2027 : Vrijstellingen where
  uitvaartverzekering := 9043
  contantGeld := 683
  contantGeldPartners := 1366
  groeneBeleggingen := 200
  groeneBeleggingenPartners := 400
  kapitaalverzekering := 123428
  kapitaalverzekeringPartners := 246856

/-- The cash exemption that applies: in 2026 € 672 alone and € 1.344 for full-year partners
together.

Art. 5.10 d: «... het genoemde bedrag voor de belastingplichtige en zijn partner gezamenlijk op
€ 1.344 wordt gesteld». -/
@[artikel "Wet IB 2001" "5.10 d"]
def contantGeldVrijstellingVan (q : Vrijstellingen) : Situatie → Euro
  | .zonderPartner => q.contantGeld
  | .metPartner => q.contantGeldPartners

/-- The exemption for green investments that applies: € 26.715 alone and € 53.430 for full-year
partners together in 2026, € 200 and € 400 in 2027.

Art. 5.13 lid 1: «... wordt het in de eerste volzin genoemde bedrag voor de belastingplichtige en
zijn partner gezamenlijk op € 53.430 gesteld.» -/
@[artikel "Wet IB 2001" "5.13 lid 1"]
def groeneVrijstellingVan (q : Vrijstellingen) : Situatie → Euro
  | .zonderPartner => q.groeneBeleggingen
  | .metPartner => q.groeneBeleggingenPartners

/-- The amount for old capital insurance that applies: € 123.428 alone, € 246.856 for full-year
partners together.

Invoeringswet IB 2001, onderdeel AN lid 2: «... wordt het in het eerste lid genoemde bedrag voor de
belastingplichtige en zijn partner gezamenlijk op € 246 856 gesteld.» Art. 5.32a lid 1 and 2 use the
same amounts in the tegenbewijsregeling. -/
@[artikel "Wet IB 2001" "5.32a; Invoeringswet IB 2001 hfst. 2 art. I onderdeel AN"]
def kapitaalverzekeringVrijstellingVan (q : Vrijstellingen) : Situatie → Euro
  | .zonderPartner => q.kapitaalverzekering
  | .metPartner => q.kapitaalverzekeringPartners

/-- One holder's rights on one insured person from life insurance that pays only on death, or from
funeral insurance in kind.

Art. 5.10 a: «rechten op kapitaalsuitkeringen of prestaties uit levensverzekering, uitsluitend
bestaande uit een kapitaalsuitkering bij overlijden van de belastingplichtige, zijn partner of een
bloed- of aanverwant, dan wel op prestaties in natura ter zake van de verzorging van een uitvaart».
-/
@[artikel "Wet IB 2001" "5.10 a"]
structure Uitvaartverzekering where
  /-- 1°: «de som van het verzekerde kapitaal uit dergelijke levensverzekeringen per verzekerde». -/
  verzekerdKapitaal : Euro
  /-- The value of these rights on the peildatum; 2° adds the values up per holder. -/
  waarde : Euro

attribute [artikel "Wet IB 2001" "5.10 a, onder 1°"] Uitvaartverzekering.verzekerdKapitaal
attribute [artikel "Wet IB 2001" "5.10 a, onder 2°"] Uitvaartverzekering.waarde

/-- The value of one holder's death-cover insurance that counts as an asset: nothing, or every
policy on a person insured for more than € 8.904, for its whole value.

Art. 5.10 a exempts the rights «mits: 1°. de som van het verzekerde kapitaal uit dergelijke
levensverzekeringen per verzekerde niet meer bedraagt dan € 8.904; dan wel indien de som van het
verzekerde kapitaal meer bedraagt dan € 8.904: 2°. de som van de waarde van die rechten per persoon
niet meer bedraagt dan € 8.904». `houder` has one entry per insured person. There is no exempt first
slice.

Model choice: the sum of 2° covers all rights of the holder, also those exempt under 1°. The
Belastingdienst looks at the value «van al uw polissen samen» (Fiscale informatie 2026, 13.3.5.1).
For the other reading, leave the rights that meet 1° out of `houder`. -/
@[artikel "Wet IB 2001" "5.10 a"]
def uitvaartverzekeringInAanmerking (q : Vrijstellingen) (houder : List Uitvaartverzekering) :
    Euro :=
  if (houder.map Uitvaartverzekering.waarde).sum ≤ q.uitvaartverzekering then 0
  else ((houder.filter (fun u => q.uitvaartverzekering < u.verzekerdKapitaal)).map
    Uitvaartverzekering.waarde).sum

/-- The part of cash, chip-card money and vouchers that counts: what is above the exemption.

Art. 5.10 d: «geld, elektronisch geld in de vorm van een chipkaart, alsmede vermogensrechten die
zijn bestemd voor het doen van consumentenaankopen zoals cadeaubonnen, voor een bedrag van in totaal
€ 672». For partners `contant` is the joint amount. -/
@[artikel "Wet IB 2001" "5.10 d"]
def contantGeldInAanmerking (q : Vrijstellingen) (s : Situatie) (contant : Euro) : Euro :=
  voorZoverMeerDan contant (contantGeldVrijstellingVan q s)

/-- The part of old capital insurance that counts: what is above the exemption.

Invoeringswet IB 2001, hoofdstuk 2, art. I, onderdeel AN, lid 1: «Tot de bezittingen, bedoeld in
artikel 5.3, tweede lid, van de Wet inkomstenbelasting 2001 behoren niet rechten op
kapitaalsuitkeringen uit op 14 september 1999 bestaande levensverzekeringen tot een gezamenlijk
bedrag van maximaal € 123 428.» `waarde` is the joint value of the rights that meet lid 1 and 3 (no
increase or extension after 13 September 1999), which are facts. Lid 4 ends the exemption on 14
September 2029. -/
@[artikel "Invoeringswet IB 2001" "hfst. 2 art. I onderdeel AN lid 1 tot en met 3"]
def kapitaalverzekeringInAanmerking (q : Vrijstellingen) (s : Situatie) (waarde : Euro) : Euro :=
  voorZoverMeerDan waarde (kapitaalverzekeringVrijstellingVan q s)

/-- Wealth on the peildatum after valuation and before the exemptions with an amount.
`naVrijstellingen` applies them.

Every item goes into one field. For partners pass the joint wealth
(`VermogenVoorVrijstellingen.tezamen`).

Model choice: chip-card money and vouchers go with cash, and what counts goes to the banktegoeden.
Art. 5.2 lid 3 c names only «contant geld», and the law does not say which items the € 672 comes off
first. The Belastingdienst does the same: «Ook het saldo op een chipkaart, de waarde van
cadeaubonnen, vouchers en dergelijke horen bij contant geld» (Fiscale informatie 2026, 13.3.8). -/
@[artikel "Wet IB 2001" "5.2 lid 2 en 3, 5.3, 5.10 a en d, 5.13"]
structure VermogenVoorVrijstellingen where
  /-- Banktegoeden (art. 5.2 lid 3) other than cash and green deposits. -/
  banktegoeden : Euro
  /-- Overige bezittingen other than the exempt kinds below. -/
  overigeBezittingen : Euro
  /-- Schulden of art. 5.3 lid 3, before the threshold of lid 3 f. -/
  schulden : Euro
  /-- Art. 5.10 d: cash, chip-card money and vouchers, all together. -/
  contantGeld : Euro := 0
  /-- Art. 5.10 a: death-cover insurance rights, one list per holder («per persoon») with one entry
  per insured person. -/
  uitvaartverzekeringen : List (List Uitvaartverzekering) := []
  /-- Invoeringswet IB 2001 onderdeel AN: old capital insurance, all together. -/
  kapitaalverzekeringen : Euro := 0
  /-- Art. 5.13 with 5.2 lid 3: green investments that are banktegoeden. -/
  groeneBanktegoeden : Euro := 0
  /-- Art. 5.13: green investments that are overige bezittingen (shares in or loans to green
  funds). -/
  groeneOverigeBezittingen : Euro := 0

attribute [artikel "Wet IB 2001" "5.2 lid 3"] VermogenVoorVrijstellingen.banktegoeden
attribute [artikel "Wet IB 2001" "5.2 lid 2, 5.3 lid 2"]
  VermogenVoorVrijstellingen.overigeBezittingen
attribute [artikel "Wet IB 2001" "5.3 lid 3"] VermogenVoorVrijstellingen.schulden
attribute [artikel "Wet IB 2001" "5.10 d"] VermogenVoorVrijstellingen.contantGeld
attribute [artikel "Wet IB 2001" "5.10 a"] VermogenVoorVrijstellingen.uitvaartverzekeringen
attribute [artikel "Invoeringswet IB 2001" "hfst. 2 art. I onderdeel AN"]
  VermogenVoorVrijstellingen.kapitaalverzekeringen
attribute [artikel "Wet IB 2001" "5.13, 5.14"] VermogenVoorVrijstellingen.groeneBanktegoeden
  VermogenVoorVrijstellingen.groeneOverigeBezittingen

/-- The wealth before exemptions of the taxpayer and the partner together.

Art. 5.2 lid 5: the values «van de belastingplichtige en zijn partner tezamen». Art. 5.10 d, 5.13
lid 1 and Invoeringswet IB 2001, onderdeel AN lid 2, apply their partner amounts to the joint items.
-/
@[artikel "Wet IB 2001" "5.2 lid 5, 5.10 d, 5.13 lid 1"]
def VermogenVoorVrijstellingen.tezamen (v w : VermogenVoorVrijstellingen) :
    VermogenVoorVrijstellingen where
  banktegoeden := v.banktegoeden + w.banktegoeden
  overigeBezittingen := v.overigeBezittingen + w.overigeBezittingen
  schulden := v.schulden + w.schulden
  contantGeld := v.contantGeld + w.contantGeld
  uitvaartverzekeringen := v.uitvaartverzekeringen ++ w.uitvaartverzekeringen
  kapitaalverzekeringen := v.kapitaalverzekeringen + w.kapitaalverzekeringen
  groeneBanktegoeden := v.groeneBanktegoeden + w.groeneBanktegoeden
  groeneOverigeBezittingen := v.groeneOverigeBezittingen + w.groeneOverigeBezittingen

/-- The exempt part of the green overige bezittingen, which take the exemption first.

Art. 5.13 lid 2: «Indien een belastingplichtige zowel groene beleggingen in de vorm van een of meer
banktegoeden als groene beleggingen in de vorm van overige bezittingen heeft, wordt het eerste lid
toegepast op die overige bezittingen en uitsluitend voor de resterende ruimte op die banktegoeden.»

Model choice: for partners the order is applied to the couple as one. The text does not say what
happens when one partner holds only green overige bezittingen and the other only green deposits. -/
@[artikel "Wet IB 2001" "5.13 lid 1 en 2"]
def groenVrijgesteldOverig (q : Vrijstellingen) (s : Situatie) (w : VermogenVoorVrijstellingen) :
    Euro :=
  min w.groeneOverigeBezittingen (groeneVrijstellingVan q s)

/-- The exempt part of the green banktegoeden: only the room the overige bezittingen left.

Art. 5.13 lid 2: «... en uitsluitend voor de resterende ruimte op die banktegoeden.» -/
@[artikel "Wet IB 2001" "5.13 lid 2"]
def groenVrijgesteldBank (q : Vrijstellingen) (s : Situatie) (w : VermogenVoorVrijstellingen) :
    Euro :=
  min w.groeneBanktegoeden (groeneVrijstellingVan q s - groenVrijgesteldOverig q s w)

/-- The green investments exempted on the peildatum, the base of the korting voor groene
beleggingen.

Art. 8.19 lid 2: «De korting voor groene beleggingen bedraagt 0,1% van het bedrag dat ingevolge
artikel 5.13 op de peildatum is vrijgesteld.» For partners this is the joint amount;
`toegerekendeGroeneVrijstelling` splits it. -/
@[artikel "Wet IB 2001" "5.13, 8.19 lid 2"]
def vrijgesteldeGroeneBeleggingen (q : Vrijstellingen) (s : Situatie)
    (w : VermogenVoorVrijstellingen) : Euro :=
  groenVrijgesteldOverig q s w + groenVrijgesteldBank q s w

/-- The death-cover insurance that counts, over all holders. Each partner has the full € 8.904 for
their own policies; art. 5.10 a («per persoon») has no joint amount. -/
@[artikel "Wet IB 2001" "5.10 a"]
def uitvaartverzekeringenInAanmerking (q : Vrijstellingen) (l : List (List Uitvaartverzekering)) :
    Euro :=
  (l.map (uitvaartverzekeringInAanmerking q)).sum

/-- The wealth after the exemptions with an amount, ready for the forfait.

The exempt items «behoren niet» to the bezittingen (art. 5.10 a and d, 5.13, Invoeringswet IB 2001
onderdeel AN). Cash above the exemption and the green deposits left go to the banktegoeden. Counted
death-cover insurance, old capital insurance and the green overige bezittingen left go to the
overige bezittingen (art. 5.2 lid 2 and 3). Debts do not change. -/
@[artikel "Wet IB 2001"
  "5.2 lid 2 en 3, 5.10 a en d, 5.13; Invoeringswet IB 2001 hfst. 2 art. I onderdeel AN"]
def naVrijstellingen (q : Vrijstellingen) (s : Situatie) (w : VermogenVoorVrijstellingen) :
    Vermogen where
  banktegoeden := w.banktegoeden + contantGeldInAanmerking q s w.contantGeld
    + (w.groeneBanktegoeden - groenVrijgesteldBank q s w)
  overigeBezittingen := w.overigeBezittingen
    + uitvaartverzekeringenInAanmerking q w.uitvaartverzekeringen
    + kapitaalverzekeringInAanmerking q s w.kapitaalverzekeringen
    + (w.groeneOverigeBezittingen - groenVrijgesteldOverig q s w)
  schulden := w.schulden

/-- The share of the joint green korting that goes to this partner: the same as their share of the
joint grondslag, or all of it to the partner with the higher verzamelinkomen when that grondslag is
nil.

Art. 2.17 lid 2: the korting comes to the partners «in de verhouding die op grond van dit artikel
wordt toegepast voor de gezamenlijke grondslag sparen en beleggen. Indien de gezamenlijke grondslag
sparen en beleggen van de belastingplichtige en zijn partner nihil bedraagt, wordt de korting in
aanmerking genomen bij degene met het hoogste verzamelinkomen.» With equal incomes it goes to
«degene met de hoogste leeftijd».

`ouderDanPartner` says whether this partner is the older one. Model simplification: with the same
income and the same age the law names nobody, and `ouderDanPartner` decides. -/
@[artikel "Wet IB 2001" "2.17 lid 2, tweede tot en met vierde volzin"]
def aandeelKortingGroeneBeleggingen (aandeel : ℚ)
    (gezamenlijkeGrondslag verzamelinkomen verzamelinkomenPartner : Euro) (ouderDanPartner : Bool) :
    ℚ :=
  if gezamenlijkeGrondslag = 0 then
    if verzamelinkomenPartner < verzamelinkomen then 1
    else if verzamelinkomen < verzamelinkomenPartner then 0
    else if ouderDanPartner then 1 else 0
  else aandeel

/-- The part of the joint exempt green amount whose korting goes to this partner, the input
`Heffingskortingen.Persoon.groeneVrijstelling`.

Art. 8.19 lid 1: with a joint exemption «geldt de korting voor de belastingplichtige en zijn partner
gezamenlijk.» Art. 2.17 lid 2 splits it. The korting is 0,1% of the amount, so splitting the amount
splits the korting in the same ratio. -/
@[artikel "Wet IB 2001" "8.19 lid 1, 2.17 lid 2"]
def toegerekendeGroeneVrijstelling (gezamenlijkVrijgesteld : Euro) (aandeel : ℚ)
    (gezamenlijkeGrondslag verzamelinkomen verzamelinkomenPartner : Euro) (ouderDanPartner : Bool) :
    Euro :=
  aandeelKortingGroeneBeleggingen aandeel gezamenlijkeGrondslag verzamelinkomen
    verzamelinkomenPartner ouderDanPartner * gezamenlijkVrijgesteld

/-! ## 4. Moves around 1 January (art. 5.24) -/

/-- What the taxpayer did around the peildatum, for art. 5.24.

The «Na» fields are the highest or lowest value «op enig na die peildatum gelegen moment» within
«een aaneengesloten periode van drie maanden die aanvangt voor en eindigt na die peildatum». Model
simplification: one answer on business reasons for all acts. If only some acts had them («voor
zover»), pass only the amounts of the other acts. -/
@[artikel "Wet IB 2001" "5.24 lid 1 en 2"]
structure Peildatumarbitrage where
  /-- Lid 1: overige bezittingen turned into banktegoeden by own acts before the peildatum. -/
  omgezetInBanktegoeden : Euro
  /-- Lid 1: the highest value of the overige bezittingen after the peildatum in the period. -/
  hoogsteOverigeBezittingenNa : Euro
  /-- Lid 1: the lowest value of the banktegoeden after the peildatum in the period. -/
  laagsteBanktegoedenNa : Euro
  /-- Lid 2: debt taken on by own acts before the peildatum, the money put in the bank. -/
  aangeganeSchulden : Euro := 0
  /-- Lid 2: the lowest value of the schulden after the peildatum in the period. -/
  laagsteSchuldenNa : Euro := 0
  /-- Lid 1 and 2, last sentence: the taxpayer shows business reasons. -/
  zakelijkeOverwegingen : Bool := false

attribute [artikel "Wet IB 2001" "5.24 lid 1"] Peildatumarbitrage.omgezetInBanktegoeden
  Peildatumarbitrage.hoogsteOverigeBezittingenNa Peildatumarbitrage.laagsteBanktegoedenNa
attribute [artikel "Wet IB 2001" "5.24 lid 2"] Peildatumarbitrage.aangeganeSchulden
  Peildatumarbitrage.laagsteSchuldenNa
attribute [artikel "Wet IB 2001" "5.24 lid 1 en 2, laatste volzin"]
  Peildatumarbitrage.zakelijkeOverwegingen

/-- The amount moved back from the banktegoeden to the overige bezittingen when investments were
sold shortly before 1 January and bought back soon after.

Art. 5.24 lid 1: the acts «worden ... voor de toepassing van artikel 5.2 geacht niet te hebben
plaatsgevonden, voor zover zowel de waarde van zijn overige bezittingen op enig na die peildatum
gelegen moment in die periode hoger is dan de waarde van zijn overige bezittingen op die peildatum
als de waarde van zijn banktegoeden op enig na die peildatum gelegen moment in die periode lager is
dan de waarde van zijn banktegoeden op die peildatum. De eerste zin is niet van toepassing voor
zover de belastingplichtige aannemelijk maakt dat aan zijn handelingen zakelijke overwegingen ten
grondslag lagen.»

The correction is the smallest of the amount sold, the rise of the overige bezittingen after 1
January and the fall of the banktegoeden after it. `v` is the wealth on the peildatum. Model choice:
the text has no explicit cap by the amount sold. The Belastingdienst applies one («Verkocht u op 12
december geen € 100.000 maar € 80.000? Dan corrigeert u beide bedragen met € 80.000», Fiscale
informatie 2025, 32). -/
@[artikel "Wet IB 2001" "5.24 lid 1"]
def arbitrageCorrectieOverigeBezittingen (v : Vermogen) (a : Peildatumarbitrage) : Euro :=
  if a.zakelijkeOverwegingen then 0
  else max 0 (min a.omgezetInBanktegoeden
    (min (a.hoogsteOverigeBezittingenNa - v.overigeBezittingen)
      (v.banktegoeden - a.laagsteBanktegoedenNa)))

/-- The debt that is undone when money was borrowed shortly before 1 January and repaid soon after.

Art. 5.24 lid 2: the acts «worden ... voor de toepassing van artikel 5.2 geacht niet te hebben
plaatsgevonden, voor zover de waarde van zijn schulden op enig na die peildatum gelegen moment in
die periode lager is dan de waarde van zijn schulden op die peildatum», with the same exception for
business reasons. The correction is the smaller of the debt taken on and the fall of the debts after
1 January. -/
@[artikel "Wet IB 2001" "5.24 lid 2"]
def arbitrageCorrectieSchulden (v : Vermogen) (a : Peildatumarbitrage) : Euro :=
  if a.zakelijkeOverwegingen then 0
  else max 0 (min a.aangeganeSchulden (v.schulden - a.laagsteSchuldenNa))

/-- The wealth on 1 January as if the moves around it had not taken place.

Art. 5.24 lid 1 moves its correction from the banktegoeden back to the overige bezittingen; lid 2
takes its correction off the schulden and off the banktegoeden. `v` is the wealth after exemptions,
and the values in `a` must be on the same basis.

Model choice: the text does not say that the undone loan also leaves the banktegoeden. We take it
out, as the explanation describes the act («meer schulden worden aangegaan waardoor de waarde van de
banktegoeden navenant wordt verhoogd», Kamerstuk 36204 nr. 3). If the money went elsewhere, the
caller adjusts. Model simplification: the text compares each partner's own values; with joint values
the couple is tested as one. -/
@[artikel "Wet IB 2001" "5.24 lid 1 en 2"]
def naPeildatumarbitrage (v : Vermogen) (a : Peildatumarbitrage) : Vermogen where
  banktegoeden := v.banktegoeden - arbitrageCorrectieOverigeBezittingen v a
    - arbitrageCorrectieSchulden v a
  overigeBezittingen := v.overigeBezittingen + arbitrageCorrectieOverigeBezittingen v a
  schulden := v.schulden - arbitrageCorrectieSchulden v a

/-! ## 5. The value of a let home (art. 5.20; UB IB 2001 art. 17a and 17b) -/

/-- The ratio for a rent of nil: 100%, the full WOZ value.

Model choice (law silent): the first row of the table in UB IB 2001 art. 17a lid 2 starts above 0%,
so a rent of nil is in no row. Our reading, which no source confirms, is that a dwelling used for no
rent is not let, so that art. 5.20 lid 3 does not apply. -/
@[modelkeuze "huur van 0% valt in geen rij van art. 17a lid 2 UB IB 2001; gekozen: 100%"]
def leegwaarderatioZonderHuur : ℚ := 1

/-- The leegwaarderatio: the part of the WOZ value that counts for a let home, by its yearly rent as
a percentage of that value (`huurPercentage = 3.29` is 3,29%).

UB IB 2001 art. 17a lid 2: «Bij een voor het enkele gebruik van de woning verschuldigde jaarlijkse
huur of pacht als percentage van de WOZ-waarde van: meer dan | maar niet meer dan | bedraagt de
leegwaarde ratio
    0% | 1% | 73%
    1% | 2% | 79%
    2% | 3% | 84%
    3% | 4% | 90%
    4% | 5% | 95%
    5% | – | 100%»
The table makes the value jump: one euro of rent more can raise it by 5% or 6% of the WOZ value. -/
@[artikel "UB IB 2001" "17a lid 2"]
def leegwaarderatio (huurPercentage : ℚ) : ℚ :=
  if huurPercentage ≤ 0 then leegwaarderatioZonderHuur
  else if huurPercentage ≤ 1 then pct 73
  else if huurPercentage ≤ 2 then pct 79
  else if huurPercentage ≤ 3 then pct 84
  else if huurPercentage ≤ 4 then pct 90
  else if huurPercentage ≤ 5 then pct 95
  else pct 100

/-- The yearly rent for the table: twelve times the monthly rent on 1 January.

UB IB 2001 art. 17a lid 3: «De jaarlijkse huur of pacht, bedoeld in het tweede lid, wordt gesteld op
twaalf maal de maandelijkse huur, onderscheidenlijk pacht, zoals die geldt aan het begin van het
kalenderjaar.» It is the bare rent («voor het enkele gebruik van de woning», lid 2), without service
charges. -/
@[artikel "UB IB 2001" "17a lid 3"]
def jaarhuur (maandhuur : Euro) : Euro := 12 * maandhuur

/-- The value of a ground rent (erfpachtcanon): seventeen times its yearly amount.

UB IB 2001 art. 17b, first sentence: «De waarde van een erfpachtcanon als bedoeld in artikel 5.20,
vierde lid, van de wet wordt gesteld op het zeventienvoud van het jaarlijkse bedrag.» -/
@[artikel "UB IB 2001" "17b"]
def waardeErfpachtcanon (jaarlijkseCanon : Euro) : Euro := 17 * jaarlijkseCanon

/-- The WOZ value reduced for ground rent.

Art. 5.20 lid 4: «In geval van erfpacht wordt voor de toepassing van dit artikel en de daarop
berustende bepalingen het in het eerste of tweede lid bedoelde waardegegeven verminderd met een bij
algemene maatregel van bestuur vast te stellen waarde van de erfpachtcanon.» So the reduced value is
also the WOZ value of the leegwaarderatio table. -/
@[artikel "Wet IB 2001" "5.20 lid 4"]
def wozNaErfpacht (woz jaarlijkseCanon : Euro) : Euro := woz - waardeErfpachtcanon jaarlijkseCanon

/-- The WOZ value of the let part of a dwelling, by floor area.

UB IB 2001 art. 17a lid 5: «Indien de WOZ-waarde van dat deel niet is vastgesteld, wordt deze
bepaald door de totale WOZ-waarde van de woning te vermenigvuldigen met de verhuurde vierkante
meters en te delen door de totale oppervlakte van de woning.» -/
@[artikel "UB IB 2001" "17a lid 5"]
def wozVerhuurdDeel (woz verhuurdeM2 totaleM2 : ℚ) : Euro := woz * verhuurdeM2 / totaleM2

/-- The table value of a let home: the WOZ value times the leegwaarderatio.

UB IB 2001 art. 17a lid 1: «De waarde ... wordt gesteld op de op grond van artikel 5.20, eerste en
tweede lid, van de wet, in aanmerking te nemen waarde (WOZ-waarde) vermenigvuldigd met de
leegwaarderatio.» This is lid 1 and 2 only. `waardeVerhuurdeWoningUB` adds the € 20 000 reduction of
lid 4 and the market-value cap of lid 6. -/
@[artikel "UB IB 2001" "17a lid 1"]
def waardeVerhuurdeWoning (woz jaarhuur : Euro) : Euro :=
  woz * leegwaarderatio (jaarhuur / woz * 100)

/-- The box 3 value of a dwelling that is not the own home: the WOZ value, or the table value when
it is let with tenant protection and no exception applies.

Art. 5.20 lid 3: «Indien een woning geheel of gedeeltelijk wordt verhuurd en op deze verhuur
afdeling 5 van titel 4 van Boek 7 van het Burgerlijk Wetboek van toepassing is, ... wordt de waarde
gesteld op een bij algemene maatregel van bestuur vast te stellen percentage van het waardegegeven».
Lid 5 excepts a temporary lease under art. 7:271 BW (onderdeel a) and a rent that related parties
agreed and others would not have (onderdeel b).

`huurbescherming` says whether lid 3 applies, `uitzondering` whether lid 5 does; both are facts.
Model simplification: the home is let as a whole, and lid 4 and 6 of UB IB 2001 art. 17a are not
applied (use `waardeVerhuurdeWoningUB` for those). For a partly let home add the value of the let
part (`wozVerhuurdDeel`) to the WOZ value of the rest. -/
@[artikel "Wet IB 2001" "5.20 lid 1, 3 en 5"]
def waardeWoning (woz jaarhuur : Euro) (huurbescherming uitzondering : Bool) : Euro :=
  if huurbescherming && !uitzondering then waardeVerhuurdeWoning woz jaarhuur else woz

/-- The € 20 000 that comes off the WOZ value of a let home that is part of a building and cannot be
sold on its own.

UB IB 2001 art. 17a lid 4: «... wordt voor de toepassing van het eerste en het tweede lid de
WOZ-waarde van die woning verlaagd met een bedrag van € 20 000.» -/
@[artikel "UB IB 2001" "17a lid 4"]
def verlagingNietZelfstandigeWoning : Euro := 20000

/-- The WOZ value used in the table rules, after the € 20 000 reduction of UB IB 2001 art. 17a lid 4
where it applies.

The lowered value is used for the rent percentage of lid 2 and for the multiplication of lid 1.
`nietZelfstandigVervreemdbaar` says whether the conditions of lid 4 hold, which is a fact. -/
@[artikel "UB IB 2001" "17a lid 4"]
def wozVoorLeegwaarderatio (woz : Euro) (nietZelfstandigVervreemdbaar : Bool) : Euro :=
  if nietZelfstandigVervreemdbaar then woz - verlagingNietZelfstandigeWoning else woz

/-- The market-value cap: when the table value is at least 10% above the market value in let state,
the market value counts.

UB IB 2001 art. 17a lid 6: «Indien de waarde, bedoeld in het eerste lid, ten minste 10% hoger is dan
de waarde in het economische verkeer van de woning in verhuurde of verpachte staat op de
waardepeildatum, ..., wordt, in afwijking van het eerste lid, voor de toepassing van artikel 5.20,
derde lid, van de wet uitgegaan van die waarde in het economische verkeer.»

`waarde` is the table value; `waardeInVerhuurdeStaat` is `some m` when the taxpayer shows the market
value `m`, and `none` otherwise. Model choice: we follow the statute. The Belastingdienst words the
test as «10% of meer lager is dan de berekening volgens bovenstaande tabel» (Fiscale informatie
2026, 13.3.2.5), which is stricter. -/
@[artikel "UB IB 2001" "17a lid 6"]
def marktwaardeplafond (waarde : Euro) (waardeInVerhuurdeStaat : Option Euro) : Euro :=
  match waardeInVerhuurdeStaat with
  | none => waarde
  | some m => if m + pct 10 * m ≤ waarde then m else waarde

/-- The box 3 value of a home let with tenant protection under UB IB 2001 art. 17a lid 1, 2, 4 and
6: the table value on the lowered WOZ value, then the market-value cap.

Use it when art. 5.20 lid 3 applies and lid 5 does not. `woz` is the WOZ value after any ground-rent
reduction (`wozNaErfpacht`). For a partly let home (lid 5) pass the WOZ value of the let part
(`wozVerhuurdDeel`). -/
@[artikel "UB IB 2001" "17a lid 1, 2, 4 en 6"]
def waardeVerhuurdeWoningUB (woz jaarhuur : Euro) (nietZelfstandigVervreemdbaar : Bool)
    (waardeInVerhuurdeStaat : Option Euro) : Euro :=
  marktwaardeplafond
    (waardeVerhuurdeWoning (wozVoorLeegwaarderatio woz nietZelfstandigVervreemdbaar) jaarhuur)
    waardeInVerhuurdeStaat

/-- The value of the part of a building's ground rent that belongs to a let home under art. 17a
lid 4: twenty times its yearly amount.

UB IB 2001 art. 17b: «In afwijking van de eerste volzin wordt het deel van een erfpachtcanon dat kan
worden toegerekend aan een verhuurde woning als bedoeld in artikel 17a, vierde lid, gesteld op het
twintigvoud van het jaarlijkse bedrag.» The part is «naar rato van de, met inachtneming van artikel
17a, vierde lid, berekende, WOZ-waarden»: `wozWoning` is the lowered WOZ value of this home and
`wozOnderdelen` the sum for all independent parts of the building. `jaarlijkseCanon` is the ground
rent of the whole building. -/
@[artikel "UB IB 2001" "17b, tweede en derde volzin"]
def waardeErfpachtcanonNietZelfstandig (jaarlijkseCanon wozWoning wozOnderdelen : Euro) : Euro :=
  20 * (jaarlijkseCanon * wozWoning / wozOnderdelen)

/-! ## 6. The rounding steps of the Belastingdienst examples (practice, not law)

The whole-euro steps are in `NlTax.Basic`: «Rond alle bedragen af op hele euro's. U mag afronden in
uw voordeel.» (toelichting C-biljet 2025). -/

/-- Cut a number off at `decimalen` decimals.

The Belastingdienst does this with the share of the grondslag in the rendementsgrondslag, as a
percentage: at 2 decimals in its web examples, at 3 in the 2025 paper form («Rond af naar beneden op
3 cijfers achter de komma»). -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def afgekapt (decimalen : ℕ) (x : ℚ) : ℚ :=
  (⌊x * 10 ^ decimalen⌋ : ℚ) / 10 ^ decimalen

/-- The rendement as the Belastingdienst examples compute it: the returns on bank balances and other
assets each rounded down to whole euros, the debt return rounded with `schuldAfronding`.

The debt rounding is a parameter because the pages differ: 2.597,40 becomes 2.598 on the Dutch 2026
page and 2.597 on its English version. -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def rendementAfgerond (p : Parameters) (s : Situatie) (v : Vermogen) (schuldAfronding : ℚ → ℤ) :
    ℤ :=
  max 0 (heleEuroOmlaag (p.rendementBanktegoeden * v.banktegoeden)
      + heleEuroOmlaag (p.rendementOverigeBezittingen * v.overigeBezittingen)
      - schuldAfronding (p.rendementSchulden * schuldenInAanmerking p s v))

/-- The voordeel uit sparen en beleggen as the Belastingdienst examples compute it: the rounded
rendement times the cut-off percentage share, rounded down to whole euros.

Before rounding it equals `voordeelUitSparenEnBeleggen` (`aandeel` is 1) or the partner version. In
the official examples the rounding makes it up to € 3,40 lower. -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def voordeelAfgerond (p : Parameters) (s : Situatie) (v : Vermogen) (aandeel : ℚ)
    (decimalen : ℕ) (schuldAfronding : ℚ → ℤ) : ℤ :=
  heleEuroOmlaag ((rendementAfgerond p s v schuldAfronding : ℚ)
      * afgekapt decimalen
        (aandeel * grondslagSparenEnBeleggen p s v / rendementsgrondslag p s v * 100)
      / 100)

/-- Box 3 tax on a rounded voordeel, rounded down to whole euros. -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def belastingAfgerond (p : Parameters) (voordeel : ℤ) : ℤ :=
  heleEuroOmlaag (p.tarief * voordeel)

/-! ## Facts -/

/-- How partners split the joint grondslag does not change their total deemed return. -/
lemma voordeelPartner_som (p : Parameters) (v : Vermogen) (a : ℚ) :
    voordeelUitSparenEnBeleggenPartner p v a + voordeelUitSparenEnBeleggenPartner p v (1 - a) =
      effectiefRendementspercentage p .metPartner v *
        grondslagSparenEnBeleggen p .metPartner v := by
  simp only [voordeelUitSparenEnBeleggenPartner, toegerekendeGrondslag]
  ring

/-- If your wealth on 1 January is not above the heffingvrij vermogen, your deemed return is nil.
Exact claim: `rendementsgrondslag ≤ heffingvrijVermogen → voordeelUitSparenEnBeleggen = 0` for a
person without a full-year partner (art. 5.2 lid 1). -/
theorem voordeelUitSparenEnBeleggen_eq_zero (p : Parameters) (v : Vermogen)
    (h : rendementsgrondslag p .zonderPartner v ≤ p.heffingvrijVermogen) :
    voordeelUitSparenEnBeleggen p v = 0 := by
  have hg : grondslagSparenEnBeleggen p .zonderPartner v = 0 := max_eq_left (by
    simp only [heffingvrijVermogenVan]; linarith)
  simp [voordeelUitSparenEnBeleggen, hg]

end NlTax.Box3
