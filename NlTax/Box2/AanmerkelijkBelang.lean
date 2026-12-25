import NlTax.Basic

/-!
# Box 2: income from a substantial interest (hoofdstuk 4 and art. 2.12 Wet IB 2001)

Someone who holds at least 5% of a company has an aanmerkelijk belang in it. The dividend and the
gain on those shares are taxed in box 2: in 2026 24,5% up to € 68.843 and 31% above it, in 2027
23,5% and 29%.

In this file
* the figures of 2025 to 2027 and the tax table (art. 2.12), and how partners split the income
  (art. 2.17);
* who has an aanmerkelijk belang (art. 4.6 to 4.11);
* dividends and other benefits minus costs (art. 4.12, 4.15), repaid capital (art. 4.13, 4.33) and
  borrowing more than € 500.000 (2027: € 420.000) from the own company (art. 4.14a, 4.14b);
* the gain on a sale, a gift, a death or a liquidation (art. 4.17a to 4.24, 4.34, 4.39a, 4.39c);
* the belastbaar inkomen, losses over the years, and the belastingkorting for a loss that is left
  when the aanmerkelijk belang has ended (art. 4.1, 4.47 to 4.53).

Left out
* Facts the caller gives: who is a partner or lineal relative, what is a vervreemding (art. 4.16,
  4.17), market values, which debts count (art. 4.13 lid 4, 4.14a lid 6 and 7, 10a.23).
* The 5% test on winstbewijzen, cooperatives and funds (art. 4.6 c to f). Options, genotsrechten
  and funds (art. 4.3 to 4.5b) count only as the nominal values the caller passes.
* The forfait for investment bodies (art. 4.13 lid 1 a, 4.14, 4.27) and their bonus shares
  (art. 4.13 lid 1 e, 4.26).
* Moving to or from the Netherlands (art. 2.8, 4.14c, 4.14d, 4.16 lid 1 h, 4.25), non-residents
  (afdeling 7.3) and lucratief belang (art. 3.95b).
* Instalments, options and later price changes (art. 4.28 to 4.32), art. 4.12a, 4.24a, 4.24bis,
  partnerships that start or end (UB IB 2001 art. 15bis, 15ter), art. 4.49 lid 4 and 4.53 lid 5.
* Dividend tax. It is part of the gross dividend and is credited against the assessment later
  (art. 4.15 lid 4 a, 9.2 lid 1 b); the credit is not modelled.

Open questions (the definition named explains the choice)
* The tax on a belastbaar inkomen of nil or less (`belastingAanmerkelijkBelang`).
* How an indirect holding counts (`Soort`), and whether shares and options are added up
  (`heeftAanmerkelijkBelang`).
* Whether the family rule chains from relative to relative (`behoortTotAanmerkelijkBelang`).
* Whether a negative fictief regulier voordeel lowers the maximum (`maximumbedrag`).
* Whether partners first add up a gain and a loss (`gezamenlijkInkomen`).
* Whether set-off stops at nil (`verrekenJaar`), and the term of losses of 2018 and earlier
  (`termijnVoorwaarts`).
* Which year's percentage the belastingkorting uses (`belastingkortingVerlies`).

No rule rounds box 2 income or tax, so every amount is exact. Quotes and amounts in the docstrings
are those of 2026, unless another year is named.
-/

namespace NlTax.Box2

/-! ## Parameters and the tariff -/

/-- The year-dependent figures of box 2: the table of art. 2.12 and the amount of art. 4.14a lid 2
and 4.14b lid 1 and 2. -/
@[artikel "Wet IB 2001" "2.12, 4.14a lid 2, 4.14b lid 1 en 2"]
structure Parameters where
  /-- Kolom II of the first row, which is also kolom I of the second row (2026: 68.843). -/
  grensEersteSchijf : Euro
  /-- Kolom III of the second row, as printed (2026: 16.866). -/
  bedragTweedeSchijf : Euro
  /-- Kolom IV of the first row (2026: 24,5%). Art. 4.53 lid 2 also uses it. -/
  percentageEersteSchijf : ℚ
  /-- Kolom IV of the second row (2026: 31%). -/
  percentageTweedeSchijf : ℚ
  /-- The amount of art. 4.14a lid 2 (the base of the maximum) and art. 4.14b lid 1 and 2 (2026:
  500.000). -/
  maximumbedragSchulden : Euro

attribute [artikel "Wet IB 2001" "2.12 kolom I en II"] Parameters.grensEersteSchijf
attribute [artikel "Wet IB 2001" "2.12 kolom III"] Parameters.bedragTweedeSchijf
attribute [artikel "Wet IB 2001" "2.12 kolom IV"] Parameters.percentageEersteSchijf
  Parameters.percentageTweedeSchijf
attribute [artikel "Wet IB 2001" "4.14a lid 2, 4.14b lid 1 en 2"] Parameters.maximumbedragSchulden

/-- The 2026 figures, in force on 1 January 2026 (Stcrt. 2025, 40487, art. I onderdeel C).

Art. 2.12: «– | € 68.843 | – | 24,5%» and «€ 68.843 | – | € 16.866 | 31%». Art. 4.14a lid 2:
«Het maximumbedrag, bedoeld in het eerste lid, bedraagt € 500.000, [...]». -/
@[artikel "Wet IB 2001" "2.12, 4.14a lid 2 (tekst per 2026-01-01)"]
def p2026 : Parameters where
  grensEersteSchijf := 68843
  bedragTweedeSchijf := 16866
  percentageEersteSchijf := pct 24.5
  percentageTweedeSchijf := pct 31
  maximumbedragSchulden := 500000

/-- The 2025 figures, all law (text in force on 1 January 2025, Stcrt. 2024, 38492).

Art. 2.12: «– | € 67.804 | – | 24,5%» and «€ 67.804 | – | € 16.611 | 31%». Art. 4.14a lid 2:
«[...] bedraagt € 500.000, [...]». -/
@[artikel "Wet IB 2001" "2.12, 4.14a lid 2 (tekst per 2025-01-01)"]
def p2025 : Parameters where
  grensEersteSchijf := 67804
  bedragTweedeSchijf := 16611
  percentageEersteSchijf := pct 24.5
  percentageTweedeSchijf := pct 31
  maximumbedragSchulden := 500000

/-- The 2027 figures, in force on 1 January 2027.

The rates: «het als eerste vermelde percentage vervangen door «23,5%» en het als tweede vermelde
percentage vervangen door «29%»» (Stb. 2026, 489, art. II onderdeel A). Kolom III: «wordt ‘€ 16.866’
vervangen door ‘€ 16.178’» (Stcrt. 2026, 43889, art. I onderdeel B). The limit stays € 68.843: art.
10.1 does not apply to art. 2.12 «bij het begin van de kalenderjaren 2027 tot en met 2031» (Stb.
2026, 484, art. XLVIIIB). Art. 4.14a lid 2: «wordt «€ 500.000» vervangen door «€ 420.000»» (Stb.
2026, 489, art. II onderdeel B), and € 80.000 less each year until it is € 100.000 in 2031 (art. III
tot en met VI). On 1 January 2031 the rates go back to 24,5% and 31% (art. VI onderdeel A). -/
@[artikel "Wet IB 2001" "2.12, 4.14a lid 2 (tekst per 2027-01-01)"]
def p2027 : Parameters where
  grensEersteSchijf := 68843
  bedragTweedeSchijf := 16178
  percentageEersteSchijf := pct 23.5
  percentageTweedeSchijf := pct 29
  maximumbedragSchulden := 420000

/-- The box 2 tax on a belastbaar inkomen of `x`: 24,5% (2027: 23,5%) up to the bracket limit; above
it the fixed amount of kolom III plus 31% (2027: 29%) of the rest.

Art. 2.12: «De belasting op het belastbare inkomen uit aanmerkelijk belang (afdeling 4.1
respectievelijk afdeling 7.3) wordt bepaald aan de hand van de volgende tabel.» «Bij een belastbaar
inkomen uit aanmerkelijk belang van meer dan | maar niet meer dan | bedraagt de belasting het in
kolom III vermelde bedrag, vermeerderd met het bedrag dat wordt berekend door het in kolom IV
vermelde percentage te nemen van het gedeelte van het belastbare inkomen uit aanmerkelijk belang dat
het in kolom I vermelde bedrag te boven gaat»

The limit itself belongs to the first row («niet meer dan»). Kolom III is the printed € 16.866, not
24,5% of € 68.843 (€ 16.866,535), so just above the limit the tax drops by € 0,535. In 2027 it drops
by € 0,105: 23,5% of € 68.843 is € 16.178,105, and kolom III says € 16.178. Model choice: for `x ≤
0` the tax is nil. The table is silent, and a negative amount is a loss (art. 4.47), not a negative
tax. -/
@[artikel "Wet IB 2001" "2.12",
  modelkeuze "belastbaar inkomen van nihil of minder geeft nihil belasting; de tabel zwijgt"]
def belastingAanmerkelijkBelang (p : Parameters) (x : Euro) : Euro :=
  if x ≤ 0 then 0
  else if x ≤ p.grensEersteSchijf then p.percentageEersteSchijf * x
  else p.bedragTweedeSchijf + p.percentageTweedeSchijf * (x - p.grensEersteSchijf)

/-! ## The partner split (art. 2.17) -/

/-- The joint box 2 income of two people who are partners the whole year, before the
persoonsgebonden aftrek.

Art. 2.17 lid 5: «Indien de belastingplichtige gedurende het gehele kalenderjaar dezelfde partner
heeft, zijn gemeenschappelijke inkomensbestanddelen: [...] b. het inkomen uit aanmerkelijk belang
vóór vermindering met de persoonsgebonden aftrek;»
`eigen` and `partner` are each person's `inkomenVoorPersoonsgebondenAftrek`.
Model choice: the partners split one joint sum, as the return form does («Bereken dan het voordeel
uit aanmerkelijk belang en de aftrekbare kosten van u samen», toelichting C-biljet 2025). The law
does not say whether a gain of one and a loss of the other are added up first. -/
@[artikel "Wet IB 2001" "2.17 lid 5 b",
  modelkeuze "partners verdelen één gezamenlijk bedrag, zoals het aangiftebiljet; de wet zwijgt"]
def gezamenlijkInkomen (eigen partner : Euro) : Euro := eigen + partner

/-- The part of the joint income that one partner declares: the share `aandeel` they chose for him.

Art. 2.17 lid 2: «Gemeenschappelijke inkomensbestanddelen [...] worden geacht bij hen op te komen,
[...] in de onderlinge verhouding die zij daarvoor ieder jaar bij het doen van aangifte kiezen.»
`aandeel` is between 0 and 1; the other partner gets `1 - aandeel`. Each partner then uses his own
aftrek, losses and tax table. -/
@[artikel "Wet IB 2001" "2.17 lid 2"]
def toegerekendInkomen (aandeel : ℚ) (gezamenlijk : Euro) : Euro := aandeel * gezamenlijk

/-- Partners who choose no split each declare half.

Art. 2.17 lid 3: «Een gemeenschappelijk inkomensbestanddeel wordt geacht bij de belastingplichtige
en zijn partner voor de helft op te komen, [...] voorzover zij daarvoor geen onderlinge verhouding
hebben gekozen.» -/
@[artikel "Wet IB 2001" "2.17 lid 3"]
def aandeelZonderKeuze : ℚ := 1 / 2

/-! ## Who has an aanmerkelijk belang (afdeling 4.3) -/

/-- The threshold of art. 4.6 and 4.7: «ten minste 5%». -/
@[artikel "Wet IB 2001" "4.6, 4.7 lid 1"]
def drempel : ℚ := pct 5

/-- One class of shares of one company, as the taxpayer and the partner hold it together.

Art. 4.6: «De belastingplichtige heeft een aanmerkelijk belang indien hij, al dan niet tezamen met
zijn partner, direct of indirect: a. voor ten minste 5% van het geplaatste kapitaal aandeelhouder
is [...]; b. rechten heeft om direct of indirect aandelen te verwerven tot ten minste 5% van het
geplaatste kapitaal;». Amounts are nominal values. A company with one class has a one-element list.
Model choice: an indirect holding counts proportionally through each company (the law does not say
how); the caller adds it in. -/
@[artikel "Wet IB 2001" "4.6 a en b, 4.7 lid 1, 4.8"]
structure Soort where
  /-- Shares of this class held by the taxpayer and the partner together, direct and indirect. -/
  aandelen : ℚ
  /-- Shares of this class that they together have rights to acquire (art. 4.6 b, 4.7 lid 1 b). -/
  rechten : ℚ := 0
  /-- The issued capital of the class. -/
  geplaatst : ℚ
  /-- Repurchased capital of the class still to be cancelled (art. 4.8). -/
  ingekocht : ℚ := 0

attribute [artikel "Wet IB 2001" "4.6 a, 4.7 lid 1 a"] Soort.aandelen
attribute [artikel "Wet IB 2001" "4.6 b, 4.7 lid 1 b"] Soort.rechten
attribute [artikel "Wet IB 2001" "4.6, 4.7 lid 1"] Soort.geplaatst
attribute [artikel "Wet IB 2001" "4.8"] Soort.ingekocht

/-- The capital that counts for the test.

Art. 4.8: «Voor de vaststelling of een belastingplichtige een aanmerkelijk belang heeft, wordt
ingekocht nog in te trekken kapitaal niet in aanmerking genomen.» -/
@[artikel "Wet IB 2001" "4.8"]
def Soort.kapitaal (s : Soort) : ℚ := s.geplaatst - s.ingekocht

/-- A positive holding of at least 5% of the capital: «ten minste 5%», so exactly 5% counts. -/
@[artikel "Wet IB 2001" "4.6 a en b, 4.7 lid 1"]
abbrev tenMinsteVijfProcent (gehouden kapitaal : ℚ) : Prop :=
  0 < gehouden ∧ drempel * kapitaal ≤ gehouden

/-- The taxpayer and the partner together hold at least 5% of the shares of a company, or rights to
acquire at least 5%: of all capital, or of one class of shares.

Art. 4.6 a and b (see `Soort`). Art. 4.7 lid 1: «Indien een vennootschap verschillende soorten
aandelen heeft, heeft de belastingplichtige ook een aanmerkelijk belang indien hij, al dan niet
tezamen met zijn partner, direct of indirect: a. voor ten minste 5% van het geplaatste kapitaal van
een soort aandelen aandeelhouder is of b. rechten heeft om direct of indirect aandelen van een soort
te verwerven tot ten minste 5% van het van die soort geplaatste kapitaal.»
Model choice: 3% in shares plus rights to 3% is no aanmerkelijk belang; the law does not say that
they add up. Which shares form one class (art. 4.7 lid 2) is a fact. -/
@[artikel "Wet IB 2001" "4.6 a en b, 4.7 lid 1, 4.8",
  modelkeuze "aandelen en verwervingsrechten worden niet opgeteld; elk onderdeel apart"]
abbrev heeftAanmerkelijkBelang (soorten : List Soort) : Prop :=
  tenMinsteVijfProcent (soorten.map Soort.aandelen).sum (soorten.map Soort.kapitaal).sum
    ∨ tenMinsteVijfProcent (soorten.map Soort.rechten).sum (soorten.map Soort.kapitaal).sum
    ∨ ∃ s ∈ soorten,
        tenMinsteVijfProcent s.aandelen s.kapitaal ∨ tenMinsteVijfProcent s.rechten s.kapitaal

/-- The taxpayer's own shares in a company are taxed in box 2. Otherwise they are box 3, or box 1
when they belong to his business (art. 2.14 lid 1, a fact).

They are box 2 when he has an aanmerkelijk belang in the company himself. All his shares in it then
count, whatever the class (art. 4.9: «behoren daartoe ook zijn overige aandelen»). `meetrek` and
`fictief` are the two other ways in:
* `meetrek`, art. 4.10: he has no aanmerkelijk belang, «maar zijn partner of een van de bloed- of
  aanverwanten in de rechte lijn van de belastingplichtige of zijn partner wel».
* `fictief`, art. 4.11: a roll-over was applied to the shares: «indien artikel 3.65, 4.17,
  4.17a, 4.17b, 4.17c, 4.40 of 4.41 is toegepast.»

Model choice: the relative of art. 4.10 must pass the 5% test himself, so the rule does not chain
from relative to relative. The law and the memorie van toelichting are silent. -/
@[artikel "Wet IB 2001" "4.9, 4.10, 4.11, 2.14 lid 2",
  modelkeuze "meetrekregeling zonder keten: de verwant heeft zelf een belang van 5%"]
abbrev behoortTotAanmerkelijkBelang (soorten : List Soort) (meetrek fictief : Bool) : Prop :=
  heeftAanmerkelijkBelang soorten ∨ meetrek = true ∨ fictief = true

/-! ## Reguliere voordelen (afdeling 4.5) -/

/-- What one person (or the couple, for the joint sum) has in one year, before the aftrek.

Art. 4.12: «Inkomen uit aanmerkelijk belang is het gezamenlijke bedrag van: a. de voordelen die
worden getrokken uit tot een aanmerkelijk belang behorende aandelen of winstbewijzen (reguliere
voordelen), verminderd met de aftrekbare kosten en b. de voordelen die worden behaald bij de
vervreemding van tot een aanmerkelijk belang behorende aandelen of winstbewijzen, [...]
(vervreemdingsvoordelen);» -/
@[artikel "Wet IB 2001" "4.12 a en b"]
structure Voordelen where
  /-- Reguliere voordelen (art. 4.12 a, 4.13), gross of dividend tax, including the fictief
  regulier voordeel (`fictiefRegulierVoordeel`), which can be negative. -/
  reguliereVoordelen : Euro
  /-- Aftrekbare kosten (art. 4.15). -/
  aftrekbareKosten : Euro := 0
  /-- The sum of the vervreemdingsvoordelen of the year, gains and losses on all companies. -/
  vervreemdingsvoordelen : Euro := 0

attribute [artikel "Wet IB 2001" "4.12 a, 4.13"] Voordelen.reguliereVoordelen
attribute [artikel "Wet IB 2001" "4.12 a, 4.15"] Voordelen.aftrekbareKosten
attribute [artikel "Wet IB 2001" "4.12 b, 4.19"] Voordelen.vervreemdingsvoordelen

/-- Dividends and the other reguliere voordelen, minus the costs (art. 4.12 a).

Art. 4.15 lid 1: «Kosten van reguliere voordelen zijn de daarop drukkende kosten voorzover zij zijn
gemaakt tot verwerving, inning en behoud van die voordelen en in hun totale omvang niet overtreffen
wat gebruikelijk is.» Lid 4: «Tot de kosten behoren niet: a. geheven dividendbelasting [...]».
There is no floor: costs above the benefits make it negative. -/
@[artikel "Wet IB 2001" "4.12 a, 4.15"]
def Voordelen.regulierInkomen (v : Voordelen) : Euro := v.reguliereVoordelen - v.aftrekbareKosten

/-- A person's box 2 income before the persoonsgebonden aftrek: dividends minus costs (art. 4.12 a)
plus the gains and losses on sales (art. 4.12 b). It can be negative. Partners split the sum of
their two amounts (art. 2.17 lid 5 b). -/
@[artikel "Wet IB 2001" "4.12 a en b"]
def Voordelen.inkomenVoorPersoonsgebondenAftrek (v : Voordelen) : Euro :=
  v.regulierInkomen + v.vervreemdingsvoordelen

/-- The untaxed part of a repayment of paid-in capital.

Art. 4.13 lid 1 b: «de teruggaaf van wat op aandelen is gestort, waarbij een teruggaaf geen regulier
voordeel vormt voorzover de teruggaaf niet meer bedraagt dan de verkrijgingsprijs van de
desbetreffende aandelen en tevoren de algemene vergadering van aandeelhouders tot deze teruggaaf
heeft besloten en de nominale waarde van de desbetreffende aandelen bij statutenwijziging met een
gelijk bedrag is verminderd;»
`voorwaarden` says whether the decision and the change of the statuten were made. For funds and
winstbewijzen (lid 1 c and d) those two are not needed: pass true. -/
@[artikel "Wet IB 2001" "4.13 lid 1 b, c en d"]
def teruggaafBuitenReguliereVoordelen (teruggaaf verkrijgingsprijs : Euro) (voorwaarden : Bool) :
    Euro :=
  if voorwaarden then min teruggaaf (max 0 verkrijgingsprijs) else 0

/-- The taxed part of a repayment of paid-in capital: what goes beyond the verkrijgingsprijs, or all
of it when the conditions are not met. -/
@[artikel "Wet IB 2001" "4.13 lid 1 b, c en d"]
def teruggaafRegulierVoordeel (teruggaaf verkrijgingsprijs : Euro) (voorwaarden : Bool) : Euro :=
  teruggaaf - teruggaafBuitenReguliereVoordelen teruggaaf verkrijgingsprijs voorwaarden

/-- The verkrijgingsprijs after a repayment of paid-in capital.

Art. 4.33: «Ingeval van teruggaaf van hetgeen op aandelen is gestort, wordt de verkrijgingsprijs
verminderd met de teruggaaf voorzover deze niet als regulier voordeel in aanmerking is genomen.» -/
@[artikel "Wet IB 2001" "4.33"]
def verkrijgingsprijsNaTeruggaaf (verkrijgingsprijs teruggaaf : Euro) (voorwaarden : Bool) : Euro :=
  verkrijgingsprijs - teruggaafBuitenReguliereVoordelen teruggaaf verkrijgingsprijs voorwaarden

/-! ## Excessive borrowing from the own company (art. 4.13 lid 1 f, 4.14a, 4.14b) -/

/-- What someone can owe his own company before borrowing is taxed: € 500.000 in 2026 and € 420.000
in 2027, plus what was already taxed as fictief regulier voordeel in earlier years.

Art. 4.14a lid 2: «Het maximumbedrag, bedoeld in het eerste lid, bedraagt € 500.000, vermeerderd met
de bedragen die eerder op grond van artikel 4.13, eerste lid, onderdeel f, [...] in de heffing zijn
betrokken.»
`basis` is the printed amount of the year (`p.maximumbedragSchulden`; € 700.000 in 2023). `saldo` is
the sum of the earlier amounts of the taxpayer and the partner together (lid 3), the negative ones
subtracted. So a negative amount lowers the maximum again, as the memorie van toelichting says: «bij
een negatief fictief regulier voordeel leidt dit tot een lager maximumbedrag, doch ten minste
€ 500.000» (Kamerstuk 35 496, nr. 3).

The printed amount falls by € 80.000 a year from 2027 to 2031 (Stb. 2026, 489), without a rule for
existing loans. So a loan that stays at € 500.000 gives € 80.000 of income in each of those years.
-/
@[artikel "Wet IB 2001" "4.14a lid 2 en 3"]
def maximumbedrag (basis saldo : Euro) : Euro := basis + saldo

/-- The income someone is deemed to have from borrowing too much from his own company: the debt,
counted as at least `basis`, minus this year's maximum (`fictiefRegulierVoordeel_eq`). It is
negative after a repayment, but never by more than was taxed before.

Art. 4.14a lid 1: «Als het bovenmatige deel van schulden, bedoeld in artikel 4.13, eerste lid,
onderdeel f, wordt in aanmerking genomen: a. als positief bedrag: de totale som van die schulden
voor zover deze het maximumbedrag, bedoeld in het tweede lid, overschrijdt; b. als negatief bedrag:
de totale som van die schulden voor zover deze lager is dan het maximumbedrag, bedoeld in het
tweede lid, doch ten hoogste het bedrag dat eerder ingevolge onderdeel a [...] in de heffing is
betrokken, voor zover ter zake van dat bedrag nog niet eerder een negatief bedrag als het
bovenmatige deel van schulden in aanmerking is genomen.»
`basis` and `saldo` are those of `maximumbedrag`. `schulden` is the total at the end of the year
(lid 4) of the taxpayer and the partner, counted once (lid 3): without the debts the law excludes,
with those of relatives (`toegerekendeSchuldVerbondenPersoon`), and with nil for someone who has no
aanmerkelijk belang any more (`schuldenEindeJaar`). Amounts taxed abroad and the start of residence
(art. 4.14c) are left out. -/
@[artikel "Wet IB 2001" "4.13 lid 1 f, 4.14a lid 1, 3 en 4"]
def fictiefRegulierVoordeel (basis saldo schulden : Euro) : Euro :=
  if maximumbedrag basis saldo < schulden then schulden - maximumbedrag basis saldo
  else -min (maximumbedrag basis saldo - schulden) saldo

/-- What has been taxed as fictief regulier voordeel up to and including this year: the `saldo` of
next year's `maximumbedrag`. -/
@[artikel "Wet IB 2001" "4.14a lid 1 b en lid 2"]
def saldoFictiefRegulierVoordeel (basis saldo schulden : Euro) : Euro :=
  saldo + fictiefRegulierVoordeel basis saldo schulden

/-- The debt that counts at the end of the year: nil once the aanmerkelijk belang has ended.

Art. 4.14a lid 5: «Indien de belastingplichtige aan het einde van het jaar, anders dan door een
vervreemding als bedoeld in artikel 4.16, eerste lid, aanhef en onderdeel h, niet langer een
aanmerkelijk belang heeft, wordt het eerste lid toegepast alsof de belastingplichtige op dat moment
een aanmerkelijk belang heeft en het bedrag van de schulden nihil is.» Onderdeel h is emigration,
which is left out. -/
@[artikel "Wet IB 2001" "4.14a lid 5"]
def schuldenEindeJaar (schulden : Euro) (aanmerkelijkBelangAanEinde : Bool) : Euro :=
  if aanmerkelijkBelangAanEinde then schulden else 0

/-- The debt of a child, parent or other lineal relative that counts as the taxpayer's own: what the
relative, who has no aanmerkelijk belang himself, owes above € 500.000 (2027: € 420.000).

Art. 4.14b lid 1: «Schulden die een met de belastingplichtige verbonden persoon [...] heeft bij
vennootschappen waarin de belastingplichtige een aanmerkelijk belang [...] heeft, maar waarin de
verbonden persoon geen aanmerkelijk belang [...] heeft, worden als schulden als bedoeld in artikel
4.14a, eerste lid, in aanmerking genomen bij de belastingplichtige voor zover de schulden van de
verbonden persoon meer bedragen dan € 500.000 en voor die verbonden persoon geen schulden zijn als
bedoeld in artikel 4.14a, zesde lid.» Lid 2: «Het bedrag van € 500.000, bedoeld in het eerste lid,
geldt voor de verbonden persoon en zijn partner gezamenlijk.» Lid 4: «[...] wordt het ingevolge het
eerste lid als schulden in aanmerking te nemen bedrag in gelijke delen bij ieder van hen in
aanmerking genomen.»
`basis` is that amount, `schulden` the debt of the relative and his partner together,
`uitgezonderd` their own-home debts under art. 4.14a lid 6, and `aantal` the number of taxpayers it
is split over, 1 or more. Lid 3 and 5 are for the caller. -/
@[artikel "Wet IB 2001" "4.14b lid 1, 2 en 4"]
def toegerekendeSchuldVerbondenPersoon (basis schulden uitgezonderd : Euro) (aantal : ℕ) : Euro :=
  voorZoverMeerDan (schulden - uitgezonderd) basis / aantal

/-! ## Vervreemdingsvoordelen (afdeling 4.6) -/

/-- One side of a disposal: what was agreed, the costs borne by that side, and the market value.

Art. 4.22 lid 1: «Indien bij een vervreemding of verkrijging een tegenprestatie ontbreekt of is
bedongen bij een niet onder normale omstandigheden gesloten overeenkomst, wordt als tegenprestatie
aangemerkt de waarde die ten tijde van de vervreemding, respectievelijk de verkrijging, in het
economische verkeer aan de aandelen of winstbewijzen kan worden toegekend.»
`zakelijk` is false when the consideration is missing (death, gift, emigration, the deemed disposals
of art. 4.16) or not at arm's length (a fact). -/
@[artikel "Wet IB 2001" "4.20, 4.21 lid 1, 4.22 lid 1"]
structure Transactie where
  /-- The agreed consideration (nil when there is none). -/
  tegenprestatie : Euro
  /-- Costs borne by the seller (for the overdrachtsprijs) or the acquirer (verkrijgingsprijs). -/
  kosten : Euro := 0
  /-- The value in the economic market at that time. -/
  waarde : Euro
  /-- The consideration exists and was agreed under normal circumstances. -/
  zakelijk : Bool := true

attribute [artikel "Wet IB 2001" "4.20, 4.21 lid 1"] Transactie.tegenprestatie Transactie.kosten
attribute [artikel "Wet IB 2001" "4.22 lid 1"] Transactie.waarde Transactie.zakelijk

/-- The price that counts: the agreed one, or the market value when there is no businesslike price
(art. 4.22 lid 1). -/
@[artikel "Wet IB 2001" "4.22 lid 1"]
def Transactie.tegenprestatieInAanmerking (t : Transactie) : Euro :=
  if t.zakelijk then t.tegenprestatie else t.waarde

/-- What the seller gets for the shares, minus the costs he pays.

Art. 4.20: «Onder overdrachtsprijs wordt verstaan de tegenprestatie bij de vervreemding, verminderd
met de ten laste van de vervreemder komende kosten.» The costs also count when art. 4.22 lid 1 puts
the market value in place of the price. -/
@[artikel "Wet IB 2001" "4.20, 4.22 lid 1"]
def Transactie.overdrachtsprijs (t : Transactie) : Euro := t.tegenprestatieInAanmerking - t.kosten

/-- What the buyer paid for the shares, plus the costs he paid.

Art. 4.21 lid 1: «Onder verkrijgingsprijs wordt verstaan de tegenprestatie bij de verkrijging
vermeerderd met de ten laste van de verkrijger gekomen kosten.» -/
@[artikel "Wet IB 2001" "4.21 lid 1, 4.22 lid 1"]
def Transactie.verkrijgingsprijs (t : Transactie) : Euro := t.tegenprestatieInAanmerking + t.kosten

/-- The gain on a sale: the price now minus the price paid then. A loss is negative.

Art. 4.19 lid 1: «De vervreemdingsvoordelen worden gesteld op de overdrachtsprijs verminderd met de
verkrijgingsprijs.» -/
@[artikel "Wet IB 2001" "4.19 lid 1"]
def vervreemdingsvoordeel (overdrachtsprijs verkrijgingsprijs : Euro) : Euro :=
  overdrachtsprijs - verkrijgingsprijs

/-- The shares of one class that one person holds, with what they cost together.

Art. 4.21 lid 2: «Indien een belastingplichtige aandelen of winstbewijzen van eenzelfde soort heeft
met een verschillende verkrijgingsprijs, wordt de verkrijgingsprijs van die aandelen of
winstbewijzen gesteld op de gemiddelde verkrijgingsprijs.» Keeping the total and the number gives
that average. -/
@[artikel "Wet IB 2001" "4.21 lid 2 en 3"]
structure Pakket where
  /-- The number of shares. -/
  aantal : ℚ
  /-- The verkrijgingsprijs of all of them together. -/
  totaleVerkrijgingsprijs : Euro

attribute [artikel "Wet IB 2001" "4.21 lid 2"] Pakket.aantal Pakket.totaleVerkrijgingsprijs

/-- Buying `aantal` more shares of the class, with a verkrijgingsprijs of `prijs` together
(art. 4.21 lid 1 and 2). -/
@[artikel "Wet IB 2001" "4.21 lid 1 en 2"]
def Pakket.koop (k : Pakket) (aantal : ℚ) (prijs : Euro) : Pakket :=
  ⟨k.aantal + aantal, k.totaleVerkrijgingsprijs + prijs⟩

/-- What `n` shares of the class cost: `n` times the average price (art. 4.21 lid 2). -/
@[artikel "Wet IB 2001" "4.21 lid 2"]
def Pakket.verkrijgingsprijsVan (k : Pakket) (n : ℚ) : Euro :=
  k.totaleVerkrijgingsprijs * n / k.aantal

/-- What is left after selling `n` shares.

Art. 4.21 lid 3: «Indien bij een vervreemding een verkrijgingsprijs in aanmerking is genomen met
toepassing van het tweede lid, wordt bij de berekening van de verkrijgingsprijs van de
niet-vervreemde aandelen of winstbewijzen uitgegaan van de bij de vervreemding in aanmerking
genomen verkrijgingsprijs.» So the shares kept have the same average price as before. -/
@[artikel "Wet IB 2001" "4.21 lid 3"]
def Pakket.verkoop (k : Pakket) (n : ℚ) : Pakket :=
  ⟨k.aantal - n, k.totaleVerkrijgingsprijs - k.verkrijgingsprijsVan n⟩

/-- Shares that enter box 2 after they were bought, for example because the holding grows to 5%,
enter at their market value. Growth from before that day is not taxed in box 2.

Art. 4.23: «Indien een aandeel of winstbewijs op een tijdstip na de verkrijging daarvan tot een
aanmerkelijk belang gaat behoren, wordt de verkrijgingsprijs van dat aandeel of winstbewijs gesteld
op de waarde in het economische verkeer die op dat tijdstip daaraan kan worden toegekend.»
`waarde` is the value of all the shares of `k` at that moment. -/
@[artikel "Wet IB 2001" "4.23"]
def Pakket.naarAanmerkelijkBelang (k : Pakket) (waarde : Euro) : Pakket :=
  { k with totaleVerkrijgingsprijs := waarde }

/-- The gain or loss that counts now. A loss does not count when the seller (almost) keeps his
interest in the company.

Art. 4.24 lid 1: «Indien de belastingplichtige aandelen of winstbewijzen vervreemdt maar zijn
belang bij de activiteiten van de vennootschap direct of indirect geheel of nagenoeg geheel
behoudt, wordt een negatief vervreemdingsvoordeel niet in aanmerking genomen.»
`belangBehouden` says that lid 1 (or lid 4) applies and lid 3 and 5 do not (facts). -/
@[artikel "Wet IB 2001" "4.24 lid 1"]
def vervreemdingsvoordeelInAanmerking (voordeel : Euro) (belangBehouden : Bool) : Euro :=
  if belangBehouden then max 0 voordeel else voordeel

/-- The loss that did not count because the seller kept his interest. It is not gone: it is added to
the verkrijgingsprijs of the shares he kept, or of the shares through which he kept the interest.

Art. 4.24 lid 2: «Het negatieve vervreemdingsvoordeel dat op grond van het eerste lid niet in
aanmerking wordt genomen, wordt: a. indien de belastingplichtige aandelen in de vennootschap
behoudt, gevoegd bij de verkrijgingsprijs van de overige aandelen in de vennootschap; b. [...]
gevoegd bij de verkrijgingsprijs van de aandelen in de vennootschap door middel waarvan hij het
belang direct of indirect heeft behouden;» -/
@[artikel "Wet IB 2001" "4.24 lid 2"]
def nietGenomenVerlies (voordeel : Euro) (belangBehouden : Bool) : Euro :=
  vervreemdingsvoordeelInAanmerking voordeel belangBehouden - voordeel

/-- The gain when a company that is wound up pays out: what is paid above the verkrijgingsprijs.

Art. 4.34 lid 1: «In geval van een liquidatie-uitkering wordt als vervreemdingsvoordeel in
aanmerking genomen hetgeen wordt uitgekeerd boven de verkrijgingsprijs van de desbetreffende
aandelen of winstbewijzen.» -/
@[artikel "Wet IB 2001" "4.34 lid 1"]
def liquidatievoordeel (uitkering verkrijgingsprijs : Euro) : Euro :=
  voorZoverMeerDan uitkering verkrijgingsprijs

/-- The verkrijgingsprijs after a liquidation payment.

Art. 4.34 lid 2: «Voorzover de liquidatie-uitkering niet als vervreemdingsvoordeel in aanmerking
is genomen, wordt de verkrijgingsprijs verminderd.» -/
@[artikel "Wet IB 2001" "4.34 lid 2"]
def verkrijgingsprijsNaLiquidatieuitkering (uitkering verkrijgingsprijs : Euro) : Euro :=
  verkrijgingsprijs - (uitkering - liquidatievoordeel uitkering verkrijgingsprijs)

/-- The loss when the winding up is complete: the verkrijgingsprijs that was never paid back.

Art. 4.34 lid 3: «Indien bij ontbinding van de vennootschap nadat de vereffening van het vermogen is
voltooid, na toepassing van het tweede lid een bedrag aan verkrijgingsprijs resteert, wordt het
restant aan verkrijgingsprijs aangemerkt als negatief vervreemdingsvoordeel.» -/
@[artikel "Wet IB 2001" "4.34 lid 3"]
def vervreemdingsvoordeelBijOntbinding (resterendeVerkrijgingsprijs : Euro) : Euro :=
  -max 0 resterendeVerkrijgingsprijs

/-! ## Passing a business on at death or by gift

On request, the part of the shares that stands for business assets is then not taxed, and the heirs
or the donee take over the old verkrijgingsprijs. Whether the conditions of art. 4.17a or 4.17c are
met, and which assets are business assets, are facts. -/

/-- The part of the company that counts as a business: the business assets, plus investments up to
5% of them.

Art. 4.17a lid 6: «Voor de toepassing van dit artikel worden als ondernemingsvermogen aangemerkt:
a. de bezittingen en schulden voor zover toerekenbaar aan de onderneming of medegerechtigdheid,
bedoeld in het eerste lid, onderdeel a, vermeerderd met: b. het beleggingsvermogen tot ten hoogste
vijf percent van de waarde in het economische verkeer van de bezittingen en schulden, bedoeld in
onderdeel a.» Art. 4.17c lid 3 applies it to gifts. Both amounts are for the shares transferred.
A negative business value leaves no room for investments. -/
@[artikel "Wet IB 2001" "4.17a lid 6, 4.17c lid 3"]
def ondernemingsvermogen (bedrijfsvermogen beleggingsvermogen : Euro) : Euro :=
  bedrijfsvermogen + min beleggingsvermogen (pct 5 * max 0 bedrijfsvermogen)

/-- The part of a gift of shares that is not taxed now, because it stands for business assets.

Art. 4.17c lid 2: «Indien het eerste lid toepassing vindt, wordt niet als vervreemding aangemerkt
het deel van de overdrachtsprijs dat toerekenbaar is aan het ondernemingsvermogen van de
vennootschap waarop de aandelen of winstbewijzen betrekking hebben, doch nooit meer dan de
overdrachtsprijs verminderd met de tegenprestatie.»
`toerekenbaar` is the `ondernemingsvermogen`. The part is nil, not negative, when the donee pays
more than the overdrachtsprijs (which is after the donor's costs). For an inheritance (art. 4.17a
lid 2) there is no such maximum: the part is the ondernemingsvermogen itself. -/
@[artikel "Wet IB 2001" "4.17c lid 2"]
def nietVervreemdBijSchenking (overdrachtsprijs toerekenbaar tegenprestatie : Euro) : Euro :=
  max 0 (min toerekenbaar (overdrachtsprijs - tegenprestatie))

/-- The verkrijgingsprijs that may be used against the taxed part of the gift or inheritance: all of
it, but not more than that part. So the taxed part never gives a loss.

Art. 4.19 lid 2: «Ingeval artikel 4.17a of artikel 4.17c toepassing vindt, wordt in afwijking van
het eerste lid, tweede volzin, als verkrijgingsprijs in aanmerking genomen de verkrijgingsprijs die
in aanmerking zou zijn genomen ingeval niet was verzocht om toepassing van artikel 4.17a,
onderscheidenlijk artikel 4.17c, met dien verstande dat ingeval alsdan de verkrijgingsprijs meer
zou bedragen dan de overdrachtsprijs, als verkrijgingsprijs wordt genomen een bedrag gelijk aan de
overdrachtsprijs.»
`belasteOverdrachtsprijs` is the overdrachtsprijs minus the part that is not taxed now. -/
@[artikel "Wet IB 2001" "4.19 lid 2"]
def verkrijgingsprijsBijDoorschuiving (verkrijgingsprijs belasteOverdrachtsprijs : Euro) : Euro :=
  min verkrijgingsprijs belasteOverdrachtsprijs

/-- The verkrijgingsprijs that the heirs or the donee take over for the untaxed part: what is left
of the old one.

Art. 4.39a lid 1: «[...] geldt bij de erfgenamen als verkrijgingsprijs voor het deel van de
overgang dat ingevolge artikel 4.17a niet als vervreemding wordt aangemerkt, de verkrijgingsprijs
die gold voor de erflater, verminderd met het deel daarvan dat ingevolge artikel 4.19, tweede lid,
bij hem in aanmerking is genomen voor de bepaling van het vervreemdingsvoordeel.» Art. 4.39c lid 1
says the same for a gift. The taxed part they acquire at market value (art. 4.21, 4.22). -/
@[artikel "Wet IB 2001" "4.39a lid 1, 4.39c lid 1"]
def doorgeschovenVerkrijgingsprijs (verkrijgingsprijs gebruikt : Euro) : Euro :=
  verkrijgingsprijs - gebruikt

/-! ## Inkomen and belastbaar inkomen (art. 4.12, 6.2 lid 3, 4.1) -/

/-- The part of the persoonsgebonden aftrek that comes off the box 2 income: what box 1 and box 3
could not use, down to a box 2 income of nil.

Art. 6.2 lid 3: «Voorzover de persoonsgebonden aftrek het inkomen uit werk en woning en het
belastbaar inkomen uit sparen en beleggen van het kalenderjaar niet vermindert, vermindert de
aftrek het inkomen uit aanmerkelijk belang van het jaar, maar niet verder dan tot nihil.»
`restant` is what box 1 and box 3 left, nil or more; `inkomenVoorAftrek` is the person's own box 2
income, after the split with a partner. Te conserveren inkomen (lid 4) is left out. -/
@[artikel "Wet IB 2001" "6.2 lid 3"]
def persoonsgebondenAftrekBox2 (restant inkomenVoorAftrek : Euro) : Euro :=
  min restant (max 0 inkomenVoorAftrek)

/-- A person's inkomen uit aanmerkelijk belang, after the persoonsgebonden aftrek.

Art. 4.12, last words: «verminderd met de persoonsgebonden aftrek (hoofdstuk 6).» A negative result
is a loss (art. 4.47); the aftrek never makes or enlarges one
(`persoonsgebondenAftrek_maakt_geen_verlies`). -/
@[artikel "Wet IB 2001" "4.12, 6.2 lid 3"]
def inkomenUitAanmerkelijkBelang (inkomenVoorAftrek restant : Euro) : Euro :=
  inkomenVoorAftrek - persoonsgebondenAftrekBox2 restant inkomenVoorAftrek

/-- The amount that the box 2 table is applied to: the income minus the losses of other years.

Art. 4.1: «Belastbaar inkomen uit aanmerkelijk belang is het inkomen uit aanmerkelijk belang
verminderd met de te verrekenen verliezen uit aanmerkelijk belang (afdeling 4.10).»
`teVerrekenenVerliezen` is `Jaarverrekening.verrekend` of the year. -/
@[artikel "Wet IB 2001" "4.1"]
def belastbaarInkomen (inkomen teVerrekenenVerliezen : Euro) : Euro :=
  inkomen - teVerrekenenVerliezen

/-! ## Losses (afdeling 4.10) -/

/-- An unused loss: the year it arose and what is left of it.

Art. 4.47: «Indien de berekening van het inkomen uit aanmerkelijk belang leidt tot een negatief
bedrag wordt dit aangemerkt als verlies uit aanmerkelijk belang.» -/
@[artikel "Wet IB 2001" "4.47"]
structure Verlies where
  /-- The calendar year in which the loss arose. -/
  jaar : ℕ
  /-- The part not yet set off, positive. -/
  bedrag : Euro
  deriving DecidableEq

attribute [artikel "Wet IB 2001" "4.47, 4.49 lid 3"] Verlies.jaar
attribute [artikel "Wet IB 2001" "4.47"] Verlies.bedrag
attribute [modelkeuze "afgeleide gelijkheidstoets, nodig voor de rekentests"]
  instDecidableEqVerlies instDecidableEqVerlies.decEq

/-- The sum of a list of losses. -/
@[modelkeuze "hulpfunctie: som van verliesbedragen"]
def som (l : List Verlies) : Euro := (l.map Verlies.bedrag).sum

/-- How many years after the loss year a loss can still be set off: six, but nine for a loss of 2018
or earlier.

Art. 4.49 lid 1: «Het verlies uit aanmerkelijk belang wordt verrekend met de inkomens uit
aanmerkelijk belang van het voorafgaande kalenderjaar en de zes volgende kalenderjaren.»
Model choice: the nine years. Belastingplan 2019 (Stb. 2018, 504) only replaced «negen» by «zes»,
and no article was found that keeps nine years for old losses. But its memorie van toelichting says
so: «Voor verliezen uit aanmerkelijk belang die zijn ontstaan in 2018 of eerdere jaren blijft gelden
dat deze verrekenbaar zijn met de inkomens uit aanmerkelijk belang van het voorafgaande jaar en de
negen volgende kalender jaren.» (Kamerstuk 35 026, nr. 3). And the special order of art. XXXVI
(`volgorde`) has no purpose without it. -/
@[artikel "Wet IB 2001" "4.49 lid 1",
  modelkeuze "verliezen van 2018 en eerder: negen jaar, volgens de MvT; geen wetsartikel gevonden"]
def termijnVoorwaarts (verliesjaar : ℕ) : ℕ := if verliesjaar ≤ 2018 then 9 else 6

/-- The place of a loss in the order of set-off, lowest first. The oldest loss goes first, except
that 2019 sits between 2016 and 2017, and 2020 between 2017 and 2018; the halves stand for those
places. So the order is 2016, 2019, 2017, 2020, 2018, 2021, and so on.

Art. 4.49 lid 3: «De verrekening vindt plaats in de volgorde waarin de verliezen zijn ontstaan en de
inkomens zijn genoten.» Belastingplan 2019 art. XXXVI: «In afwijking van artikel 4.49, derde lid,
van de Wet inkomstenbelasting 2001 wordt een verlies uit aanmerkelijk belang: a. dat wordt geleden
in het kalenderjaar 2019 verrekend vóór verliezen uit aanmerkelijk belang die zijn of worden geleden
in de kalenderjaren 2017 en 2018; b. dat wordt geleden in het kalenderjaar 2020 verrekend vóór een
verlies uit aanmerkelijk belang dat is of wordt geleden in het kalenderjaar 2018.» -/
@[artikel "Wet IB 2001" "4.49 lid 3; Belastingplan 2019 (Stb. 2018, 504) art. XXXVI"]
def volgorde (verliesjaar : ℕ) : ℚ :=
  if verliesjaar = 2019 then 2016 + 1 / 2
  else if verliesjaar = 2020 then 2017 + 1 / 2
  else verliesjaar

/-- Put a new loss in its place in a list kept in the order of set-off (`volgorde`). -/
@[artikel "Wet IB 2001" "4.49 lid 3; Belastingplan 2019 (Stb. 2018, 504) art. XXXVI"]
def voegVerliesToe (v : Verlies) : List Verlies → List Verlies
  | [] => [v]
  | w :: rest =>
    if volgorde v.jaar < volgorde w.jaar then v :: w :: rest else w :: voegVerliesToe v rest

/-- Set earlier losses off against the income `ruimte` of the year `jaar`, in the order of the list,
each for as much as still fits. Returns two lists: the parts used, and what is left of the losses.

Art. 4.49 lid 1 and 3. A loss past its last year (`termijnVoorwaarts`) is skipped but stays in the
second list: art. 4.53 can still turn it into a belastingkorting, up to the ninth year after the
loss. The list holds only losses of earlier years (`Verliesstand`). -/
@[artikel "Wet IB 2001" "4.49 lid 1 en 3, 4.53 lid 1"]
def verrekenMetVerliezen (jaar : ℕ) : Euro → List Verlies → List Verlies × List Verlies
  | _, [] => ([], [])
  | ruimte, v :: rest =>
    if jaar ≤ v.jaar + termijnVoorwaarts v.jaar then
      let gebruikt := min ruimte v.bedrag
      let r := verrekenMetVerliezen jaar (ruimte - gebruikt) rest
      -- the part used, if any, and the part left, if any, in front of those of the later losses
      ((if 0 < gebruikt then [⟨v.jaar, gebruikt⟩] else []) ++ r.1,
        (if gebruikt < v.bedrag then [⟨v.jaar, v.bedrag - gebruikt⟩] else []) ++ r.2)
    else
      let r := verrekenMetVerliezen jaar ruimte rest
      (r.1, v :: r.2)

/-- What has to be remembered about losses from one year to the next: the year, how much of its
belastbaar inkomen a loss of the next year can still go back to, and the unused losses.

Art. 4.49 lid 1 and 3. Losses are personal: partners each keep their own. Start a person with the
last year done: `⟨2025, belastbaar inkomen of 2025, losses⟩`. -/
@[artikel "Wet IB 2001" "4.49 lid 1 en 3"]
structure Verliesstand where
  /-- The last year processed. -/
  jaar : ℕ
  /-- The belastbaar inkomen of that year not yet absorbed by a later loss (nil or more). -/
  openInkomen : Euro
  /-- Losses not yet set off, in the order of set-off (`volgorde`). Those past their term stay for
  the belastingkorting of art. 4.53. -/
  verliezen : List Verlies

attribute [artikel "Wet IB 2001" "4.49 lid 1"] Verliesstand.jaar Verliesstand.openInkomen
attribute [artikel "Wet IB 2001" "4.49 lid 1 en 3"] Verliesstand.verliezen

/-- What happens with the losses in one year. -/
@[artikel "Wet IB 2001" "4.1, 4.49"]
structure Jaarverrekening where
  /-- The earlier losses used against this year's income, in order (the parts used). -/
  gebruikt : List Verlies
  /-- This year's loss set off against last year's income (art. 4.49 lid 1, back; the earlier
  assessment is reduced by a separate decision, art. 4.51). -/
  achterwaarts : Euro
  /-- The position after the year. -/
  stand : Verliesstand

attribute [artikel "Wet IB 2001" "4.1, 4.49 lid 1 en 3"] Jaarverrekening.gebruikt
attribute [artikel "Wet IB 2001" "4.49 lid 1, 4.51"] Jaarverrekening.achterwaarts
attribute [artikel "Wet IB 2001" "4.49"] Jaarverrekening.stand

/-- The earlier losses that come off this year's income: the te verrekenen verliezen of art. 4.1. -/
@[artikel "Wet IB 2001" "4.1"]
def Jaarverrekening.verrekend (r : Jaarverrekening) : Euro := som r.gebruikt

/-- The losses in the year after `s.jaar`, when that year's inkomen uit aanmerkelijk belang is
`inkomen`.

A positive income is reduced by the earlier losses, and what is left stays open for a loss of the
next year. A negative income is a new loss (art. 4.47): it first goes back to the income of the year
before, and the rest is kept for later years (art. 4.49 lid 1 and 3).
Model choice: the set-off stops at nil. Art. 4.49 does not say «niet verder dan tot nihil»; it
follows from setting off «met de inkomens» and from art. 4.1. -/
@[artikel "Wet IB 2001" "4.47, 4.49 lid 1 en 3",
  modelkeuze "verliesverrekening niet verder dan tot nihil: volgt uit 4.1 en 4.49, staat er niet"]
def verrekenJaar (s : Verliesstand) (inkomen : Euro) : Jaarverrekening :=
  if 0 ≤ inkomen then
    let r := verrekenMetVerliezen (s.jaar + 1) inkomen s.verliezen
    ⟨r.1, 0, ⟨s.jaar + 1, inkomen - som r.1, r.2⟩⟩
  else
    let terug := min (-inkomen) s.openInkomen
    ⟨[], terug, ⟨s.jaar + 1, 0,
      if terug < -inkomen then voegVerliesToe ⟨s.jaar + 1, -inkomen - terug⟩ s.verliezen
      else s.verliezen⟩⟩

/-- The loss set-off for consecutive years, starting after `s.jaar`. -/
@[modelkeuze "verliesverrekening over opeenvolgende jaren"]
def verrekenJaren : Verliesstand → List Euro → List Jaarverrekening
  | _, [] => []
  | s, x :: xs => verrekenJaar s x :: verrekenJaren (verrekenJaar s x).stand xs

/-- The belastingkorting: someone whose aanmerkelijk belang has ended can have 24,5% (2027: 23,5%)
of an unused loss taken off his box 1 tax.

Art. 4.53 lid 1: «Indien de belastingplichtige en zijn partner in het kalenderjaar en het daaraan
voorafgaande kalenderjaar geen aanmerkelijk belang hebben, wordt een nog niet verrekend verlies uit
aanmerkelijk belang op verzoek van de belastingplichtige omgezet in een belastingkorting voor
verlies uit aanmerkelijk belang.» Lid 2: «De belastingkorting bedraagt het in de eerste regel van
de vierde kolom van de tabel in artikel 2.12 opgenomen percentage van het nog niet verrekende
verlies.» It lowers only the box 1 tax, and the premie volksverzekeringen when both are in one
assessment (art. 2.11a lid 1 and 2).
Model choice: `p` is the table of the year of conversion. Lid 2 names no year; the Belastingdienst
takes the year in which the credit is first set off. -/
@[artikel "Wet IB 2001" "4.53 lid 1 en 2",
  modelkeuze "percentage van het jaar van omzetting (Belastingdienst); lid 2 noemt geen jaar"]
def belastingkortingVerlies (p : Parameters) (nogNietVerrekendVerlies : Euro) : Euro :=
  p.percentageEersteSchijf * nogNietVerrekendVerlies

/-- The last year whose box 1 tax the belastingkorting can reduce.

Art. 4.53 lid 4: «De belastingkorting voor verlies uit aanmerkelijk belang vermindert de belasting
op het belastbare inkomen uit werk en woning van het in het eerste lid, eerste volzin, eerstbedoelde
kalenderjaar en de zeven daarop volgende jaren, maar uiterlijk van het negende jaar volgend op het
jaar waarin het verlies is geleden.» `omzettingsjaar` is the year for which the conversion is asked,
which is also the first year of use. The rule for the year of death (lid 4, second sentence) is left
out. -/
@[artikel "Wet IB 2001" "4.53 lid 4"]
def laatsteJaarBelastingkorting (omzettingsjaar verliesjaar : ℕ) : ℕ :=
  min (omzettingsjaar + 7) (verliesjaar + 9)

/-! ## Helpers -/

/-- Setting off losses uses between nil and the income, if the losses are not negative. -/
lemma verrekenMetVerliezen_som (jaar : ℕ) :
    ∀ (l : List Verlies) (ruimte : Euro), 0 ≤ ruimte → (∀ v ∈ l, 0 ≤ v.bedrag) →
      0 ≤ som (verrekenMetVerliezen jaar ruimte l).1 ∧
        som (verrekenMetVerliezen jaar ruimte l).1 ≤ ruimte
  | [], ruimte, h0, _ => by simp [verrekenMetVerliezen, som, h0]
  | v :: rest, ruimte, h0, hl => by
    have hv : 0 ≤ v.bedrag := hl v (by simp)
    have hr : ∀ w ∈ rest, 0 ≤ w.bedrag := fun w hw => hl w (by simp [hw])
    have hg0 : 0 ≤ min ruimte v.bedrag := le_min h0 hv
    have hg1 : min ruimte v.bedrag ≤ ruimte := min_le_left _ _
    have ih := verrekenMetVerliezen_som jaar rest (ruimte - min ruimte v.bedrag) (by linarith) hr
    have ih' := verrekenMetVerliezen_som jaar rest ruimte h0 hr
    simp only [verrekenMetVerliezen]
    split_ifs <;> simp only [som, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at ih ih' ⊢ <;> constructor <;>
      linarith [ih.1, ih.2, ih'.1, ih'.2]

/-! ## Results -/

/-- One euro more can cost less tax: box 2 income of € 68.844 is taxed € 0,225 less than € 68.843 in
2026, because kolom III (€ 16.866) is below 24,5% of € 68.843 (€ 16.866,535) (art. 2.12). -/
theorem belasting_daalt_boven_grens :
    belastingAanmerkelijkBelang p2026 68844 < belastingAanmerkelijkBelang p2026 68843 := by
  decide +kernel

/-- More box 2 income never lowers the tax by more than € 0,535, the size of the drop just above
the bracket limit (art. 2.12, 2026 table). -/
theorem belasting_bijna_monotoon (x y : Euro) (h : x ≤ y) :
    belastingAanmerkelijkBelang p2026 x ≤ belastingAanmerkelijkBelang p2026 y + 107 / 200 := by
  unfold belastingAanmerkelijkBelang
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- Partners who split their box 2 income equally pay 24,5% on all of it, up to twice the bracket
limit (€ 137.686): each half stays in the first bracket (art. 2.12, 2.17 lid 2 and 5 b). -/
theorem gelijke_verdeling_dubbele_eerste_schijf (j : Euro) (h0 : 0 ≤ j) (h : j ≤ 2 * 68843) :
    belastingAanmerkelijkBelang p2026 (aandeelZonderKeuze * j)
        + belastingAanmerkelijkBelang p2026 ((1 - aandeelZonderKeuze) * j) = pct 24.5 * j := by
  unfold belastingAanmerkelijkBelang aandeelZonderKeuze
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- An equal split of the joint box 2 income is never more than € 0,535 dearer than any other
split of it into two parts of nil or more (art. 2.12, 2.17 lid 2). The € 0,535 is the drop at the
bracket limit. -/
theorem gelijke_verdeling_bijna_optimaal (u v : Euro) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    belastingAanmerkelijkBelang p2026 ((u + v) / 2)
        + belastingAanmerkelijkBelang p2026 ((u + v) / 2)
      ≤ belastingAanmerkelijkBelang p2026 u + belastingAanmerkelijkBelang p2026 v + 107 / 200 := by
  unfold belastingAanmerkelijkBelang
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- Shares are box 2 from exactly 5% on. This is for a company with one class of shares, held by
the taxpayer and the partner together, without rights to more shares and without relatives or a
roll-over that bring the shares into box 2; below 5% the shares are then box 3 (art. 4.6 a, 4.8,
2.14 lid 2). -/
theorem vijf_procent_grens (aandelen geplaatst ingekocht : ℚ) (hk : 0 < geplaatst - ingekocht) :
    behoortTotAanmerkelijkBelang [{ aandelen, geplaatst, ingekocht }] false false ↔
      pct 5 * (geplaatst - ingekocht) ≤ aandelen := by
  have h5 : 0 < pct 5 * (geplaatst - ingekocht) := by unfold pct; positivity
  simp [behoortTotAanmerkelijkBelang, heeftAanmerkelijkBelang, tenMinsteVijfProcent,
    Soort.kapitaal, drempel]
  intro h
  linarith

/-- What has been taxed for borrowing from the own company depends only on the debt at the end of
the last year, whatever happened before: it is the debt above the base (2026: € 500.000), or nil
(art. 4.14a lid 1 and 2, read with the memorie van toelichting; for an earlier total of nil or
more). -/
theorem saldo_na_jaar (basis saldo schulden : Euro) (h : 0 ≤ saldo) :
    saldoFictiefRegulierVoordeel basis saldo schulden = max 0 (schulden - basis) := by
  unfold saldoFictiefRegulierVoordeel fictiefRegulierVoordeel maximumbedrag
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- The fictief regulier voordeel of a year is the debt, counted as at least the base (2026: €
500.000), minus the maximum. So a repayment gives back at most what was taxed before (art. 4.14a lid
1 and 2; for an earlier total of nil or more). -/
theorem fictiefRegulierVoordeel_eq (basis saldo schulden : Euro) (h : 0 ≤ saldo) :
    fictiefRegulierVoordeel basis saldo schulden
      = max schulden basis - maximumbedrag basis saldo := by
  unfold fictiefRegulierVoordeel maximumbedrag
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- Selling part of a class of shares does not change the average verkrijgingsprijs of the shares
kept (art. 4.21 lid 2 and 3). -/
theorem gemiddelde_verkrijgingsprijs_na_verkoop (k : Pakket) (n : ℚ) (h : n < k.aantal)
    (h0 : 0 < k.aantal) :
    (k.verkoop n).totaleVerkrijgingsprijs / (k.verkoop n).aantal =
      k.totaleVerkrijgingsprijs / k.aantal := by
  simp only [Pakket.verkoop, Pakket.verkrijgingsprijsVan]
  have h1 : k.aantal - n ≠ 0 := by linarith
  field_simp

/-- The persoonsgebonden aftrek never creates or enlarges a box 2 loss, and never raises the income:
a positive income stays nil or more, a negative one is left as it is (art. 4.12, 6.2 lid 3). -/
theorem persoonsgebondenAftrek_maakt_geen_verlies (inkomenVoorAftrek restant : Euro)
    (hr : 0 ≤ restant) :
    min 0 inkomenVoorAftrek ≤ inkomenUitAanmerkelijkBelang inkomenVoorAftrek restant ∧
      inkomenUitAanmerkelijkBelang inkomenVoorAftrek restant ≤ inkomenVoorAftrek := by
  unfold inkomenUitAanmerkelijkBelang persoonsgebondenAftrekBox2
  simp only [min_def, max_def]
  constructor <;> split_ifs <;> linarith

/-- Loss set-off never takes the belastbaar inkomen below nil and never raises it
(art. 4.1, 4.49). -/
theorem verliesverrekening_tot_nihil (s : Verliesstand) (inkomen : Euro) (h : 0 ≤ inkomen)
    (hs : ∀ v ∈ s.verliezen, 0 ≤ v.bedrag) :
    0 ≤ belastbaarInkomen inkomen (verrekenJaar s inkomen).verrekend ∧
      belastbaarInkomen inkomen (verrekenJaar s inkomen).verrekend ≤ inkomen := by
  have := verrekenMetVerliezen_som (s.jaar + 1) s.verliezen inkomen h hs
  simp only [verrekenJaar, h, ite_true, Jaarverrekening.verrekend, belastbaarInkomen]
  constructor <;> linarith [this.1, this.2]

end NlTax.Box2
