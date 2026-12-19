import NlTax.Basic

/-!
# Box 2 in 2026: income from a substantial interest (hoofdstuk 4 and art. 2.12 Wet IB 2001)

In this file
* `Parameters` with `p2026` and `p2025` (all law): the table of art. 2.12 and the € 500.000 of
  art. 4.14a and 4.14b.
* The tax of art. 2.12 as printed, kolom III included (`belastingAanmerkelijkBelang`).
* Who has an aanmerkelijk belang: the 5% test on shares and acquisition rights, per class too
  (art. 4.6 a and b, 4.7, 4.8), and the facts that pull shares into box 2 anyway (art. 4.10,
  4.11): `behoortTotAanmerkelijkBelang`. Shares for which it fails are box 3 (art. 2.14 lid 2),
  unless box 1 takes them first (shares held in a business, art. 2.14 lid 1).
* Reguliere voordelen: benefits minus costs (art. 4.12 a, 4.15), repayment of paid-in capital
  (art. 4.13 lid 1 b to d, 4.33), the fictief regulier voordeel of excessive borrowing with its
  running total (art. 4.13 lid 1 f, 4.14a) and the debts of relatives (art. 4.14b).
* Vervreemdingsvoordelen: overdrachtsprijs minus verkrijgingsprijs with the market-value rule
  (art. 4.19 to 4.22), the average price of one class (art. 4.21 lid 2 and 3), the step-up when
  shares become box 2 (art. 4.23), no interim loss (art. 4.24 lid 1 and 2), liquidation (art.
  4.34 lid 1 to 3) and the acquisition-price arithmetic of the roll-overs at death and gift
  (art. 4.17a lid 6, 4.17c lid 2, 4.19 lid 2, 4.39a, 4.39c).
* Inkomen uit aanmerkelijk belang (art. 4.12) after the persoonsgebonden aftrek (art. 6.2 lid 3),
  belastbaar inkomen (art. 4.1), and loss set-off as a yearly state: one year back, six (nine for
  losses of 2018 and earlier) forward, in the order of art. 4.49 lid 3 and Belastingplan 2019 art.
  XXXVI (`verrekenJaar`, `verrekenJaren`).
* The belastingkorting for a leftover loss (art. 4.53 lid 2 and 4).
* The partner split (art. 2.17 lid 2, 3 and 5 b).

Left out (the caller passes values that already reflect them)
* Facts: who is a partner or lineal relative, what is a vervreemding (art. 4.16, 4.17), market
  values, whether a debt counts or is excluded (art. 4.13 lid 4, 4.14a lid 6 and 7, 10a.23).
* The forfait for vbi's and foreign investment bodies (art. 4.13 lid 1 a, 4.14, 4.27); bonus shares
  of beleggingsinstellingen (art. 4.13 lid 1 e, 4.26).
* Art. 4.6 c to f (winstbewijzen, cooperatives, Vpb bodies) are not tested; options,
  genotsrechten and funds (art. 4.3 to 4.5b) enter only as the nominal values the caller passes.
* Emigration, immigration and te conserveren inkomen (art. 2.8, 4.14c, 4.14d, 4.16 lid 1 h, 4.25),
  non-residents (afdeling 7.3), lucratief belang (art. 3.95b).
* Instalment prices, options, price changes (art. 4.28 to 4.32), art. 4.12a, 4.24a, 4.24bis.
* Partnerships that start or end (UB IB 2001 art. 15bis, 15ter), art. 4.49 lid 4 and 4.53 lid 5.
* Dividend tax: it is part of the gross benefit (art. 4.15 lid 4 a) and a voorheffing (art. 9.2
  lid 1 b); the credit is not modelled.

Open legal questions (the docstring named gives the choice made)
* A belastbaar inkomen of nil or less in the table (`belastingAanmerkelijkBelang`).
* How an indirect holding is counted: proportionally (`Soort`).
* Shares and acquisition rights are tested apart, not added (`heeftAanmerkelijkBelang`).
* The family rule does not chain (`behoortTotAanmerkelijkBelang`).
* The maximum of art. 4.14a lid 2 also goes down after a negative amount (`maximumbedrag`).
* Loss set-off stops at nil (`verrekenJaar`); losses of 2018 and earlier keep nine years
  (`termijnVoorwaarts`).
* Partners split one joint sum (`gezamenlijkInkomen`).
* The belastingkorting uses the percentage of the year of conversion (`belastingkortingVerlies`).

Notes
* Kolom III makes the tax drop by up to € 0,535 just above € 68.843
  (`belasting_bijna_monotoon`).
* No rule rounds box 2 income or tax; every function is exact. The tests round only to compare
  with printed figures.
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
  /-- Kolom IV of the first row (24,5%). Art. 4.53 lid 2 also uses it. -/
  percentageEersteSchijf : ℚ
  /-- Kolom IV of the second row (31%). -/
  percentageTweedeSchijf : ℚ
  /-- The € 500.000 of art. 4.14a lid 2 (the base of the maximum) and art. 4.14b lid 1 and 2. -/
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

/-- The tax on the belastbaar inkomen uit aanmerkelijk belang `x`.

Art. 2.12: «De belasting op het belastbare inkomen uit aanmerkelijk belang (afdeling 4.1
respectievelijk afdeling 7.3) wordt bepaald aan de hand van de volgende tabel.» «Bij een belastbaar
inkomen uit aanmerkelijk belang van meer dan | maar niet meer dan | bedraagt de belasting het in
kolom III vermelde bedrag, vermeerderd met het bedrag dat wordt berekend door het in kolom IV
vermelde percentage te nemen van het gedeelte van het belastbare inkomen uit aanmerkelijk belang dat
het in kolom I vermelde bedrag te boven gaat»

The limit belongs to the first row («niet meer dan»). Kolom III is the printed 16.866, not
24,5% of 68.843 (16.866,535). Model choice: for `x ≤ 0` the tax is nil; the table is silent, and a
negative amount is a loss (art. 4.47), not a negative tax. -/
@[artikel "Wet IB 2001" "2.12",
  modelkeuze "belastbaar inkomen van nihil of minder geeft nihil belasting; de tabel zwijgt"]
def belastingAanmerkelijkBelang (p : Parameters) (x : Euro) : Euro :=
  if x ≤ 0 then 0
  else if x ≤ p.grensEersteSchijf then p.percentageEersteSchijf * x
  else p.bedragTweedeSchijf + p.percentageTweedeSchijf * (x - p.grensEersteSchijf)

/-! ## The partner split (art. 2.17) -/

/-- The joint box 2 income of full-year partners before the persoonsgebonden aftrek.

Art. 2.17 lid 5: «Indien de belastingplichtige gedurende het gehele kalenderjaar dezelfde partner
heeft, zijn gemeenschappelijke inkomensbestanddelen: [...] b. het inkomen uit aanmerkelijk belang
vóór vermindering met de persoonsgebonden aftrek;»
`eigen` and `partner` are each person's `inkomenVoorPersoonsgebondenAftrek`.
Model choice: the partners split one joint sum, as the return form does («Bereken dan het voordeel
uit aanmerkelijk belang en de aftrekbare kosten van u samen», C-biljet 2025 toelichting); the law
does not say whether a gain of one and a loss of the other are netted first. -/
@[artikel "Wet IB 2001" "2.17 lid 5 b",
  modelkeuze "partners verdelen één gezamenlijk bedrag, zoals het aangiftebiljet; de wet zwijgt"]
def gezamenlijkInkomen (eigen partner : Euro) : Euro := eigen + partner

/-- The part of the joint income a partner takes: `aandeel` times the joint amount.

Art. 2.17 lid 2: «Gemeenschappelijke inkomensbestanddelen [...] worden geacht bij hen op te komen,
[...] in de onderlinge verhouding die zij daarvoor ieder jaar bij het doen van aangifte kiezen.»
`aandeel` is between 0 and 1; the other partner gets `1 - aandeel`. Each partner then applies the
aftrek, the own losses and the own table. -/
@[artikel "Wet IB 2001" "2.17 lid 2"]
def toegerekendInkomen (aandeel : ℚ) (gezamenlijk : Euro) : Euro := aandeel * gezamenlijk

/-- The split when the partners chose none.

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

/-- «voor ten minste 5% van [...] aandeelhouder is» or «rechten heeft [...] tot ten minste 5%»:
a positive holding of at least 5% of the capital. Exactly 5% counts. -/
@[artikel "Wet IB 2001" "4.6 a en b, 4.7 lid 1"]
abbrev tenMinsteVijfProcent (gehouden kapitaal : ℚ) : Prop :=
  0 < gehouden ∧ drempel * kapitaal ≤ gehouden

/-- The 5% test on shares and rights, for all classes together and for each class.

Art. 4.6 a and b (see `Soort`). Art. 4.7 lid 1: «Indien een vennootschap verschillende soorten
aandelen heeft, heeft de belastingplichtige ook een aanmerkelijk belang indien hij, al dan niet
tezamen met zijn partner, direct of indirect: a. voor ten minste 5% van het geplaatste kapitaal van
een soort aandelen aandeelhouder is of b. rechten heeft om direct of indirect aandelen van een soort
te verwerven tot ten minste 5% van het van die soort geplaatste kapitaal.»
Model choice: each onderdeel stands alone; 3% in shares plus rights to 3% is no aanmerkelijk
belang (the law does not say they add up). Art. 4.6 c to f are left out. Which classes are one
class (art. 4.7 lid 2) is the caller's fact. -/
@[artikel "Wet IB 2001" "4.6 a en b, 4.7 lid 1, 4.8",
  modelkeuze "aandelen en verwervingsrechten worden niet opgeteld; elk onderdeel apart"]
abbrev heeftAanmerkelijkBelang (soorten : List Soort) : Prop :=
  tenMinsteVijfProcent (soorten.map Soort.aandelen).sum (soorten.map Soort.kapitaal).sum
    ∨ tenMinsteVijfProcent (soorten.map Soort.rechten).sum (soorten.map Soort.kapitaal).sum
    ∨ ∃ s ∈ soorten, tenMinsteVijfProcent s.aandelen s.kapitaal ∨ tenMinsteVijfProcent s.rechten s.kapitaal

/-- Whether the taxpayer's own shares in a company are box 2 (otherwise box 3; shares held in a
business are box 1 first, art. 2.14 lid 1, which is the caller's fact).

Art. 4.9: «Indien een belastingplichtige een aanmerkelijk belang heeft in een vennootschap, behoren
daartoe ook zijn overige aandelen in of winstbewijzen van die vennootschap.» Art. 4.10: «De tot het
vermogen van de belastingplichtige behorende aandelen in of winstbewijzen van een vennootschap
waarin hij geen, maar zijn partner of een van de bloed- of aanverwanten in de rechte lijn van de
belastingplichtige of zijn partner wel een aanmerkelijk belang heeft, behoren voor de
belastingplichtige tot een aanmerkelijk belang.» Art. 4.11: «Indien tot het vermogen van de
belastingplichtige behorende aandelen of winstbewijzen niet op grond van de overige artikelen van
deze afdeling tot een aanmerkelijk belang behoren, wordt een aanmerkelijk belang aanwezig geacht
indien artikel 3.65, 4.17, 4.17a, 4.17b, 4.17c, 4.40 of 4.41 is toegepast.» Art. 2.14 lid 2:
«Voorzover vermogensbestanddelen inkomen, al dan niet vrijgesteld, uit werk en woning of uit
aanmerkelijk belang genereren, worden zij niet in aanmerking genomen voor de bepaling van het
belastbare inkomen uit sparen en beleggen.»
The test is per company (4.9), so all classes go together. `meetrek` says that a partner or lineal
relative has an aanmerkelijk belang in the company under art. 4.6 or 4.7; `fictief` that art. 4.11
applies (facts). Model choice: the relative must have the aanmerkelijk belang under art. 4.6 or
4.7, not only under 4.10 (no chain; the law and the MvT are silent). -/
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

/-- The reguliere voordelen minus the costs (art. 4.12 a).

Art. 4.15 lid 1: «Kosten van reguliere voordelen zijn de daarop drukkende kosten voorzover zij zijn
gemaakt tot verwerving, inning en behoud van die voordelen en in hun totale omvang niet overtreffen
wat gebruikelijk is.» Lid 4: «Tot de kosten behoren niet: a. geheven dividendbelasting [...]».
There is no floor: costs above the benefits make it negative. -/
@[artikel "Wet IB 2001" "4.12 a, 4.15"]
def Voordelen.regulierInkomen (v : Voordelen) : Euro := v.reguliereVoordelen - v.aftrekbareKosten

/-- Inkomen uit aanmerkelijk belang before the persoonsgebonden aftrek: onderdeel a plus
onderdeel b of art. 4.12. It can be negative. For partners this is what art. 2.17 lid 5 b splits. -/
@[artikel "Wet IB 2001" "4.12 a en b"]
def Voordelen.inkomenVoorPersoonsgebondenAftrek (v : Voordelen) : Euro :=
  v.regulierInkomen + v.vervreemdingsvoordelen

/-- The part of a repayment of paid-in capital that is NOT a regulier voordeel.

Art. 4.13 lid 1 b: «de teruggaaf van wat op aandelen is gestort, waarbij een teruggaaf geen regulier
voordeel vormt voorzover de teruggaaf niet meer bedraagt dan de verkrijgingsprijs van de
desbetreffende aandelen en tevoren de algemene vergadering van aandeelhouders tot deze teruggaaf
heeft besloten en de nominale waarde van de desbetreffende aandelen bij statutenwijziging met een
gelijk bedrag is verminderd;» Lid 1 c and d say the same for funds and winstbewijzen without the
two conditions. `voorwaarden` says whether the conditions hold (for c and d: true). Only the part up
to a positive verkrijgingsprijs is free. -/
@[artikel "Wet IB 2001" "4.13 lid 1 b, c en d"]
def teruggaafBuitenReguliereVoordelen (teruggaaf verkrijgingsprijs : Euro) (voorwaarden : Bool) :
    Euro :=
  if voorwaarden then min teruggaaf (max 0 verkrijgingsprijs) else 0

/-- The regulier voordeel from a repayment of paid-in capital: the repayment minus the free part. -/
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

/-- The maximum of art. 4.14a lid 2: the base plus the running total of earlier fictief reguliere
voordelen.

«Het maximumbedrag, bedoeld in het eerste lid, bedraagt € 500.000, vermeerderd met de bedragen die
eerder op grond van artikel 4.13, eerste lid, onderdeel f, of op grond van een naar aard en
strekking daarmee vergelijkbare buitenlandse regeling in de heffing zijn betrokken.»
`basis` is the printed amount of the year (`p.maximumbedragSchulden`; 700.000 in 2023), `saldo`
the earlier amounts with their sign, positive minus negative, for the taxpayer and the partner
together (lid 3). Model reading: «vermeerderd met» a negative amount lowers the maximum, as the MvT
says («bij een negatief fictief regulier voordeel leidt dit tot een lager maximumbedrag, doch ten
minste € 500.000», Kamerstuk 35 496, nr. 3); no source reads it otherwise. -/
@[artikel "Wet IB 2001" "4.14a lid 2 en 3"]
def maximumbedrag (basis saldo : Euro) : Euro := basis + saldo

/-- The fictief regulier voordeel of a year: positive above the maximum, negative below it, but
never more negative than the running total.

Art. 4.14a lid 1: «Als het bovenmatige deel van schulden, bedoeld in artikel 4.13, eerste lid,
onderdeel f, wordt in aanmerking genomen: a. als positief bedrag: de totale som van die schulden
voor zover deze het maximumbedrag, bedoeld in het tweede lid, overschrijdt; b. als negatief bedrag:
de totale som van die schulden voor zover deze lager is dan het maximumbedrag, bedoeld in het
tweede lid, doch ten hoogste het bedrag dat eerder ingevolge onderdeel a [...] in de heffing is
betrokken, voor zover ter zake van dat bedrag nog niet eerder een negatief bedrag als het
bovenmatige deel van schulden in aanmerking is genomen.»
`schulden` is the nominal total at the end of the year (lid 4) of the taxpayer and the partner
together, counted once (lid 3), after the exclusions of lid 6 and 7, art. 4.13 lid 4 and 10a.23,
plus debts of relatives under art. 4.14b (`toegerekendeSchuldVerbondenPersoon`). Without an
aanmerkelijk belang at the end of the year pass `schuldenEindeJaar`. Model simplification: amounts
taxed abroad and the start of residence (art. 4.14c) are left out, so `saldo` is what was taxed
here. -/
@[artikel "Wet IB 2001" "4.13 lid 1 f, 4.14a lid 1, 3 en 4"]
def fictiefRegulierVoordeel (basis saldo schulden : Euro) : Euro :=
  if maximumbedrag basis saldo < schulden then schulden - maximumbedrag basis saldo
  else -min (maximumbedrag basis saldo - schulden) saldo

/-- The running total after the year: the old total plus this year's fictief regulier voordeel.
It is the `saldo` of next year's `maximumbedrag` (see `saldo_na_jaar`). -/
@[artikel "Wet IB 2001" "4.14a lid 1 b en lid 2"]
def saldoFictiefRegulierVoordeel (basis saldo schulden : Euro) : Euro :=
  saldo + fictiefRegulierVoordeel basis saldo schulden

/-- The debts to use at the end of the year.

Art. 4.14a lid 5: «Indien de belastingplichtige aan het einde van het jaar, anders dan door een
vervreemding als bedoeld in artikel 4.16, eerste lid, aanhef en onderdeel h, niet langer een
aanmerkelijk belang heeft, wordt het eerste lid toegepast alsof de belastingplichtige op dat moment
een aanmerkelijk belang heeft en het bedrag van de schulden nihil is.» Emigration (onderdeel h) is
left out. -/
@[artikel "Wet IB 2001" "4.14a lid 5"]
def schuldenEindeJaar (schulden : Euro) (aanmerkelijkBelangAanEinde : Bool) : Euro :=
  if aanmerkelijkBelangAanEinde then schulden else 0

/-- The debt of a lineal relative without an aanmerkelijk belang that counts for one taxpayer.

Art. 4.14b lid 1: «Schulden die een met de belastingplichtige verbonden persoon [...] heeft bij
vennootschappen waarin de belastingplichtige een aanmerkelijk belang [...] heeft, maar waarin de
verbonden persoon geen aanmerkelijk belang [...] heeft, worden als schulden als bedoeld in artikel
4.14a, eerste lid, in aanmerking genomen bij de belastingplichtige voor zover de schulden van de
verbonden persoon meer bedragen dan € 500.000 en voor die verbonden persoon geen schulden zijn als
bedoeld in artikel 4.14a, zesde lid.» Lid 2: «Het bedrag van € 500.000, bedoeld in het eerste lid,
geldt voor de verbonden persoon en zijn partner gezamenlijk.» Lid 4: «[...] wordt het ingevolge het
eerste lid als schulden in aanmerking te nemen bedrag in gelijke delen bij ieder van hen in
aanmerking genomen.»
`schulden` is the debt of the relative and the relative's partner together, `uitgezonderd` their
own-home debts under art. 4.14a lid 6, `aantal` the number of taxpayers among whom it is split
(1 or more; Lean gives nil for 0). Lid 3 and 5 are for the caller. -/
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

/-- The consideration that counts: the agreed one, or the market value (art. 4.22 lid 1). -/
@[artikel "Wet IB 2001" "4.22 lid 1"]
def Transactie.tegenprestatieInAanmerking (t : Transactie) : Euro :=
  if t.zakelijk then t.tegenprestatie else t.waarde

/-- Art. 4.20: «Onder overdrachtsprijs wordt verstaan de tegenprestatie bij de vervreemding,
verminderd met de ten laste van de vervreemder komende kosten.» With art. 4.22 lid 1 the market
value replaces only the consideration; the costs still count. -/
@[artikel "Wet IB 2001" "4.20, 4.22 lid 1"]
def Transactie.overdrachtsprijs (t : Transactie) : Euro := t.tegenprestatieInAanmerking - t.kosten

/-- Art. 4.21 lid 1: «Onder verkrijgingsprijs wordt verstaan de tegenprestatie bij de verkrijging
vermeerderd met de ten laste van de verkrijger gekomen kosten.» With art. 4.22 lid 1. -/
@[artikel "Wet IB 2001" "4.21 lid 1, 4.22 lid 1"]
def Transactie.verkrijgingsprijs (t : Transactie) : Euro := t.tegenprestatieInAanmerking + t.kosten

/-- Art. 4.19 lid 1: «De vervreemdingsvoordelen worden gesteld op de overdrachtsprijs verminderd
met de verkrijgingsprijs.» It can be negative. -/
@[artikel "Wet IB 2001" "4.19 lid 1"]
def vervreemdingsvoordeel (overdrachtsprijs verkrijgingsprijs : Euro) : Euro :=
  overdrachtsprijs - verkrijgingsprijs

/-- The shares of one class one person holds, with their total verkrijgingsprijs.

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

/-- Buying more shares of the class: the number and the total price go up (art. 4.21 lid 1 and 2).
`prijs` is the verkrijgingsprijs of the new lot (`Transactie.verkrijgingsprijs`). -/
@[artikel "Wet IB 2001" "4.21 lid 1 en 2"]
def Pakket.koop (k : Pakket) (aantal : ℚ) (prijs : Euro) : Pakket :=
  ⟨k.aantal + aantal, k.totaleVerkrijgingsprijs + prijs⟩

/-- The verkrijgingsprijs of `n` shares of the class: `n` times the average (art. 4.21 lid 2). -/
@[artikel "Wet IB 2001" "4.21 lid 2"]
def Pakket.verkrijgingsprijsVan (k : Pakket) (n : ℚ) : Euro :=
  k.totaleVerkrijgingsprijs * n / k.aantal

/-- What is left after selling `n` shares.

Art. 4.21 lid 3: «Indien bij een vervreemding een verkrijgingsprijs in aanmerking is genomen met
toepassing van het tweede lid, wordt bij de berekening van de verkrijgingsprijs van de
niet-vervreemde aandelen of winstbewijzen uitgegaan van de bij de vervreemding in aanmerking
genomen verkrijgingsprijs.» The rest keeps the same average
(`gemiddelde_verkrijgingsprijs_na_verkoop`). -/
@[artikel "Wet IB 2001" "4.21 lid 3"]
def Pakket.verkoop (k : Pakket) (n : ℚ) : Pakket :=
  ⟨k.aantal - n, k.totaleVerkrijgingsprijs - k.verkrijgingsprijsVan n⟩

/-- Shares that become part of an aanmerkelijk belang after they were acquired take the market
value then as their price.

Art. 4.23: «Indien een aandeel of winstbewijs op een tijdstip na de verkrijging daarvan tot een
aanmerkelijk belang gaat behoren, wordt de verkrijgingsprijs van dat aandeel of winstbewijs gesteld
op de waarde in het economische verkeer die op dat tijdstip daaraan kan worden toegekend.»
So growth before the shares entered box 2 is not taxed in box 2. `waarde` is the value of all the
shares of `k` at that moment. -/
@[artikel "Wet IB 2001" "4.23"]
def Pakket.naarAanmerkelijkBelang (k : Pakket) (waarde : Euro) : Pakket :=
  { k with totaleVerkrijgingsprijs := waarde }

/-- The vervreemdingsvoordeel that counts when the seller keeps the interest.

Art. 4.24 lid 1: «Indien de belastingplichtige aandelen of winstbewijzen vervreemdt maar zijn
belang bij de activiteiten van de vennootschap direct of indirect geheel of nagenoeg geheel
behoudt, wordt een negatief vervreemdingsvoordeel niet in aanmerking genomen.»
`belangBehouden` says that lid 1 (or lid 4) applies and lid 3 and 5 do not (facts). -/
@[artikel "Wet IB 2001" "4.24 lid 1"]
def vervreemdingsvoordeelInAanmerking (voordeel : Euro) (belangBehouden : Bool) : Euro :=
  if belangBehouden then max 0 voordeel else voordeel

/-- The loss that art. 4.24 lid 1 did not take: it is added to the verkrijgingsprijs of the shares
the seller kept or of the shares through which he kept the interest.

Art. 4.24 lid 2: «Het negatieve vervreemdingsvoordeel dat op grond van het eerste lid niet in
aanmerking wordt genomen, wordt: a. indien de belastingplichtige aandelen in de vennootschap
behoudt, gevoegd bij de verkrijgingsprijs van de overige aandelen in de vennootschap; b. [...]
gevoegd bij de verkrijgingsprijs van de aandelen in de vennootschap door middel waarvan hij het
belang direct of indirect heeft behouden;» -/
@[artikel "Wet IB 2001" "4.24 lid 2"]
def nietGenomenVerlies (voordeel : Euro) (belangBehouden : Bool) : Euro :=
  vervreemdingsvoordeelInAanmerking voordeel belangBehouden - voordeel

/-- The vervreemdingsvoordeel of a liquidation payment.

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

/-- The negative benefit when the liquidation is complete.

Art. 4.34 lid 3: «Indien bij ontbinding van de vennootschap nadat de vereffening van het vermogen is
voltooid, na toepassing van het tweede lid een bedrag aan verkrijgingsprijs resteert, wordt het
restant aan verkrijgingsprijs aangemerkt als negatief vervreemdingsvoordeel.» -/
@[artikel "Wet IB 2001" "4.34 lid 3"]
def vervreemdingsvoordeelBijOntbinding (resterendeVerkrijgingsprijs : Euro) : Euro :=
  -max 0 resterendeVerkrijgingsprijs

/-! ## Roll-over at death and gift: the acquisition-price arithmetic

Whether art. 4.17a or 4.17c applies, and which assets are business assets, are facts. -/

/-- The ondernemingsvermogen: business assets plus investments up to 5% of them.

Art. 4.17a lid 6: «Voor de toepassing van dit artikel worden als ondernemingsvermogen aangemerkt:
a. de bezittingen en schulden voor zover toerekenbaar aan de onderneming of medegerechtigdheid,
bedoeld in het eerste lid, onderdeel a, vermeerderd met: b. het beleggingsvermogen tot ten hoogste
vijf percent van de waarde in het economische verkeer van de bezittingen en schulden, bedoeld in
onderdeel a.» Art. 4.17c lid 3 applies it to gifts. Both amounts are the parts that belong to the
shares transferred (a fact; lid 7 to 12 decide what is business). -/
@[artikel "Wet IB 2001" "4.17a lid 6, 4.17c lid 3"]
def ondernemingsvermogen (bedrijfsvermogen beleggingsvermogen : Euro) : Euro :=
  bedrijfsvermogen + min beleggingsvermogen (pct 5 * bedrijfsvermogen)

/-- The part of a gift's overdrachtsprijs that is not a disposal under the roll-over.

Art. 4.17c lid 2: «Indien het eerste lid toepassing vindt, wordt niet als vervreemding aangemerkt
het deel van de overdrachtsprijs dat toerekenbaar is aan het ondernemingsvermogen van de
vennootschap waarop de aandelen of winstbewijzen betrekking hebben, doch nooit meer dan de
overdrachtsprijs verminderd met de tegenprestatie.» For an inheritance (art. 4.17a lid 2) there is
no cap and no tegenprestatie: the part is the ondernemingsvermogen itself. -/
@[artikel "Wet IB 2001" "4.17c lid 2"]
def nietVervreemdBijSchenking (overdrachtsprijs toerekenbaar tegenprestatie : Euro) : Euro :=
  min toerekenbaar (overdrachtsprijs - tegenprestatie)

/-- The verkrijgingsprijs used for the taxed part under a roll-over.

Art. 4.19 lid 2: «Ingeval artikel 4.17a of artikel 4.17c toepassing vindt, wordt in afwijking van
het eerste lid, tweede volzin, als verkrijgingsprijs in aanmerking genomen de verkrijgingsprijs die
in aanmerking zou zijn genomen ingeval niet was verzocht om toepassing van artikel 4.17a,
onderscheidenlijk artikel 4.17c, met dien verstande dat ingeval alsdan de verkrijgingsprijs meer
zou bedragen dan de overdrachtsprijs, als verkrijgingsprijs wordt genomen een bedrag gelijk aan de
overdrachtsprijs.» `belasteOverdrachtsprijs` is the overdrachtsprijs minus the part that is not a
disposal. -/
@[artikel "Wet IB 2001" "4.19 lid 2"]
def verkrijgingsprijsBijDoorschuiving (verkrijgingsprijs belasteOverdrachtsprijs : Euro) : Euro :=
  min verkrijgingsprijs belasteOverdrachtsprijs

/-- The verkrijgingsprijs the heirs or the donee take over for the rolled-over part.

Art. 4.39a lid 1: «[...] geldt bij de erfgenamen als verkrijgingsprijs voor het deel van de
overgang dat ingevolge artikel 4.17a niet als vervreemding wordt aangemerkt, de verkrijgingsprijs
die gold voor de erflater, verminderd met het deel daarvan dat ingevolge artikel 4.19, tweede lid,
bij hem in aanmerking is genomen voor de bepaling van het vervreemdingsvoordeel.» Art. 4.39c lid 1
says the same for a gift. For the taxed part they acquire at market value (art. 4.21, 4.22). -/
@[artikel "Wet IB 2001" "4.39a lid 1, 4.39c lid 1"]
def doorgeschovenVerkrijgingsprijs (verkrijgingsprijs gebruikt : Euro) : Euro :=
  verkrijgingsprijs - gebruikt

/-! ## Inkomen and belastbaar inkomen (art. 4.12, 6.2 lid 3, 4.1) -/

/-- The part of the persoonsgebonden aftrek that box 2 absorbs.

Art. 6.2 lid 3: «Voorzover de persoonsgebonden aftrek het inkomen uit werk en woning en het
belastbaar inkomen uit sparen en beleggen van het kalenderjaar niet vermindert, vermindert de
aftrek het inkomen uit aanmerkelijk belang van het jaar, maar niet verder dan tot nihil.»
`restant` is what box 1 and box 3 left (≥ 0); `inkomenVoorAftrek` the person's box 2 income before
the aftrek (after the partner split). Te conserveren inkomen (lid 4) is left out. The whole
assessment applies it in `NlTax.Inkomstenbelasting.persoonsgebondenAftrekAanmerkelijkBelang`. -/
@[artikel "Wet IB 2001" "6.2 lid 3"]
def persoonsgebondenAftrekBox2 (restant inkomenVoorAftrek : Euro) : Euro :=
  min restant (max 0 inkomenVoorAftrek)

/-- Inkomen uit aanmerkelijk belang: the income before the aftrek minus the part of the
persoonsgebonden aftrek that box 2 absorbs.

Art. 4.12, last words: «verminderd met de persoonsgebonden aftrek (hoofdstuk 6).» A negative result
is a loss (art. 4.47); the aftrek never makes or enlarges one
(`persoonsgebondenAftrek_maakt_geen_verlies`). -/
@[artikel "Wet IB 2001" "4.12, 6.2 lid 3"]
def inkomenUitAanmerkelijkBelang (inkomenVoorAftrek restant : Euro) : Euro :=
  inkomenVoorAftrek - persoonsgebondenAftrekBox2 restant inkomenVoorAftrek

/-- Art. 4.1: «Belastbaar inkomen uit aanmerkelijk belang is het inkomen uit aanmerkelijk belang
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

/-- How many years after the loss year a loss can still be set off.

Art. 4.49 lid 1: «Het verlies uit aanmerkelijk belang wordt verrekend met de inkomens uit
aanmerkelijk belang van het voorafgaande kalenderjaar en de zes volgende kalenderjaren.»
Model choice: losses of 2018 and earlier keep nine years. Belastingplan 2019 (Stb. 2018, 504) only
replaced «negen» by «zes»; the MvT says: «Voor verliezen uit aanmerkelijk belang die zijn ontstaan
in 2018 of eerdere jaren blijft gelden dat deze verrekenbaar zijn met de inkomens uit aanmerkelijk
belang van het voorafgaande jaar en de negen volgende kalender jaren.» (Kamerstuk 35 026, nr. 3).
No article with that rule was found; art. XXXVI only makes sense with it. -/
@[artikel "Wet IB 2001" "4.49 lid 1",
  modelkeuze "verliezen van 2018 en eerder: negen jaar, volgens de MvT; geen wetsartikel gevonden"]
def termijnVoorwaarts (verliesjaar : ℕ) : ℕ := if verliesjaar ≤ 2018 then 9 else 6

/-- The place of a loss in the order of set-off: earlier is set off first.

Art. 4.49 lid 3: «De verrekening vindt plaats in de volgorde waarin de verliezen zijn ontstaan en de
inkomens zijn genoten.» Belastingplan 2019 art. XXXVI: «In afwijking van artikel 4.49, derde lid,
van de Wet inkomstenbelasting 2001 wordt een verlies uit aanmerkelijk belang: a. dat wordt geleden
in het kalenderjaar 2019 verrekend vóór verliezen uit aanmerkelijk belang die zijn of worden geleden
in de kalenderjaren 2017 en 2018; b. dat wordt geleden in het kalenderjaar 2020 verrekend vóór een
verlies uit aanmerkelijk belang dat is of wordt geleden in het kalenderjaar 2018.»
So the order runs 2016, 2019, 2017, 2020, 2018, 2021, ... -/
@[artikel "Wet IB 2001" "4.49 lid 3; Belastingplan 2019 (Stb. 2018, 504) art. XXXVI"]
def volgorde (verliesjaar : ℕ) : ℚ :=
  if verliesjaar = 2019 then 2016 + 1 / 2
  else if verliesjaar = 2020 then 2017 + 1 / 2
  else verliesjaar

/-- Put a new loss in its place in a list kept in the order of set-off (`volgorde`). -/
@[artikel "Wet IB 2001" "4.49 lid 3; Belastingplan 2019 (Stb. 2018, 504) art. XXXVI"]
def voegVerliesToe (v : Verlies) : List Verlies → List Verlies
  | [] => [v]
  | w :: rest => if volgorde v.jaar < volgorde w.jaar then v :: w :: rest else w :: voegVerliesToe v rest

/-- Set the losses of `verliezen`, in list order, off against the income `ruimte` of year `jaar`.
Returns the parts used (in order) and the losses left.

Art. 4.49 lid 1 and 3. A loss can be used in `jaar` up to its last forward year
(`termijnVoorwaarts`). Each loss takes as much of what is left of the income as it can. A loss
whose term has passed is skipped but stays in the list: it is still a «nog niet verrekend
verlies» that art. 4.53 can turn into a belastingkorting, up to the ninth year after the loss
(art. 4.53 lid 4). The list holds only losses of earlier years (`Verliesstand`). -/
@[artikel "Wet IB 2001" "4.49 lid 1 en 3, 4.53 lid 1"]
def verrekenMetVerliezen (jaar : ℕ) : Euro → List Verlies → List Verlies × List Verlies
  | _, [] => ([], [])
  | ruimte, v :: rest =>
    if jaar ≤ v.jaar + termijnVoorwaarts v.jaar then
      let gebruikt := min ruimte v.bedrag
      let r := verrekenMetVerliezen jaar (ruimte - gebruikt) rest
      ((if 0 < gebruikt then [⟨v.jaar, gebruikt⟩] else []) ++ r.1,
        (if gebruikt < v.bedrag then [⟨v.jaar, v.bedrag - gebruikt⟩] else []) ++ r.2)
    else
      let r := verrekenMetVerliezen jaar ruimte rest
      (r.1, v :: r.2)

/-- The loss position of one person at the end of a year: the year, the belastbaar inkomen of that
year still open to a loss of the next year (carry-back), and the unused losses in the order of
set-off.

Art. 4.49 lid 1 (one year back). Losses are personal: partners each keep their own (the split of
art. 2.17 comes before). Start a person with the last year done, e.g.
`⟨2025, belastbaar inkomen 2025, losses⟩`. -/
@[artikel "Wet IB 2001" "4.49 lid 1 en 3"]
structure Verliesstand where
  /-- The last year processed. -/
  jaar : ℕ
  /-- The belastbaar inkomen of that year not yet absorbed by a later loss (nil or more). -/
  openInkomen : Euro
  /-- Losses not yet set off, in the order of set-off; those past their set-off term stay for the
  belastingkorting of art. 4.53. -/
  verliezen : List Verlies

attribute [artikel "Wet IB 2001" "4.49 lid 1"] Verliesstand.jaar Verliesstand.openInkomen
attribute [artikel "Wet IB 2001" "4.49 lid 1 en 3"] Verliesstand.verliezen

/-- The result of the loss set-off of one year. -/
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

/-- The te verrekenen verliezen of the year, for art. 4.1: the sum of the parts used. -/
@[artikel "Wet IB 2001" "4.1"]
def Jaarverrekening.verrekend (r : Jaarverrekening) : Euro := som r.gebruikt

/-- The loss set-off for the year after `s.jaar`, with that year's inkomen uit aanmerkelijk belang
`inkomen` (after the aftrek).

Art. 4.49 lid 1 and 3 (`verrekenMetVerliezen`). A positive income is reduced by the earlier
losses in order and what is left stays open for a loss of the next year. A negative income is a
new loss (art. 4.47): it first goes back to the income still open from the year before, and the
rest joins the list in its place.
Model choice: the set-off stops at nil. «niet verder dan tot nihil» is not in art. 4.49; it
follows from setting off «met de inkomens» and art. 4.1. -/
@[artikel "Wet IB 2001" "4.47, 4.49 lid 1 en 3",
  modelkeuze "verliesverrekening niet verder dan tot nihil; volgt uit 4.1 en 4.49, niet met zoveel woorden"]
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

/-- The belastingkorting for a loss left when the aanmerkelijk belang has ended.

Art. 4.53 lid 1: «Indien de belastingplichtige en zijn partner in het kalenderjaar en het daaraan
voorafgaande kalenderjaar geen aanmerkelijk belang hebben, wordt een nog niet verrekend verlies uit
aanmerkelijk belang op verzoek van de belastingplichtige omgezet in een belastingkorting voor
verlies uit aanmerkelijk belang.» Lid 2: «De belastingkorting bedraagt het in de eerste regel van
de vierde kolom van de tabel in artikel 2.12 opgenomen percentage van het nog niet verrekende
verlies.» It reduces only the box 1 tax, with the premie volksverzekeringen when both are in one
assessment (art. 2.11a lid 1 and 2).
Model choice: `p` is the table of the year of conversion; lid 2 names no year, and the
Belastingdienst takes the year in which the credit is first set off. -/
@[artikel "Wet IB 2001" "4.53 lid 1 en 2",
  modelkeuze "percentage van het jaar van omzetting (Belastingdienst); lid 2 noemt geen jaar"]
def belastingkortingVerlies (p : Parameters) (nogNietVerrekendVerlies : Euro) : Euro :=
  p.percentageEersteSchijf * nogNietVerrekendVerlies

/-- The last year whose box 1 tax the belastingkorting can reduce.

Art. 4.53 lid 4: «De belastingkorting voor verlies uit aanmerkelijk belang vermindert de belasting
op het belastbare inkomen uit werk en woning van het in het eerste lid, eerste volzin, eerstbedoelde
kalenderjaar en de zeven daarop volgende jaren, maar uiterlijk van het negende jaar volgend op het
jaar waarin het verlies is geleden.» `omzettingsjaar` is the year of lid 1 for which the
conversion is asked; the first year of use is that year. The death case of lid 4, second sentence
(only the year of death), is left out. -/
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
      List.sum_cons, List.sum_nil] at ih ih' ⊢ <;> constructor <;> linarith [ih.1, ih.2, ih'.1, ih'.2]

/-! ## Results -/

/-- € 68.844 of box 2 income costs € 0,225 LESS tax than € 68.843 (art. 2.12, 2026): kolom III
(16.866) is below 24,5% of 68.843 (16.866,535). -/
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
    belastingAanmerkelijkBelang p2026 ((u + v) / 2) + belastingAanmerkelijkBelang p2026 ((u + v) / 2)
      ≤ belastingAanmerkelijkBelang p2026 u + belastingAanmerkelijkBelang p2026 v + 107 / 200 := by
  unfold belastingAanmerkelijkBelang
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- With one class of shares and no rights or family facts, the shares are box 2 exactly when the
taxpayer and partner hold at least 5% of the capital that counts; exactly 5% is box 2, anything
less is box 3 (art. 4.6 a, 4.8, 2.14 lid 2). -/
theorem vijf_procent_grens (aandelen geplaatst ingekocht : ℚ) (hk : 0 < geplaatst - ingekocht) :
    behoortTotAanmerkelijkBelang [{ aandelen, geplaatst, ingekocht }] false false ↔
      pct 5 * (geplaatst - ingekocht) ≤ aandelen := by
  have h5 : 0 < pct 5 * (geplaatst - ingekocht) := by unfold pct; positivity
  simp [behoortTotAanmerkelijkBelang, heeftAanmerkelijkBelang, tenMinsteVijfProcent,
    Soort.kapitaal, drempel]
  intro h
  linarith

/-- The running total of fictief reguliere voordelen after a year depends only on that year's
debt: it is the debt above the base, or nil (art. 4.14a lid 1 and 2, read with the MvT). -/
theorem saldo_na_jaar (basis saldo schulden : Euro) (h : 0 ≤ saldo) :
    saldoFictiefRegulierVoordeel basis saldo schulden = max 0 (schulden - basis) := by
  unfold saldoFictiefRegulierVoordeel fictiefRegulierVoordeel maximumbedrag
  split_ifs with h1
  · rw [max_eq_right (by linarith)]; ring
  · rcases le_total (basis + saldo - schulden) saldo with h2 | h2
    · rw [min_eq_left h2, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h2, max_eq_left (by linarith)]; ring

/-- The fictief regulier voordeel of a year is the debt, counted as at least the base, minus the
maximum; so a repayment gives back at most what was taxed before (art. 4.14a lid 1 and 2). -/
theorem fictiefRegulierVoordeel_eq (basis saldo schulden : Euro) (h : 0 ≤ saldo) :
    fictiefRegulierVoordeel basis saldo schulden = max schulden basis - maximumbedrag basis saldo := by
  have hs := saldo_na_jaar basis saldo schulden h
  unfold saldoFictiefRegulierVoordeel at hs
  unfold maximumbedrag
  rcases le_total schulden basis with h2 | h2
  · rw [max_eq_right h2]; rw [max_eq_left (by linarith)] at hs; linarith
  · rw [max_eq_left h2]; rw [max_eq_right (by linarith)] at hs; linarith

/-- Selling part of a class of shares does not change the average verkrijgingsprijs of the shares
kept (art. 4.21 lid 2 and 3). -/
theorem gemiddelde_verkrijgingsprijs_na_verkoop (k : Pakket) (n : ℚ) (h : n < k.aantal)
    (h0 : 0 < k.aantal) :
    (k.verkoop n).totaleVerkrijgingsprijs / (k.verkoop n).aantal =
      k.totaleVerkrijgingsprijs / k.aantal := by
  simp only [Pakket.verkoop, Pakket.verkrijgingsprijsVan]
  have h1 : k.aantal - n ≠ 0 := by linarith
  field_simp

/-- The persoonsgebonden aftrek never creates or enlarges a box 2 loss: a positive income stays
nil or more, a negative one is left as it is (art. 4.12, 6.2 lid 3). -/
theorem persoonsgebondenAftrek_maakt_geen_verlies (inkomenVoorAftrek restant : Euro)
    (hr : 0 ≤ restant) :
    min 0 inkomenVoorAftrek ≤ inkomenUitAanmerkelijkBelang inkomenVoorAftrek restant ∧
      inkomenUitAanmerkelijkBelang inkomenVoorAftrek restant ≤ inkomenVoorAftrek := by
  unfold inkomenUitAanmerkelijkBelang persoonsgebondenAftrekBox2
  rcases le_total 0 inkomenVoorAftrek with h | h
  · rw [max_eq_right h, min_eq_left h]
    have := min_le_right restant inkomenVoorAftrek
    have := le_min hr h
    constructor <;> linarith
  · rw [max_eq_left h, min_eq_right h, min_eq_right hr]
    constructor <;> linarith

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
