import NlTax.Box1.Tarief

/-!
# Annuities: lijfrente premiums, payments and surrender (afdeling 3.5, 3.7, 3.8 Wet IB 2001)

A lijfrente is an annuity someone buys for his old age. The premium can be deducted up to a limit,
the payments are taxed later, and breaking the conditions costs tax and a penalty of 20%, the
revisierente.

In this file
1. The figures of the year (`p2027`, `p2026`, `p2025`) and the jaarruimte of older years
   (`ruimte2016` to `ruimte2027`).
2. The jaarruimte: 30% of last year's income above the franchise, minus the pension build-up
   (art. 3.127 lid 1, 3 and 4, 10a.25).
3. The reserveringsruimte: unused jaarruimte of the ten years before (art. 3.127 lid 2).
4. Entrepreneurs who stop: the stakingslijfrente (art. 3.129) and the old oudedagsreserve
   (art. 10a.29).
5. The total deduction (art. 3.124) and the year in which a premium counts (art. 3.130).
6. The payments. They are untaxed up to the premiums that were never deducted, which the
   Belastingdienst calls the saldomethode (art. 3.107a, 10a.6).
7. Breaking the conditions, for example by a surrender: the negatieve uitgaven (art. 3.133, 3.137).
8. The revisierente, and the counter-proof that can lower it (AWR art. 30i).

Quotes and amounts in the docstrings are those of 2026, unless another year is named.

Place in the assessment
* `uitgavenVoorInkomensvoorzieningen` is subtracted in box 1 and the negatieve uitgaven are added
  (art. 3.1 lid 2 i and f), each for the person who paid: partners cannot share them (art. 2.17
  lid 5), and the correction of art. 2.10 lid 2 does not apply.
* The revisierente is due on top of the income tax, as a separate amount (AWR art. 30j).

Left out
* Facts, which are inputs: whether a product is a qualifying lijfrente (art. 3.125 to 3.126a),
  market values, the pension figures, the degree of disability, whether someone is below the age
  limit.
* Premiums paid before 2001. They follow older rules (Invoeringswet Wet IB 2001, hoofdstuk 2,
  art. I, onderdeel O); `nietAfgetrokkenInAanmerking` counts them in full, as the Belastingdienst
  does.
* Refunds of premiums (art. 3.132): the amount itself is a negatieve uitgave, without revisierente.
* Premiums paid after the death of an entrepreneur (art. 3.131) and a lijfrente bought from the
  successor (art. 3.126 lid 1 a 2°).
* Emigration (art. 3.130 lid 3, 3.136, and 3.106 lid 1, which only matters then), beroepspensioen
  (art. 3.135) and te conserveren inkomen.
* The approval that leaves balances of at most € 1.000 without revisierente (Stcrt. 2026, 14092).
* The exemptions of art. 3.104.

Open legal questions (the docstring named gives the choice made)
* Someone who turns AOW age + 5 exactly on 1 January (`jaarruimte`).
* Whether the reserveringsruimte has an age limit (`reserveringsruimte`).
* Staking profit and the income cap in the year after a staking (`inkomenNaStakingskeuze`).
* Whether the return on the excess counts when a pension is improved afterwards
  (`negatieveUitgavenBijPensioenverbetering`).
* A year with income below the franchise in the disability limit (`grensAfkoopArbeidsongeschikt`).
* The ten years of the counter-proof when the contract was made on 1 January
  (`revisierenteMetTegenbewijs`).

Rounding: the law has none here, except for interest (`tegenbewijs`). The Belastingdienst's tool
rounds every step to whole euros in the taxpayer's favour, so it prints 35.589 where the law gives
35.588,40.
-/

namespace NlTax.Inkomensvoorzieningen

open NlTax

/-! ## 1. The figures -/

/-! ### The jaarruimte, per year -/

/-- The figures of art. 3.127 and 5.16 lid 4 for one year. -/
@[artikel "Wet IB 2001" "3.127 lid 1, 3 en 4, 5.16 lid 4"]
structure Ruimteparameters where
  /-- The percentage of the premiegrondslag (lid 1; 2026: 30%). -/
  percentage : ℚ
  /-- The most income that counts (lid 3, first amount; 2026: 137.800). -/
  maximumInkomen : Euro
  /-- The franchise (lid 3, last amount; 2026: 19.172). It is never reduced for part of a year. -/
  franchise : Euro
  /-- How many times the yearly pension growth («factor A») counts (lid 4 as it read until 2023). -/
  factorPensioenaangroei : ℚ
  /-- The nettofactor: 100% minus the top rate of box 1 (art. 5.16 lid 4). -/
  nettofactor : ℚ

attribute [artikel "Wet IB 2001" "3.127 lid 1"] Ruimteparameters.percentage
attribute [artikel "Wet IB 2001" "3.127 lid 3"]
  Ruimteparameters.maximumInkomen Ruimteparameters.franchise
attribute [artikel "Wet IB 2001" "3.127 lid 4 (tekst per 2023-12-31), 10a.25 lid 1"]
  Ruimteparameters.factorPensioenaangroei
attribute [artikel "Wet IB 2001" "5.16 lid 4"] Ruimteparameters.nettofactor

/-- 2026. Lid 1: «ten hoogste 30% van de premiegrondslag». Lid 3: «waarvan ten hoogste € 137.800 in
aanmerking wordt genomen, verminderd met een bedrag van € 19.172». For old schemes art. 10a.25 lid 1
keeps art. 3.127 lid 4 as it read on 31 December 2023: «6,27 keer». Art. 5.16 lid 4: «De nettofactor
bedraagt (100% – T), waarbij T gelijk is aan het in de laatste kolom van de in artikel 2.10, eerste
lid, opgenomen tabel als derde vermelde percentage.» -/
@[artikel "Wet IB 2001" "3.127 lid 1 en 3, 10a.25 lid 1, 5.16 lid 4 (tekst per 2026-01-01)"]
def ruimte2026 : Ruimteparameters where
  percentage := pct 30
  maximumInkomen := 137800
  franchise := 19172
  factorPensioenaangroei := 6.27
  nettofactor := 1 - Box1.tarief2026.percentageDerdeSchijf

/-- 2025. Lid 1: 30%. Lid 3: «ten hoogste € 137.800» and «een bedrag van € 18.475». -/
@[artikel "Wet IB 2001" "3.127 lid 1 en 3, 10a.25 lid 1, 5.16 lid 4 (tekst per 2025-01-01)"]
def ruimte2025 : Ruimteparameters where
  percentage := pct 30
  maximumInkomen := 137800
  franchise := 18475
  factorPensioenaangroei := 6.27
  nettofactor := 1 - Box1.tarief2025.percentageDerdeSchijf

/-- 2027. The franchise: «In het derde lid wordt ‘€ 19.172’ vervangen door ‘€ 19.892’» (Stcrt. 2026,
43889, art. I onderdeel P). The maximum income stays € 137.800: art. 10.2b lid 1 does not apply
«bij het begin van de kalenderjaren 2027 tot en met 2032» (Stb. 2026, 484, art. LVII). -/
@[artikel "Wet IB 2001" "3.127 lid 1 en 3, 10a.25 lid 1, 5.16 lid 4 (tekst per 2027-01-01)"]
def ruimte2027 : Ruimteparameters where
  percentage := pct 30
  maximumInkomen := 137800
  franchise := 19892
  factorPensioenaangroei := 6.27
  nettofactor := 1 - Box1.tarief2027.percentageDerdeSchijf

/-! The years 2016 to 2024, from the text of art. 3.127 in force in each year. Unused ruimte of an
old year keeps the figures of that year. The columns are those of `Ruimteparameters`: percentage,
maximum income, franchise, factor for the pension growth, nettofactor (the one in the
Belastingdienst's lijfrente tool).

Two other rules differed then. The age limit was the AOW age itself up to 2022, and five years more
since 2023. A dotation to the oudedagsreserve also counted (`verminderingOudedagsreserve`). -/

/-- The figures of 2016. -/
@[artikel "Wet IB 2001" "3.127 lid 1, 3 en 4 (tekst 2016)"]
def ruimte2016 : Ruimteparameters := ⟨pct 13.8, 101519, 11996, 6.5, pct 48⟩

/-- The figures of 2017. -/
@[artikel "Wet IB 2001" "3.127 lid 1, 3 en 4 (tekst 2017)"]
def ruimte2017 : Ruimteparameters := ⟨pct 13.8, 103317, 12032, 6.5, pct 48⟩

/-- The figures of 2018. -/
@[artikel "Wet IB 2001" "3.127 lid 1, 3 en 4 (tekst 2018)"]
def ruimte2018 : Ruimteparameters := ⟨pct 13.3, 105075, 12129, 6.27, pct 48.05⟩

/-- The figures of 2019. -/
@[artikel "Wet IB 2001" "3.127 lid 1, 3 en 4 (tekst 2019)"]
def ruimte2019 : Ruimteparameters := ⟨pct 13.3, 107593, 12275, 6.27, pct 48.25⟩

/-- The figures of 2020. -/
@[artikel "Wet IB 2001" "3.127 lid 1, 3 en 4 (tekst 2020)"]
def ruimte2020 : Ruimteparameters := ⟨pct 13.3, 110111, 12472, 6.27, pct 50.5⟩

/-- The figures of 2021. -/
@[artikel "Wet IB 2001" "3.127 lid 1, 3 en 4 (tekst 2021)"]
def ruimte2021 : Ruimteparameters := ⟨pct 13.3, 112189, 12672, 6.27, pct 50.5⟩

/-- The figures of 2022. -/
@[artikel "Wet IB 2001" "3.127 lid 1, 3 en 4 (tekst 2022)"]
def ruimte2022 : Ruimteparameters := ⟨pct 13.3, 114866, 12837, 6.27, pct 50.5⟩

/-- The figures of 2023. The Wet toekomst pensioenen (Stb. 2023, 216) raised 13,3% to 30% for the
whole year. -/
@[artikel "Wet IB 2001" "3.127 lid 1, 3 en 4 (tekst per 2023-12-31)"]
def ruimte2023 : Ruimteparameters := ⟨pct 30, 128810, 13646, 6.27, pct 50.5⟩

/-- The figures of 2024. -/
@[artikel "Wet IB 2001" "3.127 lid 1 en 3, 10a.25 lid 1 (tekst per 2024-01-01)"]
def ruimte2024 : Ruimteparameters := ⟨pct 30, 137800, 17545, 6.27, pct 50.5⟩

/-! ### The other limits -/

/-- The figures of this module that change from year to year. -/
@[artikel "Wet IB 2001" "3.127 lid 2, 3.129 lid 2, 3.133 lid 2 d en lid 9 c"]
structure Parameters where
  /-- The jaarruimte figures of the year itself. -/
  ruimte : Ruimteparameters
  /-- The jaarruimte figures of the year before (only for art. 3.133 lid 9 c). -/
  ruimteVorigJaar : Ruimteparameters
  /-- The most that can be deducted from the reserveringsruimte in one year (2026: 42.753). -/
  maximumReserveringsruimte : Euro
  /-- The highest maximum of the stakingslijfrente, art. 3.129 lid 2 a (2026: 574.867). -/
  maximumStakingA : Euro
  /-- The middle one, art. 3.129 lid 2 b (2026: 287.445). -/
  maximumStakingB : Euro
  /-- The lowest one, art. 3.129 lid 2 c (2026: 143.732). -/
  maximumStakingC : Euro
  /-- The limit for surrendering a small lijfrente without revisierente (2026: 5.513). -/
  grensKleineAfkoop : Euro
  /-- The fixed limit for a surrender at long-term disability (2026: 51.440). -/
  grensArbeidsongeschikt : Euro

attribute [artikel "Wet IB 2001" "3.127"] Parameters.ruimte Parameters.ruimteVorigJaar
attribute [artikel "Wet IB 2001" "3.127 lid 2"] Parameters.maximumReserveringsruimte
attribute [artikel "Wet IB 2001" "3.129 lid 2"]
  Parameters.maximumStakingA Parameters.maximumStakingB Parameters.maximumStakingC
attribute [artikel "Wet IB 2001" "3.133 lid 2 d, 3.126a lid 5"] Parameters.grensKleineAfkoop
attribute [artikel "Wet IB 2001" "3.133 lid 9 c"] Parameters.grensArbeidsongeschikt

/-- The 2026 figures, in force on 1 January 2026 (Stcrt. 2025, 40487).

Art. 3.127 lid 2: «ten hoogste € 42.753». Art. 3.129 lid 2: «a. € 574.867», «b. € 287.445», «c.
€ 143.732». Art. 3.133 lid 2 d: «niet meer bedraagt dan € 5.513»; lid 9 c: «niet meer bedraagt dan
€ 51.440». -/
@[artikel "Wet IB 2001"
  "3.127 lid 2, 3.129 lid 2, 3.133 lid 2 d en lid 9 c (tekst per 2026-01-01)"]
def p2026 : Parameters where
  ruimte := ruimte2026
  ruimteVorigJaar := ruimte2025
  maximumReserveringsruimte := 42753
  maximumStakingA := 574867
  maximumStakingB := 287445
  maximumStakingC := 143732
  grensKleineAfkoop := 5513
  grensArbeidsongeschikt := 51440

/-- The 2025 figures, all law (text in force on 1 January 2025).

Art. 3.127 lid 2: «ten hoogste € 42.108». Art. 3.129 lid 2: «€ 566.197», «€ 283.110», «€ 141.564».
Art. 3.133 lid 2 d: «niet meer bedraagt dan € 5.429»; lid 9 c: «niet meer bedraagt dan € 50.664». -/
@[artikel "Wet IB 2001"
  "3.127 lid 2, 3.129 lid 2, 3.133 lid 2 d en lid 9 c (tekst per 2025-01-01)"]
def p2025 : Parameters where
  ruimte := ruimte2025
  ruimteVorigJaar := ruimte2024
  maximumReserveringsruimte := 42108
  maximumStakingA := 566197
  maximumStakingB := 283110
  maximumStakingC := 141564
  grensKleineAfkoop := 5429
  grensArbeidsongeschikt := 50664

/-- The 2027 figures, in force on 1 January 2027 (Stcrt. 2026, 43889, art. I onderdelen P, Q en R).

Art. 3.127 lid 2: «wordt ‘€ 42.753’ vervangen door ‘€ 43.418’». Art. 3.129 lid 2: «‘€ 583.806’»,
«‘€ 291.915’» and «‘€ 145.967’». Art. 3.133 lid 2 d: «wordt ‘€ 5.513’ vervangen door ‘€ 5.599’»; lid
9 c: «wordt ‘€ 51.440’ vervangen door ‘€ 52.240’». -/
@[artikel "Wet IB 2001"
  "3.127 lid 2, 3.129 lid 2, 3.133 lid 2 d en lid 9 c (tekst per 2027-01-01)"]
def p2027 : Parameters where
  ruimte := ruimte2027
  ruimteVorigJaar := ruimte2026
  maximumReserveringsruimte := 43418
  maximumStakingA := 583806
  maximumStakingB := 291915
  maximumStakingC := 145967
  grensKleineAfkoop := 5599
  grensArbeidsongeschikt := 52240

/-! ## 2. The jaarruimte (art. 3.127 lid 1, 3 and 4, 10a.25) -/

/-- The four kinds of income of the PREVIOUS year that count for the jaarruimte.

Art. 3.127 lid 3: «De premiegrondslag bestaat uit het gezamenlijke bedrag in het voorafgaande
kalenderjaar van: a. de winst uit onderneming vóór de ondernemersaftrek; b. het belastbare loon; c.
het belastbare resultaat uit overige werkzaamheden; d. de belastbare periodieke uitkeringen en
verstrekkingen;» Own home, box 2 and box 3 do not count. -/
@[artikel "Wet IB 2001" "3.127 lid 3"]
structure Inkomsten where
  /-- Winst before the ondernemersaftrek and the MKB-winstvrijstelling, and before any release of an
  old oudedagsreserve (art. 10a.29 lid 10); for the premiegrondslag of 2024 and earlier also before
  a dotation to it. A loss is negative. -/
  winst : Euro := 0
  /-- Belastbaar loon. -/
  loon : Euro := 0
  /-- Belastbaar resultaat uit overige werkzaamheden. -/
  resultaat : Euro := 0
  /-- Belastbare periodieke uitkeringen en verstrekkingen. -/
  periodiekeUitkeringen : Euro := 0

attribute [artikel "Wet IB 2001" "3.127 lid 3 a, 10a.29 lid 10"] Inkomsten.winst
attribute [artikel "Wet IB 2001" "3.127 lid 3 b"] Inkomsten.loon
attribute [artikel "Wet IB 2001" "3.127 lid 3 c"] Inkomsten.resultaat
attribute [artikel "Wet IB 2001" "3.127 lid 3 d"] Inkomsten.periodiekeUitkeringen

/-- «het gezamenlijke bedrag»: the sum, so a loss lowers it. -/
@[artikel "Wet IB 2001" "3.127 lid 3"]
def Inkomsten.totaal (i : Inkomsten) : Euro :=
  i.winst + i.loon + i.resultaat + i.periodiekeUitkeringen

/-- The premiegrondslag: last year's income up to the maximum, minus the franchise.

Art. 3.127 lid 3: «[...] van de belastingplichtige waarvan ten hoogste € 137.800 in aanmerking wordt
genomen, verminderd met een bedrag van € 19.172.» First the maximum, then the franchise.
Model choice: not below nil. The article does not say so, but the official tool does it. -/
@[artikel "Wet IB 2001" "3.127 lid 3",
  modelkeuze "premiegrondslag niet onder nihil, zoals het hulpmiddel van de Belastingdienst"]
def premiegrondslag (r : Ruimteparameters) (inkomen : Euro) : Euro :=
  verminderdTotNihil (min inkomen r.maximumInkomen) r.franchise

/-- Last year's income for someone who stopped his business last year and already used that year's
figures then: the stakingswinst comes off.

Art. 3.127 lid 5: an entrepreneur who stops may use the income and pension figures «van het
kalenderjaar zelf» instead of those of the year before (pass them to `jaarruimte`). «Alsdan wordt
voor de toepassing van het eerste lid in het volgende kalenderjaar de premiegrondslag verminderd met
de daarin begrepen stakingswinst.» Until Stb. 2026, 376, art. I onderdeel C, it said «het eerste en
tweede lid»; the change works back to 1 January 2023 and moves no amount.
Model choice: the stakingswinst comes off the income, so before the maximum, as the notes to the
2014 tax form say. Above the maximum the order matters (`stakingswinst_voor_of_na_maximum`). -/
@[artikel "Wet IB 2001" "3.127 lid 5",
  modelkeuze "stakingswinst gaat af vóór het maximum, zoals de toelichting bij de aangifte 2014"]
def inkomenNaStakingskeuze (inkomen stakingswinst : Euro) : Euro := inkomen - stakingswinst

/-- The jaarruimte, what someone with a pension shortfall can deduct this year: 30% of the
premiegrondslag minus the reduction for pension build-up.

Art. 3.127 lid 1: «Indien de belastingplichtige bij de aanvang van het kalenderjaar nog niet de
leeftijd heeft bereikt die vijf jaar hoger is dan de pensioengerechtigde leeftijd, [...] kan hij,
vanwege een pensioentekort in het voorafgaande kalenderjaar, premies voor lijfrenten [...] in
aanmerking nemen tot een gezamenlijk bedrag van ten hoogste 30% van de premiegrondslag, waarbij op
de uitkomst van deze berekening nog in aftrek komt de volgens het vierde lid bepaalde vermindering
in verband met de opbouw van pensioenaanspraken.»
`onderLeeftijdsgrens` is the age condition, `inkomen` last year's `Inkomsten.totaal`, `vermindering`
is `verminderingPensioenopbouw`.
Model choice: the age condition is a fact for the caller. Someone born on 1 September 1954 turns AOW
age + 5 exactly on 1 January 2026; read strictly he is too late, the official tool says yes. -/
@[artikel "Wet IB 2001" "3.127 lid 1",
  modelkeuze "leeftijdsvoorwaarde als feit; wie op 1 januari verjaart, hangt af van de lezing"]
def jaarruimte (r : Ruimteparameters) (onderLeeftijdsgrens : Bool) (inkomen vermindering : Euro) :
    Euro :=
  if onderLeeftijdsgrens then
    verminderdTotNihil (r.percentage * premiegrondslag r inkomen) vermindering
  else 0

/-! ### The reduction for pension build-up (art. 3.127 lid 4, 10a.25) -/

/-- The highest pension premium per year of service, as a percentage of the pensioengrondslag.

Wet LB 1964 art. 18a lid 1: «De premie per dienstjaar voor een ouderdomspensioen en een
partnerpensioen bij overlijden op of na pensioendatum bedraagt ten hoogste 30% van de
pensioengrondslag.» The same since 1 July 2023. -/
@[artikel "Wet LB 1964" "18a lid 1"]
def premiepercentagePensioen : ℚ := pct 30

/-- The highest premium percentage by age, for schemes that keep an age-dependent premium.

Wet LB 1964 art. 38r lid 1, for example: «45 jaar of ouder, doch jonger dan 50 jaar is | 28,6%».
`leeftijd` is the age at the end of the calendar year («bij het einde van het kalenderjaar»). The
table starts at 15. -/
@[artikel "Wet LB 1964" "38r lid 1"]
def maximumpercentagePremie (leeftijd : ℕ) : ℚ :=
  if leeftijd < 20 then pct 19.0
  else if leeftijd < 25 then pct 19.8
  else if leeftijd < 30 then pct 21.0
  else if leeftijd < 35 then pct 22.6
  else if leeftijd < 40 then pct 24.4
  else if leeftijd < 45 then pct 26.4
  else if leeftijd < 50 then pct 28.6
  else if leeftijd < 55 then pct 31.0
  else if leeftijd < 60 then pct 33.8
  else if leeftijd < 65 then pct 37.0
  else pct 40.0

/-- One pension scheme, with its figures of the PREVIOUS year. Which kind it is, is a fact. -/
@[artikel "Wet IB 2001" "3.127 lid 4, 10a.25 lid 1 en 2"]
inductive Pensioenregeling where
  /-- A new scheme with one premium percentage for all ages (art. 3.127 lid 4): the premium paid in
  for ouderdomspensioen and partnerpensioen after the pension date, without catch-up premiums. -/
  | vlakkePremie (premie : Euro)
  /-- A scheme not yet converted (art. 10a.25 lid 1): the growth of the yearly pension, which the
  pension fund prints as «factor A». -/
  | oudeRegeling (aangroei : Euro)
  /-- A converted scheme that keeps an age-dependent premium (art. 10a.25 lid 2): the age at the end
  of that year, the pensioengrondslag and the premium paid in. -/
  | leeftijdsafhankelijkePremie (leeftijd : ℕ) (pensioengrondslag premie : Euro)

/-- The reduction for one scheme, without nettopensioen.

Flat premium, art. 3.127 lid 4: «het gezamenlijke bedrag van de in het voorafgaande kalenderjaar in
pensioenregelingen van de belastingplichtige ingelegde premies». Old scheme, the same lid as it read
on 31 December 2023: «6,27 keer de aan het voorafgaande kalenderjaar toe te rekenen aangroei van het
bedrag van de jaarlijkse uitkeringen». Age-dependent premium, art. 10a.25 lid 2: «A = ((1 – (X-Y) /
X) * B) + Z», with B 30% of the pensioengrondslag, X the maximum for the age and Y the premium paid.
That is the share of the age maximum that was used, times 30% of the pensioengrondslag
(`volledige_leeftijdspremie`). With a pensioengrondslag of nil the result is nil. -/
@[artikel "Wet IB 2001" "3.127 lid 4, 10a.25 lid 1 en 2"]
def verminderingRegeling (r : Ruimteparameters) : Pensioenregeling → Euro
  | .vlakkePremie premie => premie
  | .oudeRegeling aangroei => r.factorPensioenaangroei * aangroei
  | .leeftijdsafhankelijkePremie leeftijd pensioengrondslag premie =>
    let X := maximumpercentagePremie leeftijd * pensioengrondslag
    let B := premiepercentagePensioen * pensioengrondslag
    (1 - (X - premie) / X) * B

/-- The whole reduction: all schemes together, plus the nettopensioen premiums grossed up.

Art. 3.127 lid 4: «[...] vermeerderd met het gezamenlijke bedrag van de door de belastingplichtige
in het voorafgaande kalenderjaar voor een nettopensioen als bedoeld in artikel 5.17 betaalde of
verrekende premies, gedeeld door de nettofactor, bedoeld in artikel 5.16, vierde lid.» The
nettofactor is that of the tax year, not of the year before (KG:070:2023:6). -/
@[artikel "Wet IB 2001" "3.127 lid 4, 10a.25"]
def verminderingPensioenopbouw (r : Ruimteparameters) (regelingen : List Pensioenregeling)
    (premieNettopensioen : Euro) : Euro :=
  (regelingen.map (verminderingRegeling r)).sum + premieNettopensioen / r.nettofactor

/-- The extra reduction for a dotation to the oudedagsreserve, only for the jaarruimte of 2016 to
2024. Add it to `vermindering`.

Art. 10a.29 lid 11: «[...] wordt voor de jaren 2023 en 2024 de uitkomst van de berekening, bedoeld
in dat lid, ook verminderd met het bedrag waarmee de toevoeging aan de oudedagsreserve in het
voorafgaande kalenderjaar overtreft de afneming van die reserve bij het einde van dat kalenderjaar».
Before 2023 art. 3.127 lid 4 b said the same. -/
@[artikel "Wet IB 2001" "10a.29 lid 11, 3.127 lid 4 b (tekst tot 2023)"]
def verminderingOudedagsreserve (toevoeging afneming : Euro) : Euro :=
  voorZoverMeerDan toevoeging afneming

/-! ## 3. The reserveringsruimte (art. 3.127 lid 2) -/

/-- Amounts with their calendar year, oldest year first: unused jaarruimte, or premiums. -/
@[modelkeuze "lijst van bedragen met hun kalenderjaar, oudste jaar eerst"]
abbrev BedragPerJaar := List (ℕ × Euro)

/-- The sum over the years. -/
@[modelkeuze "hulpfunctie: som van de bedragen"]
def som (l : BedragPerJaar) : Euro := (l.map Prod.snd).sum

/-- The unused jaarruimte that still counts in `jaar`: «de aan het kalenderjaar voorafgaande periode
van tien jaar», so 2016 to 2025 for 2026. -/
@[artikel "Wet IB 2001" "3.127 lid 2"]
def binnenTienJaar (jaar : ℕ) (onbenut : BedragPerJaar) : BedragPerJaar :=
  onbenut.filter fun (ruimtejaar, _) => ruimtejaar < jaar ∧ jaar ≤ ruimtejaar + 10

/-- The reserveringsruimte of `jaar`: the unused jaarruimte of the ten years before, up to the
maximum.

Art. 3.127 lid 2: «Indien de belastingplichtige in de aan het kalenderjaar voorafgaande periode van
tien jaar minder premies voor lijfrenten in aanmerking heeft genomen dan mogelijk was op grond van
het eerste lid kan hij, op bij zijn aangifte gedaan verzoek, het niet aangewende bedrag, voor zover
dit niet in een eerder jaar op grond van dit lid in aanmerking is genomen, [...] in het kalenderjaar
alsnog in aanmerking nemen. Het alsnog in aanmerking te nemen bedrag bedraagt ten hoogste € 42.753.»
`onbenut` holds what is left per year (`onbenutVolgendJaar`).
Model choice: no age condition. Lid 2 has none and the official tool applies none; a webinar answer
of the Belastingdienst says the opposite. -/
@[artikel "Wet IB 2001" "3.127 lid 2",
  modelkeuze "geen leeftijdsgrens: lid 2 noemt er geen; een webinarantwoord zegt iets anders"]
def reserveringsruimte (p : Parameters) (jaar : ℕ) (onbenut : BedragPerJaar) : Euro :=
  min p.maximumReserveringsruimte (som (binnenTienJaar jaar onbenut))

/-- What is left per year after `gebruikt` is taken out, oldest year first.

Art. 3.127 lid 2: «te beginnen met het in het oudste jaar niet aangewende bedrag». -/
@[artikel "Wet IB 2001" "3.127 lid 2"]
def gebruikOudsteEerst : Euro → BedragPerJaar → BedragPerJaar
  | _, [] => []
  | gebruikt, (jaar, bedrag) :: rest =>
    (jaar, bedrag - min gebruikt bedrag) :: gebruikOudsteEerst (gebruikt - min gebruikt bedrag) rest

/-! ### Using the jaarruimte and the reserveringsruimte -/

/-- The ordinary lijfrente premiums that can be deducted: what was paid, up to both together.

Premium above it is never deductible, also not later; it only counts in the saldomethode. Deducting
is optional, so `premie` is what the taxpayer claims. -/
@[artikel "Wet IB 2001" "3.124 lid 1 a, 3.127 lid 1 en 2"]
def aftrekbareLijfrentepremie (premie jaarruimte reserveringsruimte : Euro) : Euro :=
  min premie (jaarruimte + reserveringsruimte)

/-- The part taken from the reserveringsruimte when that goes first.

The law leaves the order between the two to the taxpayer (lid 2: «op bij zijn aangifte gedaan
verzoek»). The Belastingdienst advises: «Gebruik dan eerst uw reserveringsruimte.» That keeps the
most for later (`reserveringsruimte_eerst`). -/
@[modelkeuze "eerst de reserveringsruimte: advies van de Belastingdienst, geen wettelijke volgorde"]
def uitReserveringsruimte (premie reserveringsruimte : Euro) : Euro := min premie reserveringsruimte

/-- The jaarruimte of this year that stays unused: `aftrek` is the premium deducted, `uitReserve`
the part of it taken from the reserveringsruimte. -/
@[artikel "Wet IB 2001" "3.127 lid 2"]
def onbenutteJaarruimte (jaarruimte aftrek uitReserve : Euro) : Euro :=
  verminderdTotNihil jaarruimte (aftrek - uitReserve)

/-- The unused jaarruimte per year to carry to the next year. -/
@[artikel "Wet IB 2001" "3.127 lid 2"]
def onbenutVolgendJaar (jaar : ℕ) (onbenut : BedragPerJaar) (uitReserve onbenutDitJaar : Euro) :
    BedragPerJaar :=
  gebruikOudsteEerst uitReserve (binnenTienJaar jaar onbenut) ++ [(jaar, onbenutDitJaar)]

/-! ## 4. Entrepreneurs who stop (art. 3.129) and the old oudedagsreserve (art. 10a.29) -/

/-- The facts that decide which maximum of art. 3.129 lid 2 applies. Ages are in whole months at the
moment of staking. -/
@[artikel "Wet IB 2001" "3.129 lid 2"]
structure Staking where
  /-- The age of the entrepreneur, in months. -/
  leeftijd : ℕ
  /-- The AOW age that applies at that moment, in months (2026: 67 years, 804 months). -/
  aowLeeftijd : ℕ
  /-- At least 45% disabled (lid 5), and the payments start within six months (lid 2 a 2°). -/
  arbeidsongeschikt : Bool := false
  /-- The business stops because the entrepreneur dies (lid 2 a 3°). -/
  overlijden : Bool := false
  /-- The payments start at once (lid 2 b 2°). -/
  dadelijkIngaand : Bool := false

attribute [artikel "Wet IB 2001" "3.129 lid 2 a 1° en b 1°"] Staking.leeftijd Staking.aowLeeftijd
attribute [artikel "Wet IB 2001" "3.129 lid 2 a 2° en lid 5"] Staking.arbeidsongeschikt
attribute [artikel "Wet IB 2001" "3.129 lid 2 a 3°"] Staking.overlijden
attribute [artikel "Wet IB 2001" "3.129 lid 2 b 2°"] Staking.dadelijkIngaand

/-- The maximum of the stakingslijfrente before the subtraction of earlier provisions.

Art. 3.129 lid 2: «a. € 574.867 in de gevallen waarin: 1°. de ondernemer ten tijde van het staken
een leeftijd heeft bereikt die ten hoogste vijf jaar lager is dan de ten tijde van het staken
geldende pensioengerechtigde leeftijd [...]; b. € 287.445 in de gevallen – andere dan die van
onderdeel a – waarin: 1°. de ondernemer ten tijde van het staken een leeftijd heeft bereikt die ten
hoogste vijftien jaar lager is [...], of 2°. de aan de ondernemer toekomende termijnen van
lijfrenten dadelijk ingaan; c. € 143.732 in de overige gevallen.» With an AOW age of 67 the ages are
62 and 52. -/
@[artikel "Wet IB 2001" "3.129 lid 2"]
def maximumStakingslijfrente (p : Parameters) (s : Staking) : Euro :=
  if s.aowLeeftijd ≤ s.leeftijd + 5 * 12 ∨ s.arbeidsongeschikt ∨ s.overlijden then p.maximumStakingA
  else if s.aowLeeftijd ≤ s.leeftijd + 15 * 12 ∨ s.dadelijkIngaand then p.maximumStakingB
  else p.maximumStakingC

/-- The provisions the entrepreneur already has at the staking.

Art. 3.129 lid 3: «Het bedrag aan reeds opgebouwde voorzieningen is de som van: a. de waarde in het
economische verkeer ten tijde van het staken van de in artikel 3.13, eerste lid, onderdelen b en c,
bedoelde aanspraken; b. de bedragen die op grond van artikel 3.127, eerste en tweede lid, in de
voorafgaande kalenderjaren in aanmerking zijn genomen; c. de bedragen die reeds eerder volgens het
eerste lid in aanmerking zijn genomen.» Art. 10a.29 lid 13 adds the oudedagsreserve. -/
@[artikel "Wet IB 2001" "3.129 lid 3, 10a.29 lid 13"]
structure Voorzieningen where
  /-- The market value of the claims of lid 3 a (compulsory pension schemes and the like). -/
  aanspraken : Euro := 0
  /-- Deducted in earlier years from the jaarruimte and reserveringsruimte. -/
  eerderJaarruimteEnReserve : Euro := 0
  /-- Deducted earlier as stakingslijfrente. -/
  eerderStaking : Euro := 0
  /-- The oudedagsreserve at the start of the year, plus what was converted in earlier years. -/
  oudedagsreserve : Euro := 0

attribute [artikel "Wet IB 2001" "3.129 lid 3 a"] Voorzieningen.aanspraken
attribute [artikel "Wet IB 2001" "3.129 lid 3 b"] Voorzieningen.eerderJaarruimteEnReserve
attribute [artikel "Wet IB 2001" "3.129 lid 3 c"] Voorzieningen.eerderStaking
attribute [artikel "Wet IB 2001" "10a.29 lid 13"] Voorzieningen.oudedagsreserve

/-- «de som van» the provisions. -/
@[artikel "Wet IB 2001" "3.129 lid 3, 10a.29 lid 13"]
def Voorzieningen.totaal (v : Voorzieningen) : Euro :=
  v.aanspraken + v.eerderJaarruimteEnReserve + v.eerderStaking + v.oudedagsreserve

/-- The most an entrepreneur who stops can deduct for turning the staking profit into a lijfrente.

Art. 3.129 lid 1: «[...] tot een gezamenlijk bedrag van ten hoogste het bedrag van de winst behaald
met of bij die staking, maar tot niet meer dan het in het tweede lid aangegeven maximum verminderd
met het in het derde lid bedoelde bedrag aan reeds opgebouwde voorzieningen.»
The provisions come off the maximum, not off the profit. «Fiscale informatie 2026» par. 15.2.3 takes
them off the profit, which can allow far more than the law
(`NlTax.Theorems.Inkomensvoorzieningen.staking_lezing_fiscale_informatie`). -/
@[artikel "Wet IB 2001" "3.129 lid 1"]
def ruimteStakingslijfrente (p : Parameters) (s : Staking) (stakingswinst voorzieningen : Euro) :
    Euro :=
  max 0 (min stakingswinst (maximumStakingslijfrente p s - voorzieningen))

/-- The release of an oudedagsreserve that existed at the end of 2022, for a lijfrente. No new
amounts have gone into this reserve since 2023.

Old art. 3.70 lid 1 a, kept by art. 10a.29 lid 1: «een door de belastingplichtige te kiezen bedrag,
maar met ten hoogste het bedrag van de premies voor lijfrenten die in het kalenderjaar als uitgaven
voor inkomensvoorzieningen in aanmerking worden genomen». Art. 10a.29 lid 12 allows a deduction «van
ten hoogste het bedrag van de afneming in het kalenderjaar van die reserve».
The same amount is added to the profit (old art. 3.70 lid 2) and can be deducted. -/
@[artikel "Wet IB 2001" "10a.29 lid 1 en 12, 3.70 lid 1 a (tekst per 2022-12-31)"]
def afnemingOudedagsreserve (gekozen reserve premie : Euro) : Euro :=
  min gekozen (min reserve premie)

/-! ## 5. The deduction as a whole (art. 3.124, 3.130) -/

/-- The premiums of one year, each euro in one place only. What goes where is the taxpayer's
statement in the return.

Art. 3.124 lid 1: «Uitgaven voor inkomensvoorzieningen zijn de op de belastingplichtige drukkende:
a. premies voor lijfrenten [...] die dienen ter compensatie van een pensioentekort tot de in de
artikelen 3.127 en 3.129 genoemde bedragen; b. premies voor lijfrenten [...] waarvan de termijnen
toekomen aan een meerderjarig invalide kind of kleinkind [...]; c. premies voor aanspraken op
periodieke uitkeringen en verstrekkingen ter zake van invaliditeit, ziekte of ongeval, waarvan de
uitkeringen toekomen aan de belastingplichtige en d. bijdragen ingevolge artikel 66a, derde lid,
Algemene nabestaandenwet.» -/
@[artikel "Wet IB 2001" "3.124 lid 1, 10a.29 lid 8"]
structure Premies where
  /-- Ordinary lijfrente premiums, within the jaarruimte and reserveringsruimte. -/
  lijfrente : Euro := 0
  /-- Premiums that turn staking profit into a lijfrente (art. 3.129). -/
  lijfrenteStaking : Euro := 0
  /-- Premiums that turn the old oudedagsreserve into a lijfrente (art. 10a.29 lid 12). -/
  lijfrenteOudedagsreserve : Euro := 0
  /-- Lijfrente for an adult disabled child or grandchild: no maximum. -/
  lijfrenteInvalideKind : Euro := 0
  /-- Disability insurance (arbeidsongeschiktheidsverzekering): no maximum. -/
  arbeidsongeschiktheid : Euro := 0
  /-- Contributions under art. 66a lid 3 Anw: no maximum. -/
  nabestaandenwet : Euro := 0

attribute [artikel "Wet IB 2001" "3.124 lid 1 a, 3.127"] Premies.lijfrente
attribute [artikel "Wet IB 2001" "3.124 lid 1 a, 3.129"] Premies.lijfrenteStaking
attribute [artikel "Wet IB 2001" "10a.29 lid 8 en 12"] Premies.lijfrenteOudedagsreserve
attribute [artikel "Wet IB 2001" "3.124 lid 1 b"] Premies.lijfrenteInvalideKind
attribute [artikel "Wet IB 2001" "3.124 lid 1 c"] Premies.arbeidsongeschiktheid
attribute [artikel "Wet IB 2001" "3.124 lid 1 d"] Premies.nabestaandenwet

/-- The uitgaven voor inkomensvoorzieningen of a year (see `Premies` for art. 3.124 lid 1).

`ruimteStaking` is `ruimteStakingslijfrente`, `afneming` is `afnemingOudedagsreserve`. There is no
floor at nil in box 1: the deduction can make a loss (art. 3.148). -/
@[artikel "Wet IB 2001" "3.124 lid 1, 3.1 lid 2 i, 10a.29 lid 8"]
def uitgavenVoorInkomensvoorzieningen (q : Premies)
    (jaarruimte reserveringsruimte ruimteStaking afneming : Euro) : Euro :=
  aftrekbareLijfrentepremie q.lijfrente jaarruimte reserveringsruimte
    + min q.lijfrenteStaking ruimteStaking
    + min q.lijfrenteOudedagsreserve afneming
    + q.lijfrenteInvalideKind + q.arbeidsongeschiktheid + q.nabestaandenwet

/-- The year in which a lijfrente premium counts.

Art. 3.130 lid 1: «Premies voor lijfrenten komen voor aftrek in aanmerking op het tijdstip waarop
deze zijn betaald of verrekend, [...]». Lid 2: «Een belastingplichtige kan premies voor lijfrenten
als bedoeld in de artikelen 3.127, vijfde lid, en 3.129 die binnen zes maanden na afloop van het
kalenderjaar door hem zijn betaald of verrekend, naar bij de aangifte gemaakte keuze nog aanmerken
als premies die zijn betaald of verrekend in het kalenderjaar.» Art. 10a.29 lid 14 adds the
conversion of the oudedagsreserve. `stakingOfReserve` says the premium is one of those three and
`keuze` that the taxpayer asks for it. The ordinary jaarruimte and reserveringsruimte have no such
choice. -/
@[artikel "Wet IB 2001" "3.130 lid 1 en 2, 10a.29 lid 14"]
def aftrekjaar (betaaldInJaar betaaldInMaand : ℕ) (stakingOfReserve keuze : Bool) : ℕ :=
  if stakingOfReserve ∧ keuze ∧ betaaldInMaand ≤ 6 then betaaldInJaar - 1 else betaaldInJaar

/-! ## 6. The payments and the saldomethode (art. 3.100, 3.108, 3.107a) -/

/-- The taxed periodic payments of a year, minus their costs.

Art. 3.100 lid 1: «verminderd met de daarop drukkende aftrekbare kosten, bedoeld in artikel 3.108».
Art. 3.108: «De kosten kunnen in mindering worden gebracht voorzover zij in hun totale omvang niet
overtreffen wat gebruikelijk is.» Which payments are taxed, and what is usual, are facts. -/
@[artikel "Wet IB 2001" "3.100 lid 1, 3.108"]
def belastbarePeriodiekeUitkeringen (uitkeringen kosten gebruikelijkeKosten : Euro) : Euro :=
  uitkeringen - min kosten gebruikelijkeKosten

/-- The most per premium year that the saldomethode takes into account, for premiums of 2010 and
later. It is not indexed. -/
@[artikel "Wet IB 2001" "3.107a lid 2"]
def maximumNietAfgetrokken : Euro := 2269

/-- Of the premiums paid in one year and not deducted, the part that can later be paid out untaxed:
at most € 2.269 for a year from 2010 on, everything for an earlier year.

Art. 3.107a lid 2: «Van de in een kalenderjaar betaalde premies en bedragen die niet als uitgave
voor inkomensvoorziening in aanmerking zijn genomen, kan ten hoogste € 2 269 [...] in mindering
worden gebracht, [...]». Art. 10a.6 lid 1: that limit «geldt niet voor hetgeen aan premies en
bedragen is betaald in de kalenderjaren 2001 tot en met 2009.»
The limit is for all contracts of a person together. For a contract made before 14 September 1999 it
holds per contract (Invoeringswet Wet IB 2001, hoofdstuk 2, art. I, onderdeel O, lid 1 d): call this
once per contract. Premiums paid before 2001 follow the rules of that time (the same onderdeel O,
lid 1 a to c), which are not modelled. They count in full here, as the Belastingdienst does for
«2009 of eerder»: «Voor deze premies geldt geen maximumbedrag.» -/
@[artikel "Wet IB 2001" "3.107a lid 2, 10a.6 lid 1",
  modelkeuze "premies van vóór 2001 (oud recht, niet in het model) tellen hier volledig mee"]
def nietAfgetrokkenInAanmerking (premiejaar : ℕ) (nietAfgetrokken : Euro) : Euro :=
  if premiejaar ≤ 2009 then nietAfgetrokken
  else min nietAfgetrokken maximumNietAfgetrokken

/-- The saldo: all premiums that were not deducted, as far as they count. Give one entry per premium
year with all contracts added, because the maximum is for their total. -/
@[artikel "Wet IB 2001" "3.107a"]
def saldoNietAfgetrokken (premies : BedragPerJaar) : Euro :=
  (premies.map fun (premiejaar, bedrag) => nietAfgetrokkenInAanmerking premiejaar bedrag).sum

/-- The taxed part of one payment: what is above the saldo that is left.

Art. 3.107a lid 1: «[...] worden op de termijn of uitkering tot het in het tweede lid aangegeven
maximum in mindering gebracht de betaalde premies en bedragen waarvan aannemelijk is dat die niet
als uitgave voor inkomensvoorziening in aanmerking zijn genomen en voor zover die in mindering te
brengen premies en bedragen niet reeds: a. bij een eerdere termijn of uitkering [...] in mindering
zijn gebracht, of b. bij een afkoop [...] in mindering zijn gebracht.»
So the first payments are untaxed until the saldo is used up; it is not spread over the term. -/
@[artikel "Wet IB 2001" "3.107a lid 1"]
def belasteTermijn (termijn saldo : Euro) : Euro := verminderdTotNihil termijn saldo

/-- The saldo left after one payment. -/
@[artikel "Wet IB 2001" "3.107a lid 1"]
def saldoNaTermijn (saldo termijn : Euro) : Euro := verminderdTotNihil saldo termijn

/-- The taxed part of each payment in a row, starting with `saldo`. -/
@[artikel "Wet IB 2001" "3.107a lid 1"]
def belasteTermijnen : Euro → List Euro → List Euro
  | _, [] => []
  | saldo, termijn :: rest =>
    belasteTermijn termijn saldo :: belasteTermijnen (saldoNaTermijn saldo termijn) rest

/-! ## 7. Negatieve uitgaven (art. 3.133, 3.137) -/

/-- A surrender (afkoop) of a lijfrente, in whole or in part. -/
@[artikel "Wet IB 2001" "3.133 lid 2 d, 3.137"]
structure Afkoop where
  /-- The market value of what is surrendered, just before the surrender. -/
  waarde : Euro
  /-- The saldo of premiums not deducted that is still left (`saldoNietAfgetrokken`). -/
  saldo : Euro := 0
  /-- The value of all the claims at the same provider that have not started to pay: they count as
  one for the small-surrender limit (art. 3.126a lid 5). -/
  waardeBijAanbieder : Euro := waarde
  /-- No payment has fallen due yet and the claim is paid out in one amount. -/
  ineensVoorIngang : Bool := true

attribute [artikel "Wet IB 2001" "3.137 lid 1"] Afkoop.waarde
attribute [artikel "Wet IB 2001" "3.137 lid 2"] Afkoop.saldo
attribute [artikel "Wet IB 2001" "3.133 lid 2 d, 3.126a lid 5"]
  Afkoop.waardeBijAanbieder Afkoop.ineensVoorIngang

/-- A small surrender, which counts as an ordinary payment.

Art. 3.133 lid 2 d: «de aanspraak wordt afgekocht of vervreemd, behoudens ingeval een aanspraak op
lijfrente of periodieke uitkeringen waarvan nog geen termijnen zijn vervallen, in één bedrag wordt
uitgekeerd en de waarde in het economische verkeer van die aanspraak op het onmiddellijk aan het
tijdstip van afkoop voorafgaande tijdstip niet meer bedraagt dan € 5.513; deze uitkering in één
bedrag wordt als een termijn van lijfrente aangemerkt.» The test uses the value before the saldo. -/
@[artikel "Wet IB 2001" "3.133 lid 2 d, 3.126a lid 5"]
abbrev Afkoop.isKlein (p : Parameters) (a : Afkoop) : Prop :=
  a.ineensVoorIngang ∧ a.waardeBijAanbieder ≤ p.grensKleineAfkoop

/-- The part of a surrender that is taxed as an ordinary payment: only for a small one. -/
@[artikel "Wet IB 2001" "3.133 lid 2 d, 3.107a lid 1"]
def Afkoop.termijn (p : Parameters) (a : Afkoop) : Euro :=
  if a.isKlein p then belasteTermijn a.waarde a.saldo else 0

/-- The negatieve uitgaven of a surrender: the market value minus the saldo, or nil for a small one.

Art. 3.137 lid 1: the amount is «gesteld op de waarde in het economische verkeer van die aanspraak
of dat gedeelte op het tijdstip dat onmiddellijk voorafgaat aan dat waarop zich de in die artikelen
bedoelde omstandigheid voordoet.» Lid 2: «[...] ingeval een aanspraak wordt afgekocht, op de in het
eerste lid, eerste volzin, genoemde waarde tot het in artikel 3.107a, tweede lid, aangegeven maximum
in mindering gebracht de betaalde premies en bedragen ter zake waarvan de belastingplichtige
aannemelijk heeft gemaakt dat deze niet als uitgave voor inkomensvoorziening in aanmerking zijn
genomen [...]».
The same holds when payments start too late (the deemed surrender of art. 3.133 lid 3).
Model choice: not below nil; the law does not say. -/
@[artikel "Wet IB 2001" "3.133 lid 1, 2 d en 3, 3.137 lid 1 en 2",
  modelkeuze "negatieve uitgaven niet onder nihil na aftrek van het saldo; de wet zwijgt"]
def Afkoop.negatieveUitgaven (p : Parameters) (a : Afkoop) : Euro :=
  if a.isKlein p then 0 else verminderdTotNihil a.waarde a.saldo

/-- The negatieve uitgaven for the other broken conditions (pledged, changed, moved to a wrong
provider): the market value, at least the premiums paid when no payment has fallen due.

Art. 3.137 lid 1: «Daarbij wordt de waarde in het economische verkeer van een aanspraak waarvan nog
geen uitkeringen zijn vervallen, tenminste gesteld op de premies en bedragen die voor de aanspraak
of een gedeelte van de aanspraak zijn betaald doch niet als negatieve uitgaven voor
inkomensvoorzieningen in aanmerking zijn genomen. De tweede volzin is niet van toepassing bij afkoop
[...]». No saldo is subtracted: lid 2 is only for a surrender. -/
@[artikel "Wet IB 2001" "3.133 lid 1 en 2, 3.137 lid 1"]
def negatieveUitgavenGeenAfkoop (waarde betaaldePremies : Euro) (nogGeenUitkeringen : Bool) :
    Euro :=
  if nogGeenUitkeringen then max waarde betaaldePremies else waarde

/-- The negatieve uitgaven when the pension is improved afterwards: the part of the old deduction
that the improved pension would not have allowed.

Art. 3.133 lid 2 k: «een pensioentekort waarvoor premies voor lijfrenten in aanmerking zijn genomen
op de voet van artikel 3.127, eerste of tweede lid, nadien wordt gecompenseerd door middel van
verbetering van een aanspraak ingevolge een pensioenregeling.» `herrekendeRuimte` is the ruimte of
that year worked out again with the extra pension premium.
Model choice: the return on the excess stays out, as in the example of KG:070:2025:5; its text says
the return counts too. -/
@[artikel "Wet IB 2001" "3.133 lid 1 en lid 2 k",
  modelkeuze "zonder het rendement, zoals het voorbeeld van KG:070:2025:5"]
def negatieveUitgavenBijPensioenverbetering (aftrek herrekendeRuimte : Euro) : Euro :=
  verminderdTotNihil aftrek herrekendeRuimte

/-- How much a long-term disabled person below the AOW age can take out in a year without
negatieve uitgaven.

Art. 3.133 lid 9 c: «voor zover het gezamenlijke bedrag van hetgeen ter zake van dergelijke afkopen
in het kalenderjaar wordt ontvangen niet meer bedraagt dan € 51.440, dan wel, indien dat hoger is,
niet meer dan het gemiddelde van de premiegrondslag, bedoeld in artikel 3.127, derde lid,
vermeerderd met het in dat lid als laatste vermelde bedrag, van het kalenderjaar en het voorafgaande
kalenderjaar.» The premiegrondslag of a year plus the franchise is the income of the year BEFORE it,
up to the maximum. So the average is over the two years before the surrender.
Model choice: a year with income below the franchise (or a loss) counts at that income, as the text
of art. 3.127 lid 3 reads; with the official tool's floor at nil it would count at the franchise. -/
@[artikel "Wet IB 2001" "3.133 lid 9 c",
  modelkeuze "premiegrondslag plus franchise is het inkomen, ook onder de franchise"]
def grensAfkoopArbeidsongeschikt (p : Parameters) (inkomenVorigJaar inkomenTweeJaarTerug : Euro) :
    Euro :=
  max p.grensArbeidsongeschikt
    ((min inkomenVorigJaar p.ruimte.maximumInkomen
      + min inkomenTweeJaarTerug p.ruimteVorigJaar.maximumInkomen) / 2)

/-- The part within the limit: «wordt als een termijn van lijfrente aangemerkt», so ordinary income
without revisierente (`belasteTermijn`). -/
@[artikel "Wet IB 2001" "3.133 lid 9"]
def termijnArbeidsongeschikt (ontvangen grens : Euro) : Euro := min ontvangen grens

/-- The part above the limit: negatieve uitgaven («voor zover»), with revisierente. -/
@[artikel "Wet IB 2001" "3.133 lid 1 en 9"]
def negatieveUitgavenArbeidsongeschikt (ontvangen grens : Euro) : Euro :=
  voorZoverMeerDan ontvangen grens

/-! ## 8. Revisierente (AWR art. 30i) -/

/-- The revisierente: 20% of the negatieve uitgaven, so after the saldo is taken off.

AWR art. 30i lid 2: «[...] bedraagt de revisierente, ingeval artikel 3.133 [...] van de Wet
inkomstenbelasting 2001 van toepassing is, 20% van het bedrag dat ingevolge dat artikel
respectievelijk die leden als negatieve uitgaven voor inkomensvoorzieningen in aanmerking wordt
genomen.» -/
@[artikel "AWR" "30i lid 1 b en lid 2"]
def revisierente (negatieveUitgaven : Euro) : Euro := pct 20 * negatieveUitgaven

/-- The yearly percentage of the belastingrente for income tax in a quarter, from 2013.

AWR art. 30hb: «Het percentage van de belastingrente bedraagt een bij algemene maatregel van bestuur
vast te stellen percentage, [...]». The figures through 2026 are from the Belastingdienst
(«Overzicht percentages belastingrente»). That list had no row for 2027 on 25 December 2026, so
5,5% comes from the decree: «het percentage van de herfinancieringsrente die door de Europese
Centrale Bank is vastgesteld voor haar meest recente basisherfinancieringstransactie die heeft
plaatsgevonden vóór 1 november van het aan het betreffende kalenderjaar voorafgaande kalenderjaar,
vermeerderd met 3 procentpunt», rounded to half points. The rate of the ECB was 2,65% from
16 September 2026, and 2,65 + 3 = 5,65. After 2027 the function keeps 5,5%. -/
@[artikel "AWR" "30hb; Besluit belasting- en invorderingsrente 1 lid 1",
  modelkeuze "t/m 2026 uit het overzicht van de Belastingdienst; na 2027 ongewijzigd 5,5%"]
def belastingrentepercentage (jaar kwartaal : ℕ) : ℚ :=
  if jaar < 2014 ∨ (jaar = 2014 ∧ kwartaal = 1) then pct 3
  else if jaar = 2020 ∧ kwartaal = 3 then pct 0.01
  else if jaar < 2023 ∨ (jaar = 2023 ∧ kwartaal ≤ 2) then pct 4
  else if jaar = 2023 then pct 6
  else if jaar = 2024 then pct 7.5
  else if jaar = 2025 then pct 6.5
  else if jaar = 2026 then pct 5
  else pct 5.5

/-- The simple interest over one whole calendar year. -/
@[artikel "AWR" "30fc lid 2, 30hb"]
def renteOverJaar (jaar : ℕ) : ℚ :=
  (belastingrentepercentage jaar 1 + belastingrentepercentage jaar 2
    + belastingrentepercentage jaar 3 + belastingrentepercentage jaar 4) / 4

/-- The simple interest for premiums of `premiejaar`, up to the end of the year of the event: half a
year from 1 July after the premium year, then whole years.

AWR art. 30fc lid 2: «De belastingrente wordt enkelvoudig berekend over het tijdvak dat aanvangt 6
maanden te rekenen vanaf het einde van het tijdvak waarover de belasting wordt geheven [...]». Art.
30i lid 3 ends it «op 31 december van het jaar waarin [...] de negatieve uitgaven voor
inkomensvoorzieningen worden genoten».
Model choice: a quarter is a quarter of the yearly percentage, as in the official tool. UR AWR art.
31 lid 1 counts the days of the last month, which is one day more. -/
@[artikel "AWR" "30i lid 3, 30fc lid 2",
  modelkeuze "rente per kwartaal, zoals het hulpmiddel; de UR AWR telt in december een dag meer"]
def renteTotEindjaar (premiejaar eindjaar : ℕ) : ℚ :=
  if eindjaar ≤ premiejaar then 0
  else belastingrentepercentage (premiejaar + 1) 3 / 4
    + belastingrentepercentage (premiejaar + 1) 4 / 4
    + ∑ jaar ∈ Finset.Icc (premiejaar + 2) eindjaar, renteOverJaar jaar

/-- The counter-proof: the interest the Belastingdienst would have charged on half of the deducted
premiums.

AWR art. 30i lid 3: «Hierbij worden de bedragen van die navorderingsaanslagen gesteld op 50 percent
van de premies, [...]». UR AWR art. 31 lid 2: «Het bedrag van de in rekening te brengen
belastingrente wordt naar beneden afgerond op gehele euro’s.» There is one assessment per premium
year, so the rounding is per year. `aftrek` holds the premiums deducted in each year. -/
@[artikel "AWR" "30i lid 3, 30fc lid 2; UR AWR art. 31 lid 2"]
def tegenbewijs (aftrek : BedragPerJaar) (eindjaar : ℕ) : Euro :=
  (aftrek.map fun (premiejaar, premie) =>
    (heleEuroOmlaag (pct 50 * premie * renteTotEindjaar premiejaar eindjaar) : Euro)).sum

/-- The counter-proof when part of a surrender falls under the disability rule.

AWR art. 30i lid 3, last sentence: the amount is «vermenigvuldigd met het bedrag dat door toepassing
van artikel 3.133, eerste en negende lid, [...] als negatieve uitgave voor inkomensvoorzieningen
[...] in aanmerking wordt genomen, gedeeld door het gezamenlijke bedrag, bedoeld in artikel 3.133,
negende lid, onderdeel c». -/
@[artikel "AWR" "30i lid 3, laatste zin"]
def tegenbewijsArbeidsongeschikt (tegenbewijs negatieveUitgaven ontvangen : Euro) : Euro :=
  tegenbewijs * negatieveUitgaven / ontvangen

/-- The revisierente for a taxpayer who uses the counter-proof when that is lower.

AWR art. 30i lid 3: «Ingeval de aanspraak is bedongen minder dan 10 jaren vóór het jaar waarin [...]
de negatieve uitgaven voor inkomensvoorzieningen worden genoten, wordt, indien de belastingplichtige
dit verzoekt, in afwijking van het tweede lid, de revisierente gesteld op het door de
belastingplichtige aannemelijk te maken bedrag [...]».
Model choice: the test is per calendar year, as the official tool and examples do: a contract of
2016 passes for an event in 2026, also when made on 1 January 2016 (by the text exactly ten years,
so too old). `contractjaar` is that of the original contract. -/
@[artikel "AWR" "30i lid 2 en 3",
  modelkeuze "tien jaar per kalenderjaar getoetst, zoals het hulpmiddel van de Belastingdienst"]
def revisierenteMetTegenbewijs (negatieveUitgaven tegenbewijs : Euro) (contractjaar eindjaar : ℕ) :
    Euro :=
  if eindjaar ≤ contractjaar + 10 then min (revisierente negatieveUitgaven) tegenbewijs
  else revisierente negatieveUitgaven

/-! ## Helpers -/

/-- One payment followed by others worth `rest`: the taxed part of the payment plus the taxed part
of the rest, with the saldo that is left, is everything above the saldo. -/
lemma belasteTermijn_plus_rest (termijn saldo rest : Euro) (hr : 0 ≤ rest) :
    belasteTermijn termijn saldo + max 0 (rest - saldoNaTermijn saldo termijn)
      = max 0 (termijn + rest - saldo) := by
  unfold belasteTermijn saldoNaTermijn verminderdTotNihil
  grind

/-! ## Results -/

/-- Nobody has more than € 35.588,40 of jaarruimte in 2026, and someone without a pension who earned
€ 137.800 or more in 2025 has exactly that (art. 3.127 lid 1 and 3). -/
theorem maximale_jaarruimte :
    (∀ (b : Bool) (inkomen vermindering : Euro), 0 ≤ vermindering →
      jaarruimte ruimte2026 b inkomen vermindering ≤ 35588.4) ∧
    ∀ inkomen : Euro, 137800 ≤ inkomen → jaarruimte ruimte2026 true inkomen 0 = 35588.4 := by
  simp only [jaarruimte, premiegrondslag, verminderdTotNihil, ruimte2026, pct]
  grind

/-- Someone whose employer pays the highest age-dependent pension premium loses the same jaarruimte
at every age: 30% of the pensioengrondslag, as in a scheme with the highest flat premium
(art. 10a.25 lid 2, Wet LB 1964 art. 18a lid 1 and 38r lid 1). -/
theorem volledige_leeftijdspremie (r : Ruimteparameters) (leeftijd : ℕ) (grondslag : Euro) :
    verminderingRegeling r (.leeftijdsafhankelijkePremie leeftijd grondslag
      (maximumpercentagePremie leeftijd * grondslag)) = pct 30 * grondslag := by
  simp [verminderingRegeling, premiepercentagePensioen]

/-- After a staking year, it makes no difference whether the stakingswinst comes off the income or
off the premiegrondslag, as long as the income is not above the maximum of € 137.800. Above it the
first reading, used here, never gives the taxpayer less (art. 3.127 lid 5). -/
theorem stakingswinst_voor_of_na_maximum (r : Ruimteparameters) (inkomen stakingswinst : Euro)
    (hs : 0 ≤ stakingswinst) :
    (inkomen ≤ r.maximumInkomen →
      premiegrondslag r (inkomenNaStakingskeuze inkomen stakingswinst)
        = verminderdTotNihil (premiegrondslag r inkomen) stakingswinst) ∧
    verminderdTotNihil (premiegrondslag r inkomen) stakingswinst
      ≤ premiegrondslag r (inkomenNaStakingskeuze inkomen stakingswinst) := by
  unfold premiegrondslag inkomenNaStakingskeuze verminderdTotNihil
  grind

/-- Using a part of the reserveringsruimte lowers what is left by exactly that part: no euro of
unused jaarruimte can be deducted twice (art. 3.127 lid 2). -/
theorem reserve_hoogstens_eenmaal : ∀ (onbenut : BedragPerJaar) (gebruikt : Euro),
    (∀ b ∈ onbenut, 0 ≤ b.2) → 0 ≤ gebruikt → gebruikt ≤ som onbenut →
      som (gebruikOudsteEerst gebruikt onbenut) = som onbenut - gebruikt
  | [], gebruikt, _, h0, h1 => by
    simp only [som, List.map_nil, List.sum_nil] at h1
    simp only [som, gebruikOudsteEerst, List.map_nil, List.sum_nil]
    linarith
  | (jaar, bedrag) :: rest, gebruikt, hb, h0, h1 => by
    have hrest : ∀ b ∈ rest, 0 ≤ b.2 := fun b h => hb b (List.mem_cons_of_mem _ h)
    have h2 := min_le_left gebruikt bedrag
    simp only [som, List.map_cons, List.sum_cons] at h1
    have h3 : gebruikt - min gebruikt bedrag ≤ som rest := by
      have : 0 ≤ som rest :=
        List.sum_nonneg (by simpa using fun b jaar h => hrest (jaar, b) h)
      rcases min_cases gebruikt bedrag with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
      · linarith
      · simp only [som]; linarith
    have ih :=
      reserve_hoogstens_eenmaal rest (gebruikt - min gebruikt bedrag) hrest (by linarith) h3
    simp only [som, gebruikOudsteEerst, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

/-- Using the reserveringsruimte first leaves the most of this year's jaarruimte, which can wait ten
more years; the deduction now is the same for every order (art. 3.127 lid 2). -/
theorem reserveringsruimte_eerst (premie ruimte reserve uitReserve : Euro)
    (h1 : uitReserve ≤ premie) (h2 : uitReserve ≤ reserve) :
    onbenutteJaarruimte ruimte (aftrekbareLijfrentepremie premie ruimte reserve) uitReserve
      ≤ onbenutteJaarruimte ruimte (aftrekbareLijfrentepremie premie ruimte reserve)
          (uitReserveringsruimte premie reserve) := by
  unfold onbenutteJaarruimte uitReserveringsruimte verminderdTotNihil
  have := le_min h1 h2
  exact max_le_max le_rfl (by linarith)

/-- Over the whole life of a lijfrente, the taxed amount is everything paid out minus the saldo of
premiums that were never deducted, whatever the size and number of the payments (art. 3.107a). -/
theorem totaal_belaste_termijnen : ∀ (termijnen : List Euro) (saldo : Euro),
    (∀ t ∈ termijnen, 0 ≤ t) → 0 ≤ saldo →
      (belasteTermijnen saldo termijnen).sum = max 0 (termijnen.sum - saldo)
  | [], saldo, _, hs => by simp [belasteTermijnen, hs]
  | t :: rest, saldo, ht, hs => by
    have hrest : ∀ u ∈ rest, 0 ≤ u := fun u h => ht u (List.mem_cons_of_mem _ h)
    have ih := totaal_belaste_termijnen rest (saldoNaTermijn saldo t) hrest (le_max_left _ _)
    simp only [belasteTermijnen, List.sum_cons, ih]
    exact belasteTermijn_plus_rest t saldo rest.sum (List.sum_nonneg hrest)

/-- A small and a large surrender are taxed on the same amount in box 1, the value above the saldo;
only the label, and so the revisierente, differs (art. 3.133 lid 2 d, 3.137 lid 2). -/
theorem afkoop_belast_bedrag (p : Parameters) (a : Afkoop) :
    a.termijn p + a.negatieveUitgaven p = verminderdTotNihil a.waarde a.saldo := by
  unfold Afkoop.termijn Afkoop.negatieveUitgaven belasteTermijn
  split_ifs <;> ring

/-- Surrendering a lijfrente of € 5.513 costs no revisierente; one euro more costs € 1.102,80,
because the 20% is over the whole value (2026; art. 3.133 lid 2 d, AWR art. 30i lid 2). -/
theorem kleine_afkoop_klif :
    revisierente (Afkoop.negatieveUitgaven p2026 { waarde := 5513 }) = 0 ∧
      revisierente (Afkoop.negatieveUitgaven p2026 { waarde := 5514 }) = 1102.8 := by
  decide +kernel

/-- Someone who surrenders a lijfrente in the year he opened it owes no revisierente when he gives
the counter-proof: no interest has run yet (AWR art. 30i lid 3, 30fc lid 2). -/
theorem geen_revisierente_in_openingsjaar (negatieveUitgaven premie : Euro) (jaar : ℕ)
    (h : 0 ≤ negatieveUitgaven) :
    revisierenteMetTegenbewijs negatieveUitgaven (tegenbewijs [(jaar, premie)] jaar) jaar jaar
      = 0 := by
  have h0 : 0 ≤ revisierente negatieveUitgaven := by unfold revisierente pct; positivity
  simp [revisierenteMetTegenbewijs, tegenbewijs, renteTotEindjaar, heleEuroOmlaag, h0]

end NlTax.Inkomensvoorzieningen
