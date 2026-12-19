import NlTax.Basic

/-!
# Heffingskortingen (tax credits): Wet IB 2001 hoofdstuk 8, Wfsv art. 9 and 12

Order of the computation, as in the statute:

1. Each credit on its full statutory amount, with its own phase-in and phase-out
   (art. 8.10 to 8.19). The algemene heffingskorting and the ouderenkorting depend on the
   verzamelinkomen (art. 2.18), the arbeidskorting and the inkomensafhankelijke
   combinatiekorting on the arbeidsinkomen (art. 8.1 lid 1 onderdeel e). Both incomes are inputs.
2. The sum is the standaardheffingskorting (art. 8.2).
3. It is split over the income tax and the three premiums in the ratio of the first-bracket rate
   and the three premium percentages to their sum (art. 8.3 to 8.6). For the ouderenkorting, the
   alleenstaande ouderenkorting and the korting voor groene beleggingen the AOW percentage is left
   out of the denominator and their AOW part is nil (art. 8.7).
4. A premium part counts only while the person is liable for that premium (Wfsv art. 12 lid 1),
   scaled by time for part of the year (Wfsv art. 12 lid 3, Regeling Wfsv art. 2.6a and 2.7).
5. The total is capped at the gecombineerde inkomensheffing (art. 8.8). Unused income-tax credit
   is set against the premium and unused premium credit against the income tax (art. 2.7 lid 3,
   Wfsv art. 9 lid 2), so for the total due only the sum of the parts matters.
6. The lower-earning partner born before 1963 can have the capped credit raised to the
   algemene heffingskorting, paid from the partner's room (art. 8.9).

Scope (model simplifications, all repeated where they apply):
* A taxpayer who is a resident taxpayer for the whole calendar year. The time scaling of the
  income-tax part for part-year taxpayers (art. 2.7 lid 2) and the rules for non-residents
  (art. 2.7 lid 1 derde volzin, art. 8.9a) are not modelled.
* No double-tax relief, so "na toepassing van regelingen ter voorkoming van dubbele belasting"
  changes nothing; the 8.9 lid 2 reduction is an input.
* The minimum of art. 8.11 lid 2, second sentence (the arbeidskorting granted in the wage tax)
  is not modelled: it needs the payroll tables.
* The law has no rounding rule for credits in an assessment. Every function here is exact.
  The whole-euro rounding of the Belastingdienst is in the separate section `Uitvoeringspraktijk`
  at the end, marked as practice, and used only to reproduce official rounded figures in tests.
-/

namespace NlTax.Heffingskortingen

/-! ## Parameters -/

/-- The amounts and percentages of hoofdstuk 8 for one calendar year, plus the four percentages
that drive the split (art. 8.1 lid 1 onderdelen a and c). Percentages are stored as fractions
(`pct 6.398` is 6,398%). -/
@[artikel "Wet IB 2001" "8.1 lid 1 a en c, 8.10, 8.11, 8.14a, 8.16a, 8.17, 8.18, 8.19"]
structure Parameters where
  /-- Art. 8.10 lid 2: the algemene heffingskorting before phase-out. -/
  ahkBedrag : Euro
  /-- Art. 8.10 lid 2: the verzamelinkomen above which the phase-out starts. -/
  ahkAfbouwgrens : Euro
  /-- Art. 8.10 lid 2: the phase-out percentage. -/
  ahkAfbouwpercentage : ℚ
  /-- Art. 8.11 lid 2 onderdeel a: percentage of the arbeidsinkomen. -/
  akPercentageA : ℚ
  /-- Art. 8.11 lid 2 onderdeel a: maximum of the a-amount. -/
  akMaximumA : Euro
  /-- Art. 8.11 lid 2 onderdeel b: threshold. -/
  akGrensB : Euro
  /-- Art. 8.11 lid 2 onderdeel b: percentage above the threshold. -/
  akPercentageB : ℚ
  /-- Art. 8.11 lid 2 onderdeel b: maximum of the sum of a and b. -/
  akMaximumB : Euro
  /-- Art. 8.11 lid 2 onderdeel c: threshold. -/
  akGrensC : Euro
  /-- Art. 8.11 lid 2 onderdeel c: percentage above the threshold. -/
  akPercentageC : ℚ
  /-- Art. 8.11 lid 2 onderdeel c: maximum of the sum of a, b and c. -/
  akMaximumC : Euro
  /-- Art. 8.11 lid 2 onderdeel d: threshold of the phase-out. -/
  akAfbouwgrens : Euro
  /-- Art. 8.11 lid 2 onderdeel d: phase-out percentage. -/
  akAfbouwpercentage : ℚ
  /-- Art. 8.14a lid 1 onderdeel a and lid 2: the arbeidsinkomen threshold. -/
  iackGrens : Euro
  /-- Art. 8.14a lid 2: percentage above the threshold. -/
  iackPercentage : ℚ
  /-- Art. 8.14a lid 2: maximum. -/
  iackMaximum : Euro
  /-- Art. 8.16a lid 2: the jonggehandicaptenkorting. -/
  jgkBedrag : Euro
  /-- Art. 8.17 lid 2: the ouderenkorting before phase-out. -/
  oukBedrag : Euro
  /-- Art. 8.17 lid 2: the verzamelinkomen above which the phase-out starts. -/
  oukAfbouwgrens : Euro
  /-- Art. 8.17 lid 2: the phase-out percentage. -/
  oukAfbouwpercentage : ℚ
  /-- Art. 8.18 lid 2: the alleenstaande ouderenkorting. -/
  aokBedrag : Euro
  /-- Art. 8.19 lid 2: percentage of the exempt green investments. -/
  groenPercentage : ℚ
  /-- Art. 8.1 lid 1 onderdeel a: the first-bracket rate of the table in art. 2.10 lid 1. -/
  tariefEersteSchijf : ℚ
  /-- Wfsv art. 11 lid 1: AOW premium percentage. -/
  premieAow : ℚ
  /-- Wfsv art. 11 lid 2: Anw premium percentage. -/
  premieAnw : ℚ
  /-- Wfsv art. 11 lid 3: Wlz premium percentage. -/
  premieWlz : ℚ

-- The audit sees structure fields as definitions, so each field cites its provision.
attribute [artikel "Wet IB 2001" "8.10 lid 2"]
  Parameters.ahkBedrag Parameters.ahkAfbouwgrens Parameters.ahkAfbouwpercentage
attribute [artikel "Wet IB 2001" "8.11 lid 2"]
  Parameters.akPercentageA Parameters.akMaximumA Parameters.akGrensB Parameters.akPercentageB
  Parameters.akMaximumB Parameters.akGrensC Parameters.akPercentageC Parameters.akMaximumC
  Parameters.akAfbouwgrens Parameters.akAfbouwpercentage
attribute [artikel "Wet IB 2001" "8.14a lid 1 a en lid 2"]
  Parameters.iackGrens Parameters.iackPercentage Parameters.iackMaximum
attribute [artikel "Wet IB 2001" "8.16a lid 2"] Parameters.jgkBedrag
attribute [artikel "Wet IB 2001" "8.17 lid 2"]
  Parameters.oukBedrag Parameters.oukAfbouwgrens Parameters.oukAfbouwpercentage
attribute [artikel "Wet IB 2001" "8.18 lid 2"] Parameters.aokBedrag
attribute [artikel "Wet IB 2001" "8.19 lid 2"] Parameters.groenPercentage
attribute [artikel "Wet IB 2001" "8.1 lid 1 a"] Parameters.tariefEersteSchijf
attribute [artikel "Wfsv" "11 lid 1"] Parameters.premieAow
attribute [artikel "Wfsv" "11 lid 2"] Parameters.premieAnw
attribute [artikel "Wfsv" "11 lid 3"] Parameters.premieWlz

/-- The 2026 figures, from the Wet IB 2001 text in force on 1 January 2026 (as amended by the
Bijstellingsregeling directe belastingen 2026, Stcrt. 2025, 40487) and the premium regulations:
«De algemene heffingskorting bedraagt € 3.115, verminderd, doch niet verder dan tot nihil, met
6,398% van het gedeelte van het verzamelinkomen dat meer bedraagt dan € 29.736.» (8.10 lid 2);
the arbeidskorting amounts of 8.11 lid 2 (8,324% / € 996; 31,009% above € 11.965 / € 5.300;
1,950% above € 25.845 / € 5.685; 6,51% above € 45.592); «11,45% van het arbeidsinkomen, voor
zover dat bij de belastingplichtige meer beloopt dan € 6.239, doch niet meer dan € 3.032»
(8.14a lid 2); «De jonggehandicaptenkorting bedraagt € 923.» (8.16a lid 2); «De ouderenkorting
bedraagt € 2.067, verminderd, doch niet verder dan tot nihil, met 15% van het verzamelinkomen voor
zover dat meer bedraagt dan € 46.002.» (8.17 lid 2); «De alleenstaande ouderenkorting bedraagt
€ 540.» (8.18 lid 2); «0,1% van het bedrag dat ingevolge artikel 5.13 op de peildatum is
vrijgesteld» (8.19 lid 2). First-bracket rate 8,10% (art. 2.10 lid 1). Premiums: «is voor het
jaar 2026 17,90%» (AOW) and «is voor het jaar 2026 0,10%» (Anw), Regeling premiepercentages 2026
(Stcrt. 2025, 42324) art. I and II; Wlz «met ingang van 1 januari 2019 vastgesteld op 9,65%»,
Regeling vaststelling premiepercentage Wlz (Stcrt. 2018, 70642) art. 1. -/
@[artikel "Wet IB 2001" "8.10-8.19 en 2.10 lid 1 (tekst 1-1-2026); Wfsv 11 (regelingen 2026)"]
def p2026 : Parameters where
  ahkBedrag := 3115
  ahkAfbouwgrens := 29736
  ahkAfbouwpercentage := pct 6.398
  akPercentageA := pct 8.324
  akMaximumA := 996
  akGrensB := 11965
  akPercentageB := pct 31.009
  akMaximumB := 5300
  akGrensC := 25845
  akPercentageC := pct 1.950
  akMaximumC := 5685
  akAfbouwgrens := 45592
  akAfbouwpercentage := pct 6.51
  iackGrens := 6239
  iackPercentage := pct 11.45
  iackMaximum := 3032
  jgkBedrag := 923
  oukBedrag := 2067
  oukAfbouwgrens := 46002
  oukAfbouwpercentage := pct 15
  aokBedrag := 540
  groenPercentage := pct 0.1
  tariefEersteSchijf := pct 8.10
  premieAow := pct 17.90
  premieAnw := pct 0.10
  premieWlz := pct 9.65

/-- The 2025 figures, from the Wet IB 2001 text in force on 1 January 2025: «De algemene
heffingskorting bedraagt € 3.068, verminderd, doch niet verder dan tot nihil, met 6,337% van het
gedeelte van het verzamelinkomen dat meer bedraagt dan € 28.406.» (8.10 lid 2); arbeidskorting
8,053% / € 980; 30,030% above € 12.169 / € 5.220; 2,258% above € 26.288 / € 5.599; 6,51% above
€ 43.071 (8.11 lid 2); IACK 11,45% above € 6.145, maximum € 2.986 (8.14a lid 2); «De
jonggehandicaptenkorting bedraagt € 909.» (8.16a lid 2); ouderenkorting € 2.035, 15% above
€ 45.308 (8.17 lid 2); «De alleenstaande ouderenkorting bedraagt € 531.» (8.18 lid 2); green 0,1%
(8.19 lid 2). First-bracket rate 8,17% (art. 2.10 lid 1, 2025 text). AOW 17,90% and Anw 0,10%
(Regeling premiepercentages 2025, Stcrt. 2024, 38722, art. I and II), Wlz 9,65% (Stcrt. 2018,
70642 art. 1). Kept for comparison; the model year is 2026. -/
@[artikel "Wet IB 2001" "8.10-8.19 en 2.10 lid 1 (tekst 1-1-2025); Wfsv 11 (regelingen 2025)"]
def p2025 : Parameters where
  ahkBedrag := 3068
  ahkAfbouwgrens := 28406
  ahkAfbouwpercentage := pct 6.337
  akPercentageA := pct 8.053
  akMaximumA := 980
  akGrensB := 12169
  akPercentageB := pct 30.030
  akMaximumB := 5220
  akGrensC := 26288
  akPercentageC := pct 2.258
  akMaximumC := 5599
  akAfbouwgrens := 43071
  akAfbouwpercentage := pct 6.51
  iackGrens := 6145
  iackPercentage := pct 11.45
  iackMaximum := 2986
  jgkBedrag := 909
  oukBedrag := 2035
  oukAfbouwgrens := 45308
  oukAfbouwpercentage := pct 15
  aokBedrag := 531
  groenPercentage := pct 0.1
  tariefEersteSchijf := pct 8.17
  premieAow := pct 17.90
  premieAnw := pct 0.10
  premieWlz := pct 9.65

/-! ## AOW age and premium liability -/

/-- Where the taxpayer stands with respect to the pensioengerechtigde leeftijd (AOW age) in the
calendar year. `bereiktIn maand dag` means the AOW age is reached during the year on that date
(month 1 to 12, day 1 to 31). The AOW age itself is set by art. 7a lid 1 AOW, which for 2026
does not print the number («in 2026 en de kalenderjaren daarna: de pensioengerechtigde leeftijd
... die jaarlijks ... worden vastgesteld»); the model takes the status as input.
Model simplification: reaching the AOW age on 1 January (`bereiktIn 1 1`) and reaching it in an
earlier year (`bereiktVoorHetJaar`) give the same credits. -/
@[artikel "AOW" "7a lid 1"]
inductive AowStatus where
  /-- The AOW age is not reached by the end of the year. -/
  | nietBereikt
  /-- The AOW age is reached in the year, on day `dag` of month `maand`. -/
  | bereiktIn (maand dag : ℕ)
  /-- The AOW age was reached before 1 January of the year. -/
  | bereiktVoorHetJaar

/-- «De ouderenkorting geldt voor de belastingplichtige die bij het einde van het kalenderjaar,
of indien de belastingplicht in de loop van het jaar is geëindigd, bij het einde van de
belastingplicht, de pensioengerechtigde leeftijd, bedoeld in artikel 7a, eerste lid, van de
Algemene Ouderdomswet, heeft bereikt.» True when the AOW age is reached by 31 December.
Model simplification: tax liability is assumed to last the whole year. -/
@[artikel "Wet IB 2001" "8.17 lid 1"]
def ouderenkortingGeldt : AowStatus → Bool
  | .nietBereikt => false
  | .bereiktIn _ _ => true
  | .bereiktVoorHetJaar => true

/-- The part of the year in which the taxpayer is liable for the AOW premium, counted the way
the Regeling Wfsv counts time. «Premieplichtig voor de volksverzekeringen is de verzekerde in de
zin van de volksverzekeringen.» (Wfsv art. 6 lid 1); «Verzekerd overeenkomstig de bepalingen van
deze wet is degene, die nog niet de pensioengerechtigde leeftijd heeft bereikt, en a. ingezetene
is» (AOW art. 6 lid 1); «wordt de heffingskorting, bedoeld in artikel 12, eerste lid, onderdelen
a, b en c, van de Wfsv, tijdsevenredig verminderd naar rato van de periode van premieplicht in het
kalenderjaar» (Regeling Wfsv art. 2.6a); «a. een kalenderjaar op 360 dagen gesteld; b. een
kalendermaand op 30 dagen gesteld; c. de dag waarop het tijdvak aanvangt als een gehele dag in
aanmerking genomen; d. de dag waarop het tijdvak eindigt niet in aanmerking genomen» (Regeling
Wfsv art. 2.7).

For the AOW age reached on day `d` of month `m` this gives `(30 (m − 1) + min (d − 1) 30) / 360`:
the period of premieplicht runs from 1 January up to the day the AOW age is reached, which does
not count. This is reading (a) of the research notes, the one closer to the text: AOW insurance
ends on the day the AOW age is reached.

The other reading, (b), follows the premium, which stops «met ingang van de eerste dag van de
maand waarin de verzekerde de pensioengerechtigde leeftijd ... zal bereiken» (Wfsv art. 10 lid 2)
and gives `(m − 1) / 12`. That sentence is about the premium, not about premieplicht, so it is not
used here; it is kept as `premieplichtAowFractieMaandlezing`. For 15 June the two give 164/360
and 150/360. No official worked example settles it.
Model simplification: month numbers above 12 count as 12, day numbers above 31 as 31, and a month
or day number 0 as 1, so the result always lies between 0 and 1. -/
@[artikel "Regeling Wfsv" "2.6a en 2.7; Wfsv 6 lid 1; AOW 6 lid 1"]
def premieplichtAowFractie : AowStatus → ℚ
  | .nietBereikt => 1
  | .bereiktIn maand dag => ((30 * (min maand 12 - 1) + min (dag - 1) 30 : ℕ) : ℚ) / 360
  | .bereiktVoorHetJaar => 0

/-- Reading (b) of the AOW-year fraction, by whole months like the premium of Wfsv art. 10 lid 2:
AOW premieplicht for the `m − 1` months before the month of reaching the AOW age. Not used by
`premieplichtIngezetene`; kept so that the difference with reading (a) can be stated. -/
@[modelkeuze "alternatieve lezing (b) van de AOW-jaarfractie, per hele maand; niet de standaard"]
def premieplichtAowFractieMaandlezing : AowStatus → ℚ
  | .nietBereikt => 1
  | .bereiktIn maand _ => ((min maand 12 - 1 : ℕ) : ℚ) / 12
  | .bereiktVoorHetJaar => 0

/-- For each of the three volksverzekeringen, the part of the calendar year in which the person
is premieplichtig (1 = the whole year, 0 = not at all), counted per Regeling Wfsv art. 2.7. A part
of the year lost by death counts as premieplichtig («anders dan door overlijden», art. 2.6a). -/
@[artikel "Wfsv" "12 lid 1 en 3; Regeling Wfsv 2.6a"]
structure Premieplicht where
  /-- Part of the year liable for the AOW premium. -/
  aow : ℚ
  /-- Part of the year liable for the Anw premium. -/
  anw : ℚ
  /-- Part of the year liable for the Wlz premium. -/
  wlz : ℚ

attribute [artikel "Wfsv" "12 lid 1 a en lid 3; Regeling Wfsv 2.6a"] Premieplicht.aow
attribute [artikel "Wfsv" "12 lid 1 b en lid 3; Regeling Wfsv 2.6a"] Premieplicht.anw
attribute [artikel "Wfsv" "12 lid 1 c en lid 3; Regeling Wfsv 2.6a"] Premieplicht.wlz

/-- The default premium liability of a resident: insured for Anw and Wlz all year, for the AOW
until the AOW age (`premieplichtAowFractie`). -/
@[modelkeuze "ingezetene: het hele jaar verzekerd voor Anw en Wlz, voor de AOW tot de AOW-leeftijd"]
def premieplichtIngezetene (a : AowStatus) : Premieplicht :=
  ⟨premieplichtAowFractie a, 1, 1⟩

/-! ## The credits on their full statutory amounts -/

/-- «De algemene heffingskorting geldt voor iedere belastingplichtige.» (lid 1) «De algemene
heffingskorting bedraagt € 3.115, verminderd, doch niet verder dan tot nihil, met 6,398% van het
gedeelte van het verzamelinkomen dat meer bedraagt dan € 29.736.» (lid 2) The amount as a
function of the verzamelinkomen. It reaches nil at 29.736 + 3.115 / 6,398% = 78.423,09, a little
before the € 78.426 the Belastingdienst tables print. -/
@[artikel "Wet IB 2001" "8.10"]
def algemeneHeffingskorting (p : Parameters) (verzamelinkomen : Euro) : Euro :=
  verminderdTotNihil p.ahkBedrag
    (p.ahkAfbouwpercentage * voorZoverMeerDan verzamelinkomen p.ahkAfbouwgrens)

/-- «a. 8,324% van het arbeidsinkomen met een maximum van € 996». -/
@[artikel "Wet IB 2001" "8.11 lid 2 a"]
def arbeidskortingA (p : Parameters) (arbeidsinkomen : Euro) : Euro :=
  min (p.akPercentageA * arbeidsinkomen) p.akMaximumA

/-- «b. 31,009% van het arbeidsinkomen voor zover dat meer bedraagt dan € 11.965, waarbij de som
van de bedragen berekend op de voet van de onderdelen a en b niet meer bedraagt dan € 5.300».
The cap applies to the a-amount plus the b-amount. -/
@[artikel "Wet IB 2001" "8.11 lid 2 b"]
def arbeidskortingAB (p : Parameters) (arbeidsinkomen : Euro) : Euro :=
  min (arbeidskortingA p arbeidsinkomen
        + p.akPercentageB * voorZoverMeerDan arbeidsinkomen p.akGrensB) p.akMaximumB

/-- «c. 1,950% van het arbeidsinkomen voor zover dat meer bedraagt dan € 25.845, waarbij de som
van de bedragen berekend op de voet van de onderdelen a, b en c niet meer bedraagt dan € 5.685».
The cap applies to the already capped sum of a and b plus the c-amount. The other reading (cap on
a plus the uncapped b-amount) would reach € 5.685 at 27.012,97 and make the € 5.300 cap pointless;
the Belastingdienst table («€ 5.300 + 1,950% x (arbeidsinkomen - € 25.845)») uses this one. -/
@[artikel "Wet IB 2001" "8.11 lid 2 c"]
def arbeidskortingABC (p : Parameters) (arbeidsinkomen : Euro) : Euro :=
  min (arbeidskortingAB p arbeidsinkomen
        + p.akPercentageC * voorZoverMeerDan arbeidsinkomen p.akGrensC) p.akMaximumC

/-- «De arbeidskorting geldt voor de belastingplichtige die arbeidsinkomen geniet.» (lid 1)
«De arbeidskorting bedraagt: a. ... vermeerderd met: b. ... alsmede vermeerderd met: c. ... en
verminderd, doch niet verder dan tot nihil, met: d. 6,51% van het arbeidsinkomen voor zover dat
meer bedraagt dan € 45.592.» (lid 2, eerste volzin)
Model simplifications: (1) the second sentence of lid 2, by which the arbeidskorting is at least
the arbeidskorting granted in the wage tax when the arbeidsinkomen is at most € 45.592, is not
modelled: it needs the payroll tables. (2) The law does not say what happens with a negative
arbeidsinkomen; then nothing is "genoten" (lid 1) and the floor at nil of onderdeel d gives 0,
which is the result here. -/
@[artikel "Wet IB 2001" "8.11 lid 1 en lid 2 eerste volzin"]
def arbeidskorting (p : Parameters) (arbeidsinkomen : Euro) : Euro :=
  verminderdTotNihil (arbeidskortingABC p arbeidsinkomen)
    (p.akAfbouwpercentage * voorZoverMeerDan arbeidsinkomen p.akAfbouwgrens)

/-- A partner (or a person treated as partner by lid 5) of the taxpayer in the calendar year, as
far as it matters for the IACK. -/
@[modelkeuze "invoer voor art. 8.14a lid 1 c en lid 3: gegevens van een partner in het jaar"]
structure IackPartner where
  /-- The partner's arbeidsinkomen for the calendar year. -/
  arbeidsinkomen : Euro
  /-- Whether the taxpayer is older than this partner (lid 3). For partners born on the same day
  the law is silent; set it false for both and neither gets the credit on a tie. -/
  belastingplichtigIsOudste : Bool
  /-- Whether the fiscal partnership lasted less than six months in the year. Used only by the
  policy approval `iackRechtMetGoedkeuring`, never by the statute. -/
  kortstondig : Bool := false

attribute [artikel "Wet IB 2001" "8.14a lid 1 c"] IackPartner.arbeidsinkomen
attribute [artikel "Wet IB 2001" "8.14a lid 3"] IackPartner.belastingplichtigIsOudste
attribute [modelkeuze "beleid, geen wet: Besluit heffingskortingen 2024 par. 3.1"]
  IackPartner.kortstondig

/-- «c. hij in het kalenderjaar geen partner heeft, dan wel indien hij wel een partner heeft, hij
in het kalenderjaar een lager arbeidsinkomen heeft dan zijn partner.» (lid 1) and «Indien het
arbeidsinkomen van de belastingplichtige in het kalenderjaar gelijk is aan dat van zijn partner,
geldt de inkomensafhankelijke combinatiekorting alleen voor de oudste belastingplichtige.»
(lid 3) True when the taxpayer's arbeidsinkomen is lower than this partner's, or equal and the
taxpayer is the older one. -/
@[artikel "Wet IB 2001" "8.14a lid 1 c en lid 3"]
def lagerArbeidsinkomenDan (arbeidsinkomen : Euro) (q : IackPartner) : Bool :=
  decide (arbeidsinkomen < q.arbeidsinkomen)
    || (decide (arbeidsinkomen = q.arbeidsinkomen) && q.belastingplichtigIsOudste)

/-- «De inkomensafhankelijke combinatiekorting geldt voor de belastingplichtige indien: a. hij
een arbeidsinkomen heeft dat meer bedraagt dan € 6.239; b. in het kalenderjaar gedurende ten minste
zes maanden een kind dat bij de aanvang van het kalenderjaar de leeftijd van 12 jaar niet heeft
bereikt tot hetzelfde huishouden als de belastingplichtige behoort; en c. hij in het kalenderjaar
geen partner heeft, dan wel indien hij wel een partner heeft, hij in het kalenderjaar een lager
arbeidsinkomen heeft dan zijn partner.» (lid 1, with lid 3 for equal incomes)
`kind` is condition b, decided outside the model (with the co-parenting rule of lid 1 and the
death rule of lid 4). `partners` lists everyone who was the taxpayer's partner at some time in
the year, including those equated by lid 5.
Model choice: with more than one partner in a year the text does not say which one counts; the
taxpayer must be lower than each of them (the reading the Belastingdienst applies in its example
with two partners, Fiscale informatie 2026 §21.6.3). -/
@[artikel "Wet IB 2001" "8.14a lid 1 en lid 3"]
def iackRecht (p : Parameters) (arbeidsinkomen : Euro) (kind : Bool)
    (partners : List IackPartner) : Bool :=
  decide (p.iackGrens < arbeidsinkomen) && kind
    && partners.all (lagerArbeidsinkomenDan arbeidsinkomen)

/-- Policy, not law: Besluit heffingskortingen (Stcrt. 2024, 38558) §3.1 approves under the
hardship clause «dat de belastingplichtige die in het kalenderjaar een hoger arbeidsinkomen heeft
dan zijn (voor een gedeelte van het jaar) fiscaal partner, toch in aanmerking kan komen voor de
inkomensafhankelijke combinatiekorting», on condition «In het kalenderjaar is sprake van een
kortstondig fiscaal partnerschap (minder dan zes maanden).» Modelled as: partners marked
`kortstondig` are left out of condition c. -/
@[modelkeuze "beleid, geen wet: Besluit heffingskortingen 2024 par. 3.1 (kortstondig partnerschap)"]
def iackRechtMetGoedkeuring (p : Parameters) (arbeidsinkomen : Euro) (kind : Bool)
    (partners : List IackPartner) : Bool :=
  iackRecht p arbeidsinkomen kind (partners.filter (fun q => !q.kortstondig))

/-- «De inkomensafhankelijke combinatiekorting bedraagt 11,45% van het arbeidsinkomen, voor zover
dat bij de belastingplichtige meer beloopt dan € 6.239, doch niet meer dan € 3.032.» (lid 2)
`recht` says whether the credit applies (lid 1 and 3, see `iackRecht`). The maximum is reached at
6.239 + 3.032 / 11,45% = 32.719,35. -/
@[artikel "Wet IB 2001" "8.14a lid 2"]
def inkomensafhankelijkeCombinatiekorting (p : Parameters) (arbeidsinkomen : Euro)
    (recht : Bool) : Euro :=
  if recht then min (p.iackPercentage * voorZoverMeerDan arbeidsinkomen p.iackGrens) p.iackMaximum
  else 0

/-- «De jonggehandicaptenkorting geldt voor de belastingplichtige die in het kalenderjaar op
grond van de Wet arbeidsongeschiktheidsvoorziening jonggehandicapten recht heeft op toekenning van
een uitkering of op arbeidsondersteuning, tenzij voor hem de ouderenkorting geldt.» `wajong` is
the Wajong entitlement at some time in the year. The exclusion looks at whether the ouderenkorting
applies, not at its amount. -/
@[artikel "Wet IB 2001" "8.16a lid 1"]
def jonggehandicaptenkortingGeldt (wajong : Bool) (a : AowStatus) : Bool :=
  wajong && !ouderenkortingGeldt a

/-- «De jonggehandicaptenkorting bedraagt € 923.» `geldt` from `jonggehandicaptenkortingGeldt`. -/
@[artikel "Wet IB 2001" "8.16a lid 2"]
def jonggehandicaptenkorting (p : Parameters) (geldt : Bool) : Euro :=
  if geldt then p.jgkBedrag else 0

/-- «De ouderenkorting bedraagt € 2.067, verminderd, doch niet verder dan tot nihil, met 15% van
het verzamelinkomen voor zover dat meer bedraagt dan € 46.002.» The amount for someone to whom
the ouderenkorting applies (`ouderenkortingGeldt`); it reaches nil at exactly 59.782. -/
@[artikel "Wet IB 2001" "8.17 lid 2"]
def ouderenkorting (p : Parameters) (verzamelinkomen : Euro) : Euro :=
  verminderdTotNihil p.oukBedrag
    (p.oukAfbouwpercentage * voorZoverMeerDan verzamelinkomen p.oukAfbouwgrens)

/-- «De alleenstaande ouderenkorting geldt voor de belastingplichtige indien hij in het
kalenderjaar in aanmerking komt voor een uitkering als bedoeld in artikel 9, eerste lid, onderdeel
a, van de Algemene Ouderdomswet, of daarvoor in aanmerking zou komen indien hij zou voldoen aan de
voorwaarde van artikel 7, eerste lid, onderdeel b, van de Algemene Ouderdomswet.» (lid 1) «De
alleenstaande ouderenkorting bedraagt € 540.» (lid 2) `geldt` is the lid 1 condition, decided
under the AOW (single-person pension), not under the tax partner rule. -/
@[artikel "Wet IB 2001" "8.18"]
def alleenstaandeOuderenkorting (p : Parameters) (geldt : Bool) : Euro :=
  if geldt then p.aokBedrag else 0

/-- «De korting voor groene beleggingen bedraagt 0,1% van het bedrag dat ingevolge artikel 5.13
op de peildatum is vrijgesteld.» `vrijgesteld` is the taxpayer's own part of the exemption of
art. 5.13 (box 3); the cap of art. 5.13 lid 1 and the split between partners (lid 1 tweede
volzin, art. 2.17) are applied before this function. -/
@[artikel "Wet IB 2001" "8.19 lid 2"]
def kortingGroeneBeleggingen (p : Parameters) (vrijgesteld : Euro) : Euro :=
  p.groenPercentage * vrijgesteld

/-! ## One taxpayer -/

/-- What chapter 8 needs to know about one taxpayer for one calendar year. Everything decided by
other parts of the law is an input: the verzamelinkomen (art. 2.18, all boxes), the
arbeidsinkomen (art. 8.1 lid 1 e and lid 2), the AOW status, the IACK entitlement (`iackRecht`),
the Wajong entitlement, the single-person AOW entitlement (art. 8.18 lid 1), the exempt green
investments (art. 5.13) and the premium liability. The premium liability defaults to that of a
resident (`premieplichtIngezetene`); override it for partial insurance. -/
@[modelkeuze "invoer per belastingplichtige; wat buiten hoofdstuk 8 wordt bepaald is invoer"]
structure Persoon where
  /-- Verzamelinkomen, art. 2.18. -/
  verzamelinkomen : Euro
  /-- Arbeidsinkomen, art. 8.1 lid 1 onderdeel e and lid 2. -/
  arbeidsinkomen : Euro
  /-- AOW status in the year. -/
  aow : AowStatus := .nietBereikt
  /-- Whether the IACK applies (art. 8.14a lid 1 and 3), see `iackRecht`. -/
  iackRecht : Bool := false
  /-- Wajong entitlement at some time in the year (art. 8.16a lid 1). -/
  wajong : Bool := false
  /-- Entitled to the single-person AOW pension in the year (art. 8.18 lid 1). Counts only if the
  AOW age is reached by the end of the year (see `kortingen`). -/
  alleenstaandeOuderenkortingRecht : Bool := false
  /-- The amount exempt under art. 5.13 on the peildatum, the taxpayer's own part. -/
  groeneVrijstelling : Euro := 0
  /-- Premium liability per volksverzekering. -/
  premieplicht : Premieplicht := premieplichtIngezetene aow

attribute [artikel "Wet IB 2001" "2.18"] Persoon.verzamelinkomen
attribute [artikel "Wet IB 2001" "8.1 lid 1 e en lid 2"] Persoon.arbeidsinkomen
attribute [artikel "Wet IB 2001" "8.17 lid 1; AOW 7a lid 1"] Persoon.aow
attribute [artikel "Wet IB 2001" "8.14a lid 1 en 3"] Persoon.iackRecht
attribute [artikel "Wet IB 2001" "8.16a lid 1"] Persoon.wajong
attribute [artikel "Wet IB 2001" "8.18 lid 1"] Persoon.alleenstaandeOuderenkortingRecht
attribute [artikel "Wet IB 2001" "8.19 lid 2 en 5.13"] Persoon.groeneVrijstelling
attribute [artikel "Wfsv" "12 lid 1 en 3"] Persoon.premieplicht

/-- The seven credits that art. 8.2 lists, each on its full statutory amount. -/
@[artikel "Wet IB 2001" "8.2"]
structure Kortingen where
  /-- 8.2 a: algemene heffingskorting (art. 8.10). -/
  algemene : Euro
  /-- 8.2 b: arbeidskorting (art. 8.11). -/
  arbeid : Euro
  /-- 8.2 e: inkomensafhankelijke combinatiekorting (art. 8.14a). -/
  combinatie : Euro
  /-- 8.2 i: jonggehandicaptenkorting (art. 8.16a). -/
  jonggehandicapten : Euro
  /-- 8.2 j: ouderenkorting (art. 8.17). -/
  ouderen : Euro
  /-- 8.2 k: alleenstaande ouderenkorting (art. 8.18). -/
  alleenstaandeOuderen : Euro
  /-- 8.2 l: korting voor groene beleggingen (art. 8.19). -/
  groeneBeleggingen : Euro

attribute [artikel "Wet IB 2001" "8.2 a"] Kortingen.algemene
attribute [artikel "Wet IB 2001" "8.2 b"] Kortingen.arbeid
attribute [artikel "Wet IB 2001" "8.2 e"] Kortingen.combinatie
attribute [artikel "Wet IB 2001" "8.2 i"] Kortingen.jonggehandicapten
attribute [artikel "Wet IB 2001" "8.2 j"] Kortingen.ouderen
attribute [artikel "Wet IB 2001" "8.2 k"] Kortingen.alleenstaandeOuderen
attribute [artikel "Wet IB 2001" "8.2 l"] Kortingen.groeneBeleggingen

/-- Each credit of art. 8.10 to 8.19 for this taxpayer, on its full statutory amount, before
any split, AOW reduction or cap. The alleenstaande ouderenkorting also requires the AOW age to be
reached in the year: art. 8.18 lid 1 needs a right to the AOW pension of art. 9 lid 1 a AOW, and
art. 7 lid 1 a AOW («de pensioengerechtigde leeftijd heeft bereikt») is not waived by the fiction
of art. 8.18 lid 1, which waives only art. 7 lid 1 b. So the input
`alleenstaandeOuderenkortingRecht` counts only when `ouderenkortingGeldt` holds. -/
@[artikel "Wet IB 2001" "8.10, 8.11, 8.14a, 8.16a, 8.17, 8.18, 8.19"]
def kortingen (p : Parameters) (q : Persoon) : Kortingen where
  algemene := algemeneHeffingskorting p q.verzamelinkomen
  arbeid := arbeidskorting p q.arbeidsinkomen
  combinatie := inkomensafhankelijkeCombinatiekorting p q.arbeidsinkomen q.iackRecht
  jonggehandicapten := jonggehandicaptenkorting p (jonggehandicaptenkortingGeldt q.wajong q.aow)
  ouderen := if ouderenkortingGeldt q.aow then ouderenkorting p q.verzamelinkomen else 0
  alleenstaandeOuderen := alleenstaandeOuderenkorting p
    (q.alleenstaandeOuderenkortingRecht && ouderenkortingGeldt q.aow)
  groeneBeleggingen := kortingGroeneBeleggingen p q.groeneVrijstelling

/-- «De standaardheffingskorting is het gezamenlijke bedrag van: a. de algemene heffingskorting
(artikel 8.10); b. de arbeidskorting (artikel 8.11); ... e. de inkomensafhankelijke
combinatiekorting (artikel 8.14a); ... i. de jonggehandicaptenkorting (artikel 8.16a); j. de
ouderenkorting (artikel 8.17); k. de alleenstaande ouderenkorting (artikel 8.18), en l. de korting
voor groene beleggingen (artikel 8.19).» The sum of the seven credits. -/
@[artikel "Wet IB 2001" "8.2"]
def som (k : Kortingen) : Euro :=
  k.algemene + k.arbeid + k.combinatie + k.jonggehandicapten
    + k.ouderen + k.alleenstaandeOuderen + k.groeneBeleggingen

/-- The standaardheffingskorting (art. 8.2) of this taxpayer: the full amounts, before the split
of art. 8.3 to 8.7. For a person liable for all premiums the whole year this is also the
gecombineerde heffingskorting before the cap (lemma `voorMaximum_volledigPremieplichtig`). -/
@[artikel "Wet IB 2001" "8.2"]
def standaardheffingskorting (p : Parameters) (q : Persoon) : Euro :=
  som (kortingen p q)

/-! ## The split over income tax and premiums -/

/-- «gecombineerd heffingspercentage: de som van het belastingtarief eerste schijf en de op grond
van artikel 11 van de Wet financiering sociale verzekeringen vastgestelde premiepercentages voor de
algemene ouderdomsverzekering, de nabestaandenverzekering en de verzekering langdurige zorg»
35,75% in 2026, for everyone, also for those who pay no AOW premium. -/
@[artikel "Wet IB 2001" "8.1 lid 1 c"]
def gecombineerdHeffingspercentage (p : Parameters) : ℚ :=
  p.tariefEersteSchijf + p.premieAow + p.premieAnw + p.premieWlz

/-- The credits whose split uses the full gecombineerd heffingspercentage and that have an AOW
part: the algemene heffingskorting, the arbeidskorting, the IACK and the
jonggehandicaptenkorting (all credits of art. 8.2 except the three named in art. 8.7). -/
@[artikel "Wet IB 2001" "8.3-8.6 (deel buiten art. 8.7)"]
def deelMetAowDeel (k : Kortingen) : Euro :=
  k.algemene + k.arbeid + k.combinatie + k.jonggehandicapten

/-- «het deel van de standaardheffingskorting dat op de ouderenkorting, de alleenstaande
ouderenkorting, of de korting voor groene beleggingen betrekking heeft» -/
@[artikel "Wet IB 2001" "8.7"]
def deelZonderAowDeel (k : Kortingen) : Euro :=
  k.ouderen + k.alleenstaandeOuderen + k.groeneBeleggingen

/-- «De heffingskorting voor de inkomstenbelasting is het deel van de standaardheffingskorting dat
tot de standaardheffingskorting in dezelfde verhouding staat als het belastingtarief eerste schijf
staat tot het gecombineerde heffingspercentage.» (8.3) with «Bij de toepassing van artikel 8.3,
artikel 8.5 en artikel 8.6 op het deel van de standaardheffingskorting dat op de ouderenkorting,
de alleenstaande ouderenkorting, of de korting voor groene beleggingen betrekking heeft, wordt het
gecombineerde heffingspercentage verminderd met het ... voor de algemene ouderdomsverzekering
vastgestelde premiepercentage.» (8.7) In 2026: 8,10/35,75 of the first group plus 8,10/17,85 of
the art. 8.7 group. -/
@[artikel "Wet IB 2001" "8.3 en 8.7"]
def heffingskortingInkomstenbelasting (p : Parameters) (k : Kortingen) : Euro :=
  deelMetAowDeel k * (p.tariefEersteSchijf / gecombineerdHeffingspercentage p)
    + deelZonderAowDeel k
      * (p.tariefEersteSchijf / (gecombineerdHeffingspercentage p - p.premieAow))

/-- «De heffingskorting voor de algemene ouderdomsverzekering is het deel van de
standaardheffingskorting dat tot de standaardheffingskorting in dezelfde verhouding staat als het
... premiepercentage voor de algemene ouderdomsverzekering staat tot het gecombineerde
heffingspercentage.» (8.4) with «In dat geval wordt het aan de heffingskorting voor de algemene
ouderdomsverzekering toerekenbare deel van de ouderenkorting, de alleenstaande ouderenkorting en
de korting voor groene beleggingen in afwijking van artikel 8.4 op nihil gesteld.» (8.7) -/
@[artikel "Wet IB 2001" "8.4 en 8.7"]
def heffingskortingAow (p : Parameters) (k : Kortingen) : Euro :=
  deelMetAowDeel k * (p.premieAow / gecombineerdHeffingspercentage p)

/-- «De heffingskorting voor de nabestaandenverzekering is het deel van de
standaardheffingskorting dat tot de standaardheffingskorting in dezelfde verhouding staat als het
... premiepercentage voor de nabestaandenverzekering staat tot het gecombineerde
heffingspercentage.» (8.5) with the reduced denominator of 8.7 for the art. 8.7 group. -/
@[artikel "Wet IB 2001" "8.5 en 8.7"]
def heffingskortingAnw (p : Parameters) (k : Kortingen) : Euro :=
  deelMetAowDeel k * (p.premieAnw / gecombineerdHeffingspercentage p)
    + deelZonderAowDeel k * (p.premieAnw / (gecombineerdHeffingspercentage p - p.premieAow))

/-- «De heffingskorting voor de verzekering langdurige zorg is het deel van de
standaardheffingskorting dat tot de standaardheffingskorting in dezelfde verhouding staat als het
... premiepercentage voor de verzekering langdurige zorg staat tot het gecombineerde
heffingspercentage.» (8.6) with the reduced denominator of 8.7 for the art. 8.7 group. -/
@[artikel "Wet IB 2001" "8.6 en 8.7"]
def heffingskortingWlz (p : Parameters) (k : Kortingen) : Euro :=
  deelMetAowDeel k * (p.premieWlz / gecombineerdHeffingspercentage p)
    + deelZonderAowDeel k * (p.premieWlz / (gecombineerdHeffingspercentage p - p.premieAow))

/-- «De heffingskorting voor de volksverzekeringen is de som van: a. indien betrokkene
premieplichtig is voor de algemene ouderdomsverzekering: de op grond van hoofdstuk 8 van de Wet
inkomstenbelasting 2001 berekende heffingskorting voor de algemene ouderdomsverzekering; b. indien
betrokkene premieplichtig is voor de nabestaandenverzekering: ...; c. indien betrokkene
premieplichtig is voor de verzekering langdurige zorg: ...» (Wfsv 12 lid 1) «De heffingskorting,
bedoeld in het eerste lid, geldt ten aanzien van degene die het gehele kalenderjaar premieplichtig
is.» (lid 3) and «wordt de heffingskorting ... tijdsevenredig verminderd naar rato van de periode
van premieplicht in het kalenderjaar» (Regeling Wfsv 2.6a). Each premium part times the part of
the year of premieplicht for that insurance (1 = whole year, 0 = not liable). -/
@[artikel "Wfsv" "12 lid 1 en 3; Regeling Wfsv 2.6a"]
def heffingskortingVolksverzekeringen (p : Parameters) (k : Kortingen) (pp : Premieplicht) :
    Euro :=
  pp.aow * heffingskortingAow p k + pp.anw * heffingskortingAnw p k
    + pp.wlz * heffingskortingWlz p k

/-- «gecombineerde heffingskorting: het gezamenlijke bedrag van de heffingskorting voor de
inkomstenbelasting, de heffingskorting voor de algemene ouderdomsverzekering, de heffingskorting
voor de nabestaandenverzekering en de heffingskorting voor de verzekering langdurige zorg»
(8.1 lid 1 d), before the cap of art. 8.8. The premium parts are those this person gets under
Wfsv art. 12: an AOW-age pensioner who pays no AOW premium all year gets
`deelMetAowDeel × 17,85/35,75 + deelZonderAowDeel`. -/
@[artikel "Wet IB 2001" "8.1 lid 1 d; Wfsv 12"]
def gecombineerdeHeffingskortingVoorMaximum (p : Parameters) (q : Persoon) : Euro :=
  heffingskortingInkomstenbelasting p (kortingen p q)
    + heffingskortingVolksverzekeringen p (kortingen p q) q.premieplicht

/-- «De gecombineerde heffingskorting bedraagt maximaal het bedrag van de gecombineerde
inkomensheffing.» `heffing` is the gecombineerde inkomensheffing of art. 8.1 lid 1 onderdeel b:
tax on box 1, 2 and 3 (after double-tax relief) plus the premium of Wfsv art. 10. -/
@[artikel "Wet IB 2001" "8.8"]
def gecombineerdeHeffingskorting (p : Parameters) (q : Persoon) (heffing : Euro) : Euro :=
  min (gecombineerdeHeffingskortingVoorMaximum p q) heffing

/-- What is due after the credits: the gecombineerde inkomensheffing minus the capped
gecombineerde heffingskorting (art. 2.7 lid 1 and Wfsv art. 9 together, with art. 8.8). Never
negative; the 8.9 increase for the lower-earning partner is separate
(`verhogingMinstverdienendePartner`). -/
@[artikel "Wet IB 2001" "2.7 lid 1 en 3, 8.8; Wfsv 9"]
def verschuldigd (p : Parameters) (q : Persoon) (heffing : Euro) : Euro :=
  heffing - gecombineerdeHeffingskorting p q heffing

/-- The income tax due. «wordt het ... berekende gezamenlijke bedrag, na toepassing van regelingen
ter voorkoming van dubbele belasting, verminderd met het bedrag van de heffingskorting voor de
inkomstenbelasting (artikel 8.3)» (2.7 lid 1 tweede volzin) and «Indien de belastingplichtige ook
premieplichtig is voor de volksverzekeringen en de ... heffingskorting voor de volksverzekeringen
niet volledig kan worden verrekend met de ... premie voor de volksverzekeringen, wordt het bedrag
van de verschuldigde inkomstenbelasting ... ook met dat niet verrekende deel verminderd.» (lid 3)
`belasting` = tax on the three boxes, `hkIB` = income-tax credit, `premie` = premium,
`hkVV` = premium credit.
Model choice: an offset ("verrekenen") cannot go below nil, so each subtraction stops at nil.
The text does not say "niet verder dan tot nihil" here; art. 8.8 caps the total credit at the
total levy, and with this choice the income tax plus the premium due is exactly
`max 0 (belasting + premie − (hkIB + hkVV))` (lemma `verschuldigd_som`). -/
@[artikel "Wet IB 2001" "2.7 lid 1 tweede volzin en lid 3"]
def verschuldigdeInkomstenbelasting (belasting hkIB premie hkVV : Euro) : Euro :=
  verminderdTotNihil (verminderdTotNihil belasting hkIB) (verminderdTotNihil hkVV premie)

/-- The premium due. «De verschuldigde premie voor de volksverzekeringen is de premie voor de
volksverzekeringen verminderd met de voor de premieplichtige toepasselijke heffingskorting voor de
volksverzekeringen.» (Wfsv 9 lid 1) and «Indien de premieplichtige ook belastingplichtig is voor
de inkomstenbelasting en de ... heffingskorting voor de inkomstenbelasting niet volledig kan worden
verrekend met de ... verschuldigde inkomstenbelasting ..., wordt het bedrag van de verschuldigde
premie voor de volksverzekeringen ook met dat niet verrekende deel verminderd.» (lid 2)
Same model choice as `verschuldigdeInkomstenbelasting`: offsets stop at nil. -/
@[artikel "Wfsv" "9 lid 1 en 2"]
def verschuldigdePremie (premie hkVV belasting hkIB : Euro) : Euro :=
  verminderdTotNihil (verminderdTotNihil premie hkVV) (verminderdTotNihil hkIB belasting)

/-! ## Art. 8.9: the lower-earning partner born before 1963 -/

/-- The toetsniveau of art. 8.9 lid 1: «het bedrag van de voor de belastingplichtige geldende
algemene heffingskorting (toetsniveau)». Model choice: the amount of art. 8.10 on the taxpayer's
own verzamelinkomen (reading (i) of the research notes). For a taxpayer at AOW age the text could
also mean the algemene heffingskorting without its AOW part (reading (ii), at most 1.555,32 in
2026, see `toetsniveauZonderAowDeel`). The text names the algemene heffingskorting, which art. 8.10
fixes for everyone, and the split of art. 8.3 to 8.7 and Wfsv art. 12 produces other credits
(the heffingskorting voor de inkomstenbelasting and voor de volksverzekeringen); hence (i). No
official source settles it. A consequence of (i) worth knowing: an AOW-age taxpayer whose credit
before the cap is below the art. 8.10 amount (no ouderenkorting left) and whose levy is lower
still can be raised by art. 8.9 above his own uncapped credit; under (ii) that cannot happen. -/
@[modelkeuze "toetsniveau art. 8.9: het volle bedrag van art. 8.10 (lezing i); open vraag"]
def toetsniveau (p : Parameters) (q : Persoon) : Euro :=
  algemeneHeffingskorting p q.verzamelinkomen

/-- Reading (ii) of the toetsniveau of art. 8.9: the part of the algemene heffingskorting that
counts in this taxpayer's gecombineerde heffingskorting (without the AOW part when no AOW premium
is due). Not the default; kept so both readings can be compared. -/
@[modelkeuze "alternatieve lezing (ii) van het toetsniveau van art. 8.9; niet de standaard"]
def toetsniveauZonderAowDeel (p : Parameters) (q : Persoon) : Euro :=
  let k : Kortingen := ⟨algemeneHeffingskorting p q.verzamelinkomen, 0, 0, 0, 0, 0, 0⟩
  heffingskortingInkomstenbelasting p k + heffingskortingVolksverzekeringen p k q.premieplicht

/-- «Indien ten aanzien van de belastingplichtige die geboren is vóór 1 januari 1963 de
gecombineerde heffingskorting door artikel 8.8 wordt beperkt tot een bedrag beneden het bedrag van
de voor de belastingplichtige geldende algemene heffingskorting (toetsniveau) wordt, indien de
belastingplichtige in het kalenderjaar gedurende meer dan zes maanden dezelfde partner heeft, de
gecombineerde heffingskorting daarna verhoogd tot het toetsniveau. De verhoging bedraagt echter
maximaal het bedrag van de door de partner verschuldigde gecombineerde inkomensheffing verminderd
met zijn gecombineerde heffingskorting.» (lid 1) «De verhoging van de gecombineerde
heffingskorting wordt verlaagd met het bedrag van de belastingvermindering volgens regelingen ter
voorkoming van dubbele belasting.» (lid 2)

Inputs: `geborenVoor1963`; `zelfdePartnerMeerDanZesMaanden` (with the death rule of lid 3);
`toetsniveau` (see `toetsniveau`); the taxpayer's own credit before the cap and own levy
(`korting`, `heffing`); the partner's levy and credit before the cap (`heffingPartner`,
`kortingPartner`); `vermindering` = the double-tax reduction of lid 2.
The increase is paid only if art. 8.8 actually cuts the credit (`heffing < korting`) to below the
toetsniveau. It is `toetsniveau − min korting heffing`, at most the partner's levy minus the
partner's capped credit, then reduced by `vermindering`.
Model choices: the lid 2 reduction is applied after the maximum of lid 1, in the order of the
text (reducing first and capping afterwards would give a larger increase whenever the partner's
room binds and there is a reduction); the increase does not go below nil after the lid 2 reduction (an increase cannot be
negative). Lid 2 does not say whose double-tax reduction is meant; it is an input. -/
@[artikel "Wet IB 2001" "8.9 lid 1 en 2"]
def verhogingMinstverdienendePartner (geborenVoor1963 zelfdePartnerMeerDanZesMaanden : Bool)
    (toetsniveau korting heffing heffingPartner kortingPartner vermindering : Euro) : Euro :=
  if geborenVoor1963 && zelfdePartnerMeerDanZesMaanden && decide (heffing < korting)
      && decide (min korting heffing < toetsniveau) then
    verminderdTotNihil
      (min (toetsniveau - min korting heffing) (heffingPartner - min kortingPartner heffingPartner))
      vermindering
  else 0

/-! ## Lemmas that the rest of the model relies on -/

/-- The four parts of the split add up to the standaardheffingskorting: splitting the credits
over tax and premiums neither creates nor loses money. -/
theorem som_delen (p : Parameters) (k : Kortingen) (hG : gecombineerdHeffingspercentage p ≠ 0)
    (hG' : gecombineerdHeffingspercentage p - p.premieAow ≠ 0) :
    heffingskortingInkomstenbelasting p k + heffingskortingAow p k + heffingskortingAnw p k
      + heffingskortingWlz p k = som k := by
  have e1 : p.tariefEersteSchijf + p.premieAow + p.premieAnw + p.premieWlz
      = gecombineerdHeffingspercentage p := rfl
  have e2 : p.tariefEersteSchijf + p.premieAnw + p.premieWlz
      = gecombineerdHeffingspercentage p - p.premieAow := by rw [← e1]; ring
  unfold heffingskortingInkomstenbelasting heffingskortingAow heffingskortingAnw
    heffingskortingWlz som deelMetAowDeel deelZonderAowDeel
  field_simp
  linear_combination (k.algemene + k.arbeid + k.combinatie + k.jonggehandicapten)
      * (gecombineerdHeffingspercentage p - p.premieAow) * e1
    + (k.ouderen + k.alleenstaandeOuderen + k.groeneBeleggingen)
      * gecombineerdHeffingspercentage p * e2

/-- For someone liable for all three premiums the whole year, the gecombineerde heffingskorting
before the cap equals the standaardheffingskorting, so the split does not change the total. -/
theorem voorMaximum_volledigPremieplichtig (p : Parameters) (q : Persoon)
    (hG : gecombineerdHeffingspercentage p ≠ 0)
    (hG' : gecombineerdHeffingspercentage p - p.premieAow ≠ 0)
    (h : q.premieplicht = ⟨1, 1, 1⟩) :
    gecombineerdeHeffingskortingVoorMaximum p q = standaardheffingskorting p q := by
  rw [standaardheffingskorting, ← som_delen p (kortingen p q) hG hG',
    gecombineerdeHeffingskortingVoorMaximum, heffingskortingVolksverzekeringen, h]
  ring

/-- Income tax due plus premium due is the total levy minus the total credit, never below nil:
how the credit is divided between tax and premium does not change what the taxpayer pays. -/
theorem verschuldigd_som (belasting hkIB premie hkVV : Euro) :
    verschuldigdeInkomstenbelasting belasting hkIB premie hkVV
      + verschuldigdePremie premie hkVV belasting hkIB
      = max 0 ((belasting + premie) - (hkIB + hkVV)) := by
  unfold verschuldigdeInkomstenbelasting verschuldigdePremie verminderdTotNihil
  simp only [max_def]
  split_ifs <;> linarith

/-- What is due after art. 8.8 is the levy minus the credit, or nil if the credit is larger. -/
theorem verschuldigd_eq (p : Parameters) (q : Persoon) (heffing : Euro) :
    verschuldigd p q heffing = max 0 (heffing - gecombineerdeHeffingskortingVoorMaximum p q) := by
  unfold verschuldigd gecombineerdeHeffingskorting
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-! ## Uitvoeringspraktijk: Belastingdienst rounding (not law)

The law has no rounding rule for credits, their split, the cap or the tax due in an assessment.
The Belastingdienst rounds to whole euros in the taxpayer's favour («Rond alle bedragen af op hele
euro's. U mag afronden in uw voordeel.», toelichting C-biljet 2025), and the wage-tax
Rekenvoorschriften 2026 §9.2 round the split factors to five decimals and each part up to whole
euros. These helpers reproduce official rounded figures in tests and are used nowhere else. -/

/-- Up to whole euros (credits, in the taxpayer's favour). -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def naarBovenAfgerond (x : Euro) : Euro := ⌈x⌉

/-- Down to whole euros (tax and premium, in the taxpayer's favour). -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def naarBenedenAfgerond (x : Euro) : Euro := ⌊x⌋

/-- Rounded half up ("rekenkundig") to `n` decimals. -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def rekenkundigAfgerond (n : ℕ) (x : ℚ) : ℚ := (⌊x * 10 ^ n + 1 / 2⌋ : ℚ) / 10 ^ n

/-- One part of a credit as the Rekenvoorschriften 2026 §9.2 compute it: the factor rounded half
up to five decimals, times the yearly amount, rounded up to whole euros («rond elk deel naar boven
af op hele euro's»). -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def deelAfgerond (factor bedrag : ℚ) : Euro :=
  naarBovenAfgerond (bedrag * rekenkundigAfgerond 5 factor)

/-- A credit percentage split the same way: each part rounded half up to three decimals of a
percent (five decimals of the fraction), then added. This is how the published AOW-age rates
(3,195%, 4,156%, ...) arise. -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def percentageDeelAfgerond (factor percentage : ℚ) : ℚ :=
  rekenkundigAfgerond 5 (percentage * rekenkundigAfgerond 5 factor)

end NlTax.Heffingskortingen
