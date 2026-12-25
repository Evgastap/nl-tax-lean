import NlTax.Basic

/-!
# Heffingskortingen (tax credits): Wet IB 2001 hoofdstuk 8, Wfsv art. 9 and 12

In this file, in the order of the statute
1. Each credit on its full amount (art. 8.10 to 8.19). The algemene heffingskorting and the
   ouderenkorting depend on the verzamelinkomen (art. 2.18), the arbeidskorting and the IACK on
   the arbeidsinkomen (art. 8.1 lid 1 e). Both incomes are inputs.
2. Their sum, the standaardheffingskorting (art. 8.2).
3. The split over the income tax and the three premiums in the ratio of the first-bracket rate
   and the premium percentages (art. 8.3 to 8.6). The ouderenkorting, the alleenstaande
   ouderenkorting and the korting voor groene beleggingen have no AOW part (art. 8.7).
4. A premium part counts only while the person is premieplichtig, in the year the AOW age is
   reached by whole months (Wfsv art. 10 lid 2 and 12, Regeling Wfsv art. 2.6a and 2.7).
5. The cap at the gecombineerde inkomensheffing (art. 8.8) and the offsets between tax and
   premium (art. 2.7 lid 3, Wfsv art. 9 lid 2).
6. The increase for the lower-earning partner born before 1963 (art. 8.9).

`p2025`, `p2026` and `p2027` hold the figures. Quotes and amounts in the other docstrings are those
of 2026, unless another year is named.

Left out
* What counts as arbeidsinkomen (art. 8.1 lid 1 e and lid 2). Through 2026 a WIA, WAO or Wajong
  benefit counted when the employer paid it out together with a wage. From 2027 it does not
  (Uitvoeringsregeling loonbelasting 2011 art. 9.4, as changed by Stcrt. 2026, 25913). The benefits
  of art. 8.1 lid 2 still count: those of the Wet arbeid en zorg, and those of the Ziektewet while
  the employment lasts.
* Part-year and non-resident taxpayers (art. 2.7 lid 1 derde volzin and lid 2, art. 8.9a).
* Double-tax relief; the art. 8.9 lid 2 reduction is an input.
* The minimum of art. 8.11 lid 2, second sentence (the arbeidskorting granted in the wage tax):
  it needs the payroll tables.
* Rounding. The law has none for credits in an assessment, so every function here is exact; the
  tests reproduce the Belastingdienst's whole-euro practice.

Open legal questions (the model's choice first)
* Art. 8.11 lid 2 c: the cap (2026: € 5.685) applies to c plus the sum of a and b after its own cap
  (€ 5.300), or before it (`arbeidskortingABC`).
* Art. 8.14a (IACK): with several partners in one year the taxpayer must earn less than each of
  them (`iackRecht`). Partners with equal incomes born on the same day: neither gets it.
* Art. 2.7 lid 3 and Wfsv art. 9 lid 2: each offset stops at nil.
* Art. 8.9 lid 2: the double-tax reduction comes after the lid 1 maximum, or before it. The law
  does not say whose reduction it is (`verhogingMinstverdienendePartner`).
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
70642 art. 1). Kept for comparison. -/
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

/-- The 2027 figures (Bijstellingsregeling, Stcrt. 2026, 43889, art. I onderdelen AA tot en met AF).
Algemene heffingskorting: «wordt ‘€ 3.115’ vervangen door ‘€ 3.164’», «‘6,340%’», «‘€ 30.910’»
(8.10 lid 2). Arbeidskorting: «‘8,273%’», «‘€ 1.029’»; «‘30,297%’», «‘€ 12.438’», «‘€ 5.400’»;
«‘1,869%’», «‘€ 26.865’», «‘€ 5.791’»; phase-out from «‘€ 47.784’» (8.11 lid 2). The three maxima
hold the € 17 extra of Belastingplan 2027 (Stb. 2026, 484, art. I onderdeel J). IACK from
«‘€ 6.336’» (8.14a); jonggehandicaptenkorting «€ 938»; ouderenkorting «€ 2.100» and «€ 46.718»;
alleenstaande ouderenkorting «€ 549». First-bracket rate 8,19% (art. 2.10 lid 1); premiums: Stcrt.
2026, 42053, and Stcrt. 2018, 70642.

The maximum of the IACK is € 2.927, not the € 3.079 the regulation writes into art. 8.14a lid 2:
Belastingplan 2024 (Stb. 2023, 499), art. IV onderdeel B, then lowers it, in 2027 by € 153 (Stcrt.
2026, 43889, art. VIII onderdeel A).
Model choice: 3.079 − 153 is 2.926. The regulation's own note says «Het maximumkortingsbedrag voor
de IACK per 1 januari 2027 bedraagt daarmee (na afronding) € 2.927», and the Belastingdienst uses
that. No consolidated text was online on 24 December 2026. -/
@[artikel "Wet IB 2001" "8.10-8.19 en 2.10 lid 1 (tekst 1-1-2027); Wfsv 11 (regelingen 2027)",
  modelkeuze "maximum IACK 2.927 volgens de toelichting; 3.079 - 153 geeft 2.926"]
def p2027 : Parameters where
  ahkBedrag := 3164
  ahkAfbouwgrens := 30910
  ahkAfbouwpercentage := pct 6.340
  akPercentageA := pct 8.273
  akMaximumA := 1029
  akGrensB := 12438
  akPercentageB := pct 30.297
  akMaximumB := 5400
  akGrensC := 26865
  akPercentageC := pct 1.869
  akMaximumC := 5791
  akAfbouwgrens := 47784
  akAfbouwpercentage := pct 6.51
  iackGrens := 6336
  iackPercentage := pct 11.45
  iackMaximum := 2927
  jgkBedrag := 938
  oukBedrag := 2100
  oukAfbouwgrens := 46718
  oukAfbouwpercentage := pct 15
  aokBedrag := 549
  groenPercentage := pct 0.1
  tariefEersteSchijf := pct 8.19
  premieAow := pct 17.90
  premieAnw := pct 0.10
  premieWlz := pct 9.65

/-! ## AOW age and premium liability -/

/-- Where the taxpayer stands towards the AOW age (pensioengerechtigde leeftijd, AOW art. 7a
lid 1) in the calendar year. The AOW age itself and the birth date that leads to it are outside
the model; the caller supplies the status.

Only the month matters for the premium and the credits (`premieplichtAowFractie`), and only the
start of the year for the zelfstandigenaftrek and the care costs (art. 3.76 lid 4, 6.19 lid 1 a:
«bij het begin van het kalenderjaar»). So someone who reaches the AOW age on 1 January counts as
having reached it before the year. -/
@[artikel "AOW" "7a lid 1"]
inductive AowStatus where
  /-- The AOW age is not reached by 31 December. -/
  | nietBereikt
  /-- The AOW age is reached in calendar month `maand + 1` (`0` is January, `11` December), after
  1 January. -/
  | bereiktIn (maand : Fin 12)
  /-- The AOW age was reached before the year, or on 1 January. -/
  | bereiktVoorHetJaar

/-- Whether the ouderenkorting applies: the AOW age is reached by 31 December.

«De ouderenkorting geldt voor de belastingplichtige die bij het einde van het kalenderjaar [...] de
pensioengerechtigde leeftijd, bedoeld in artikel 7a, eerste lid, van de Algemene Ouderdomswet,
heeft bereikt.» Model choice: tax liability lasts the whole year. -/
@[artikel "Wet IB 2001" "8.17 lid 1"]
def ouderenkortingGeldt : AowStatus → Bool
  | .nietBereikt => false
  | _ => true

/-- The part of the calendar year in which the person is premieplichtig for the AOW: the whole
year below the AOW age, no part of it past the AOW age, and in the year it is reached the whole
months before the month in which it is reached.

Wfsv art. 10 lid 2: «Tot de premie, bedoeld in het eerste lid, behoort met ingang van de eerste
dag van de maand waarin de verzekerde de pensioengerechtigde leeftijd [...] zal bereiken niet de
premie voor de algemene ouderdomsverzekering.» Regeling Wfsv art. 2.6a: «wordt de heffingskorting
[...] tijdsevenredig verminderd naar rato van de periode van premieplicht in het kalenderjaar»,
with a year of 360 days and months of 30 days (art. 2.7). Reaching the AOW age in month
`maand + 1` gives `maand / 12`.
The courts apply this month rule to the credits: Hof Arnhem-Leeuwarden 20 February 2024,
ECLI:NL:GHARL:2024:1290, r.o. 4.6 (AOW age on 18 June 2020: premieplicht ended on 1 June);
Rechtbank Noord-Nederland 29 August 2023, ECLI:NL:RBNNE:2023:3585, r.o. 5 («150/360 x 17,90%»);
Rechtbank Zeeland-West-Brabant 18 September 2025, ECLI:NL:RBZWB:2025:6274, r.o. 5.1. In none of
them did the parties dispute this point. -/
@[artikel "Wfsv" "10 lid 2; Regeling Wfsv 2.6a en 2.7"]
def premieplichtAowFractie : AowStatus → ℚ
  | .nietBereikt => 1
  | .bereiktIn maand => maand.val / 12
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
until the month of reaching the AOW age (`premieplichtAowFractie`). -/
@[modelkeuze "ingezetene: het hele jaar verzekerd voor Anw en Wlz, voor de AOW tot de AOW-leeftijd"]
def premieplichtIngezetene (a : AowStatus) : Premieplicht :=
  ⟨premieplichtAowFractie a, 1, 1⟩

/-! ## The credits on their full statutory amounts -/

/-- The algemene heffingskorting, which everyone gets, for a given verzamelinkomen.

«De algemene heffingskorting bedraagt € 3.115, verminderd, doch niet verder dan tot nihil, met
6,398% van het gedeelte van het verzamelinkomen dat meer bedraagt dan € 29.736.» (lid 2) In
2026 it reaches nil at 29.736 + 3.115 / 6,398% = 78.423,09, a little before the € 78.426 that the
Belastingdienst tables print. -/
@[artikel "Wet IB 2001" "8.10"]
def algemeneHeffingskorting (p : Parameters) (verzamelinkomen : Euro) : Euro :=
  verminderdTotNihil p.ahkBedrag
    (p.ahkAfbouwpercentage * voorZoverMeerDan verzamelinkomen p.ahkAfbouwgrens)

/-- Onderdeel a of the arbeidskorting: a percentage of the whole arbeidsinkomen, up to a maximum.

«a. 8,324% van het arbeidsinkomen met een maximum van € 996». -/
@[artikel "Wet IB 2001" "8.11 lid 2 a"]
def arbeidskortingA (p : Parameters) (arbeidsinkomen : Euro) : Euro :=
  min (p.akPercentageA * arbeidsinkomen) p.akMaximumA

/-- Onderdeel a and b together: a second percentage starts (2026: at € 11.965), and the sum is
capped.

«b. 31,009% van het arbeidsinkomen voor zover dat meer bedraagt dan € 11.965, waarbij de som van de
bedragen berekend op de voet van de onderdelen a en b niet meer bedraagt dan € 5.300». -/
@[artikel "Wet IB 2001" "8.11 lid 2 b"]
def arbeidskortingAB (p : Parameters) (arbeidsinkomen : Euro) : Euro :=
  min (arbeidskortingA p arbeidsinkomen
        + p.akPercentageB * voorZoverMeerDan arbeidsinkomen p.akGrensB) p.akMaximumB

/-- Onderdeel a, b and c together: a third percentage starts (2026: at € 25.845), and the sum is
capped.

«c. 1,950% van het arbeidsinkomen voor zover dat meer bedraagt dan € 25.845, waarbij de som van de
bedragen berekend op de voet van de onderdelen a, b en c niet meer bedraagt dan € 5.685».
Model choice: the cap applies to c plus the already capped sum of a and b. The other reading (a
plus the uncapped b) would reach € 5.685 at 27.012,97 and make the € 5.300 cap pointless; the
Belastingdienst table («€ 5.300 + 1,950% x (arbeidsinkomen - € 25.845)») uses this one. -/
@[artikel "Wet IB 2001" "8.11 lid 2 c"]
def arbeidskortingABC (p : Parameters) (arbeidsinkomen : Euro) : Euro :=
  min (arbeidskortingAB p arbeidsinkomen
        + p.akPercentageC * voorZoverMeerDan arbeidsinkomen p.akGrensC) p.akMaximumC

/-- The arbeidskorting for someone with the given arbeidsinkomen: it builds up in three steps
(onderdeel a, b and c) and shrinks again above a limit (2026: € 45.592, 2027: € 47.784).

«De arbeidskorting bedraagt: a. [...] vermeerderd met: b. [...] alsmede vermeerderd met: c. [...] en
verminderd, doch niet verder dan tot nihil, met: d. 6,51% van het arbeidsinkomen voor zover dat meer
bedraagt dan € 45.592.» (lid 2, eerste volzin)
Model choices: the second sentence of lid 2 (at least the arbeidskorting granted in the wage tax,
up to that same limit) is left out, as it needs the payroll tables. A negative
arbeidsinkomen gives nil. -/
@[artikel "Wet IB 2001" "8.11 lid 1 en lid 2 eerste volzin"]
def arbeidskorting (p : Parameters) (arbeidsinkomen : Euro) : Euro :=
  verminderdTotNihil (arbeidskortingABC p arbeidsinkomen)
    (p.akAfbouwpercentage * voorZoverMeerDan arbeidsinkomen p.akAfbouwgrens)

/-- A partner of the taxpayer in the calendar year (or a person treated as partner by art. 8.14a
lid 5), as far as it matters for the IACK. -/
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

/-- Whether the taxpayer's arbeidsinkomen is lower than this partner's, or equal while the taxpayer
is the older one.

«c. [...] indien hij wel een partner heeft, hij in het kalenderjaar een lager arbeidsinkomen heeft
dan zijn partner.» (lid 1) «Indien het arbeidsinkomen van de belastingplichtige in het kalenderjaar
gelijk is aan dat van zijn partner, geldt de inkomensafhankelijke combinatiekorting alleen voor de
oudste belastingplichtige.» (lid 3) -/
@[artikel "Wet IB 2001" "8.14a lid 1 c en lid 3"]
def lagerArbeidsinkomenDan (arbeidsinkomen : Euro) (q : IackPartner) : Bool :=
  decide (arbeidsinkomen < q.arbeidsinkomen)
    || (decide (arbeidsinkomen = q.arbeidsinkomen) && q.belastingplichtigIsOudste)

/-- Whether a parent has a right to the IACK: enough arbeidsinkomen, a child under 12 in the
household, and an arbeidsinkomen lower than the partner's (or no partner).

«De inkomensafhankelijke combinatiekorting geldt voor de belastingplichtige indien: a. hij een
arbeidsinkomen heeft dat meer bedraagt dan € 6.239; b. in het kalenderjaar gedurende ten minste zes
maanden een kind dat bij de aanvang van het kalenderjaar de leeftijd van 12 jaar niet heeft bereikt
tot hetzelfde huishouden als de belastingplichtige behoort; en c. hij in het kalenderjaar geen
partner heeft, dan wel indien hij wel een partner heeft, hij in het kalenderjaar een lager
arbeidsinkomen heeft dan zijn partner.» (lid 1)
`kind` is condition b, decided outside the model (with the co-parenting rule of lid 1 and the death
rule of lid 4). `partners` lists everyone who was a partner at some time in the year, including
those equated by lid 5.
Model choice: with more than one partner in a year the text does not say which one counts; the
taxpayer must be lower than each of them, as in the Belastingdienst's two-partner example (Fiscale
informatie 2026 §21.6.3). -/
@[artikel "Wet IB 2001" "8.14a lid 1 en lid 3"]
def iackRecht (p : Parameters) (arbeidsinkomen : Euro) (kind : Bool)
    (partners : List IackPartner) : Bool :=
  decide (p.iackGrens < arbeidsinkomen) && kind
    && partners.all (lagerArbeidsinkomenDan arbeidsinkomen)

/-- The IACK right with the policy approval for a short partnership: a partner of less than six
months does not count. Policy, not law.

Besluit heffingskortingen (Stcrt. 2024, 38558) §3.1 approves under the hardship clause «dat de
belastingplichtige die in het kalenderjaar een hoger arbeidsinkomen heeft dan zijn (voor een
gedeelte van het jaar) fiscaal partner, toch in aanmerking kan komen voor de inkomensafhankelijke
combinatiekorting», on condition «In het kalenderjaar is sprake van een kortstondig fiscaal
partnerschap (minder dan zes maanden).» Partners marked `kortstondig` are left out of condition c.
-/
@[modelkeuze "beleid, geen wet: Besluit heffingskortingen 2024 par. 3.1 (kortstondig partnerschap)"]
def iackRechtMetGoedkeuring (p : Parameters) (arbeidsinkomen : Euro) (kind : Bool)
    (partners : List IackPartner) : Bool :=
  iackRecht p arbeidsinkomen kind (partners.filter (fun q => !q.kortstondig))

/-- The inkomensafhankelijke combinatiekorting (IACK) for a given arbeidsinkomen; nil without the
right to it (`iackRecht`).

«De inkomensafhankelijke combinatiekorting bedraagt 11,45% van het arbeidsinkomen, voor zover dat
bij de belastingplichtige meer beloopt dan € 6.239, doch niet meer dan € 3.032.» In 2026 the
maximum is reached at 6.239 + 3.032 / 11,45% = 32.719,35. -/
@[artikel "Wet IB 2001" "8.14a lid 2"]
def inkomensafhankelijkeCombinatiekorting (p : Parameters) (arbeidsinkomen : Euro)
    (recht : Bool) : Euro :=
  if recht then min (p.iackPercentage * voorZoverMeerDan arbeidsinkomen p.iackGrens) p.iackMaximum
  else 0

/-- Whether the jonggehandicaptenkorting applies: a Wajong entitlement in the year and no
ouderenkorting.

«De jonggehandicaptenkorting geldt voor de belastingplichtige die in het kalenderjaar op grond van
de Wet arbeidsongeschiktheidsvoorziening jonggehandicapten recht heeft op toekenning van een
uitkering of op arbeidsondersteuning, tenzij voor hem de ouderenkorting geldt.» The exclusion looks
at whether the ouderenkorting applies, not at its amount. -/
@[artikel "Wet IB 2001" "8.16a lid 1"]
def jonggehandicaptenkortingGeldt (wajong : Bool) (a : AowStatus) : Bool :=
  wajong && !ouderenkortingGeldt a

/-- The jonggehandicaptenkorting, a fixed amount: «De jonggehandicaptenkorting bedraagt € 923.»
`geldt` comes from `jonggehandicaptenkortingGeldt`. -/
@[artikel "Wet IB 2001" "8.16a lid 2"]
def jonggehandicaptenkorting (p : Parameters) (geldt : Bool) : Euro :=
  if geldt then p.jgkBedrag else 0

/-- The ouderenkorting for a given verzamelinkomen, for someone to whom it applies
(`ouderenkortingGeldt`).

«De ouderenkorting bedraagt € 2.067, verminderd, doch niet verder dan tot nihil, met 15% van het
verzamelinkomen voor zover dat meer bedraagt dan € 46.002.» It reaches nil at exactly 59.782. -/
@[artikel "Wet IB 2001" "8.17 lid 2"]
def ouderenkorting (p : Parameters) (verzamelinkomen : Euro) : Euro :=
  verminderdTotNihil p.oukBedrag
    (p.oukAfbouwpercentage * voorZoverMeerDan verzamelinkomen p.oukAfbouwgrens)

/-- The alleenstaande ouderenkorting, a fixed amount for someone with a right to the AOW pension for
a single person.

«De alleenstaande ouderenkorting geldt voor de belastingplichtige indien hij in het kalenderjaar in
aanmerking komt voor een uitkering als bedoeld in artikel 9, eerste lid, onderdeel a, van de
Algemene Ouderdomswet, of daarvoor in aanmerking zou komen indien hij zou voldoen aan de voorwaarde
van artikel 7, eerste lid, onderdeel b, van de Algemene Ouderdomswet.» (lid 1) «De alleenstaande
ouderenkorting bedraagt € 540.» (lid 2) `geldt` is the lid 1 condition, decided under the AOW and
not under the tax partner rule. -/
@[artikel "Wet IB 2001" "8.18"]
def alleenstaandeOuderenkorting (p : Parameters) (geldt : Bool) : Euro :=
  if geldt then p.aokBedrag else 0

/-- The credit for green investments: 0,1% of the part of them that box 3 exempts.

«De korting voor groene beleggingen bedraagt 0,1% van het bedrag dat ingevolge artikel 5.13 op de
peildatum is vrijgesteld.» `vrijgesteld` is the taxpayer's own part of that exemption; its cap and
the split between partners are applied before this function. -/
@[artikel "Wet IB 2001" "8.19 lid 2"]
def kortingGroeneBeleggingen (p : Parameters) (vrijgesteld : Euro) : Euro :=
  p.groenPercentage * vrijgesteld

/-! ## One taxpayer -/

/-- What chapter 8 needs to know about one taxpayer for one calendar year. Everything decided by
other parts of the law is an input. The premium liability defaults to that of a resident
(`premieplichtIngezetene`); override it for partial insurance. -/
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
the split and the cap. The alleenstaande ouderenkorting also needs the AOW age reached by the end
of the year: art. 8.18 lid 1 needs a right to the pension of art. 9 lid 1 a AOW, and its fiction
waives only art. 7 lid 1 b AOW, not art. 7 lid 1 a («de pensioengerechtigde leeftijd heeft
bereikt»). -/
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

/-- The sum of the seven credits: «De standaardheffingskorting is het gezamenlijke bedrag van: a. de
algemene heffingskorting (artikel 8.10); b. de arbeidskorting (artikel 8.11); [...] e. de
inkomensafhankelijke combinatiekorting (artikel 8.14a); [...] i. de jonggehandicaptenkorting
(artikel 8.16a); j. de ouderenkorting (artikel 8.17); k. de alleenstaande ouderenkorting (artikel
8.18), en l. de korting voor groene beleggingen (artikel 8.19).» -/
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

/-- The percentage used to split the credits: the first-bracket rate plus the three premium
percentages, 35,75% in 2026, for everyone, also for those who pay no AOW premium.

«gecombineerd heffingspercentage: de som van het belastingtarief eerste schijf en de [...]
vastgestelde premiepercentages voor de algemene ouderdomsverzekering, de nabestaandenverzekering en
de verzekering langdurige zorg». -/
@[artikel "Wet IB 2001" "8.1 lid 1 c"]
def gecombineerdHeffingspercentage (p : Parameters) : ℚ :=
  p.tariefEersteSchijf + p.premieAow + p.premieAnw + p.premieWlz

/-- The credits that have an AOW part: the algemene heffingskorting, the arbeidskorting, the IACK
and the jonggehandicaptenkorting (all credits of art. 8.2 except the three named in art. 8.7). -/
@[artikel "Wet IB 2001" "8.3-8.6 (deel buiten art. 8.7)"]
def deelMetAowDeel (k : Kortingen) : Euro :=
  k.algemene + k.arbeid + k.combinatie + k.jonggehandicapten

/-- The credits without an AOW part: «het deel van de standaardheffingskorting dat op de
ouderenkorting, de alleenstaande ouderenkorting, of de korting voor groene beleggingen betrekking
heeft». -/
@[artikel "Wet IB 2001" "8.7"]
def deelZonderAowDeel (k : Kortingen) : Euro :=
  k.ouderen + k.alleenstaandeOuderen + k.groeneBeleggingen

/-- The part of the credits that comes off the income tax: in 2026 8,10/35,75 of the credits with an
AOW part plus 8,10/17,85 of the others.

«De heffingskorting voor de inkomstenbelasting is het deel van de standaardheffingskorting dat tot
de standaardheffingskorting in dezelfde verhouding staat als het belastingtarief eerste schijf staat
tot het gecombineerde heffingspercentage.» (8.3) For the ouderenkorting, the alleenstaande
ouderenkorting and the korting voor groene beleggingen «wordt het gecombineerde heffingspercentage
verminderd met het [...] voor de algemene ouderdomsverzekering vastgestelde premiepercentage.»
(8.7) -/
@[artikel "Wet IB 2001" "8.3 en 8.7"]
def heffingskortingInkomstenbelasting (p : Parameters) (k : Kortingen) : Euro :=
  deelMetAowDeel k * (p.tariefEersteSchijf / gecombineerdHeffingspercentage p)
    + deelZonderAowDeel k
      * (p.tariefEersteSchijf / (gecombineerdHeffingspercentage p - p.premieAow))

/-- The part of the credits that comes off the AOW premium: 17,90/35,75 of the credits with an AOW
part in 2026, nothing of the others.

«De heffingskorting voor de algemene ouderdomsverzekering is het deel van de
standaardheffingskorting dat tot de standaardheffingskorting in dezelfde verhouding staat als het
[...] premiepercentage voor de algemene ouderdomsverzekering staat tot het gecombineerde
heffingspercentage.» (8.4) For the credits named in art. 8.7 that part is set «op nihil». -/
@[artikel "Wet IB 2001" "8.4 en 8.7"]
def heffingskortingAow (p : Parameters) (k : Kortingen) : Euro :=
  deelMetAowDeel k * (p.premieAow / gecombineerdHeffingspercentage p)

/-- The part of the credits that comes off the Anw premium, worked out like the income-tax part
(`heffingskortingInkomstenbelasting`) with the Anw percentage.

«De heffingskorting voor de nabestaandenverzekering is het deel van de standaardheffingskorting dat
tot de standaardheffingskorting in dezelfde verhouding staat als het [...] premiepercentage voor de
nabestaandenverzekering staat tot het gecombineerde heffingspercentage.» (8.5) -/
@[artikel "Wet IB 2001" "8.5 en 8.7"]
def heffingskortingAnw (p : Parameters) (k : Kortingen) : Euro :=
  deelMetAowDeel k * (p.premieAnw / gecombineerdHeffingspercentage p)
    + deelZonderAowDeel k * (p.premieAnw / (gecombineerdHeffingspercentage p - p.premieAow))

/-- The part of the credits that comes off the Wlz premium, worked out like the income-tax part
(`heffingskortingInkomstenbelasting`) with the Wlz percentage.

«De heffingskorting voor de verzekering langdurige zorg is het deel van de standaardheffingskorting
dat tot de standaardheffingskorting in dezelfde verhouding staat als het [...] premiepercentage voor
de verzekering langdurige zorg staat tot het gecombineerde heffingspercentage.» (8.6) -/
@[artikel "Wet IB 2001" "8.6 en 8.7"]
def heffingskortingWlz (p : Parameters) (k : Kortingen) : Euro :=
  deelMetAowDeel k * (p.premieWlz / gecombineerdHeffingspercentage p)
    + deelZonderAowDeel k * (p.premieWlz / (gecombineerdHeffingspercentage p - p.premieAow))

/-- The part of the credits that comes off the premiums: each premium part counts only for the part
of the year in which the person is premieplichtig for that insurance (1 = whole year, 0 = not at
all).

«De heffingskorting voor de volksverzekeringen is de som van: a. indien betrokkene premieplichtig is
voor de algemene ouderdomsverzekering: de [...] heffingskorting voor de algemene
ouderdomsverzekering; b. [...]; c. [...]» (Wfsv 12 lid 1) and for part of the year «wordt de
heffingskorting [...] tijdsevenredig verminderd naar rato van de periode van premieplicht in het
kalenderjaar» (Regeling Wfsv 2.6a). -/
@[artikel "Wfsv" "12 lid 1 en 3; Regeling Wfsv 2.6a"]
def heffingskortingVolksverzekeringen (p : Parameters) (k : Kortingen) (pp : Premieplicht) :
    Euro :=
  pp.aow * heffingskortingAow p k + pp.anw * heffingskortingAnw p k
    + pp.wlz * heffingskortingWlz p k

/-- All the credits this person gets, before the cap of art. 8.8: the income-tax part plus the
premium parts. Someone who pays no AOW premium all year gets 17,85/35,75 of the credits with an AOW
part and the whole of the others.

«gecombineerde heffingskorting: het gezamenlijke bedrag van de heffingskorting voor de
inkomstenbelasting, de heffingskorting voor de algemene ouderdomsverzekering, de heffingskorting
voor de nabestaandenverzekering en de heffingskorting voor de verzekering langdurige zorg» (8.1 lid
1 d). -/
@[artikel "Wet IB 2001" "8.1 lid 1 d; Wfsv 12"]
def gecombineerdeHeffingskortingVoorMaximum (p : Parameters) (q : Persoon) : Euro :=
  heffingskortingInkomstenbelasting p (kortingen p q)
    + heffingskortingVolksverzekeringen p (kortingen p q) q.premieplicht

/-- The credits after the cap: never more than the levy.

«De gecombineerde heffingskorting bedraagt maximaal het bedrag van de gecombineerde
inkomensheffing.» `heffing` is the gecombineerde inkomensheffing of art. 8.1 lid 1 b: tax on box 1,
2 and 3 (after double-tax relief) plus the premium of Wfsv art. 10. -/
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

/-- The income tax due: the tax minus the income-tax credit, and minus what is left of the premium
credit after the premium.

«wordt het [...] gezamenlijke bedrag [...] verminderd met het bedrag van de heffingskorting voor de
inkomstenbelasting» (2.7 lid 1 tweede volzin) and «Indien de belastingplichtige ook premieplichtig
is voor de volksverzekeringen en de [...] heffingskorting voor de volksverzekeringen niet volledig
kan worden verrekend met de [...] premie voor de volksverzekeringen, wordt het bedrag van de
verschuldigde inkomstenbelasting [...] ook met dat niet verrekende deel verminderd.» (lid 3)
`belasting` is the tax on the three boxes, `hkIB` the income-tax credit, `premie` the premium and
`hkVV` the premium credit. Model choice: an offset ("verrekenen") stops at nil, though the text does
not say "niet verder dan tot nihil" here. -/
@[artikel "Wet IB 2001" "2.7 lid 1 tweede volzin en lid 3"]
def verschuldigdeInkomstenbelasting (belasting hkIB premie hkVV : Euro) : Euro :=
  verminderdTotNihil (verminderdTotNihil belasting hkIB) (verminderdTotNihil hkVV premie)

/-- The premium due: the premium minus the premium credit, and minus what is left of the income-tax
credit after the tax.

«De verschuldigde premie voor de volksverzekeringen is de premie voor de volksverzekeringen
verminderd met de [...] heffingskorting voor de volksverzekeringen.» (Wfsv 9 lid 1) and «Indien de
premieplichtige ook belastingplichtig is voor de inkomstenbelasting en de [...] heffingskorting voor
de inkomstenbelasting niet volledig kan worden verrekend met de [...] verschuldigde
inkomstenbelasting [...], wordt het bedrag van de verschuldigde premie voor de volksverzekeringen
ook met dat niet verrekende deel verminderd.» (lid 2) Model choice: offsets stop at nil, as in
`verschuldigdeInkomstenbelasting`. -/
@[artikel "Wfsv" "9 lid 1 en 2"]
def verschuldigdePremie (premie hkVV belasting hkIB : Euro) : Euro :=
  verminderdTotNihil (verminderdTotNihil premie hkVV) (verminderdTotNihil hkIB belasting)

/-! ## Art. 8.9: the lower-earning partner born before 1963 -/

/-- The toetsniveau of art. 8.9: the part of the algemene heffingskorting that counts in this
taxpayer's own credit. Someone past the AOW age has no AOW part of it, and in the year the AOW age
is reached only the AOW part of the months of premieplicht (Wfsv art. 12).

«het bedrag van de voor de belastingplichtige geldende algemene heffingskorting (toetsniveau)»
(lid 1). The courts compute it without the lost AOW part: Hof Arnhem-Leeuwarden 11 May 2021,
ECLI:NL:GHARL:2021:4512, r.o. 4.7 (€ 1.795 of the full € 2.254 of 2017); Rechtbank
Zeeland-West-Brabant 18 September 2025, ECLI:NL:RBZWB:2025:6274, r.o. 5.2-5.3 (€ 2.074 of the full
€ 2.888 of 2022). Both cases are on earlier texts of art. 8.9, and the parties did not dispute this
point. -/
@[artikel "Wet IB 2001" "8.9 lid 1 (toetsniveau); Wfsv 12"]
def toetsniveau (p : Parameters) (q : Persoon) : Euro :=
  let k : Kortingen := ⟨algemeneHeffingskorting p q.verzamelinkomen, 0, 0, 0, 0, 0, 0⟩
  heffingskortingInkomstenbelasting p k + heffingskortingVolksverzekeringen p k q.premieplicht

/-- What the Belastingdienst pays out to a lower-earning partner born before 1963 whose own levy is
too small for his algemene heffingskorting: up to the `toetsniveau`, as far as the other partner
still has tax and premium to pay after credits.

«Indien ten aanzien van de belastingplichtige die geboren is vóór 1 januari 1963 de gecombineerde
heffingskorting door artikel 8.8 wordt beperkt tot een bedrag beneden [...] (toetsniveau) wordt,
indien de belastingplichtige in het kalenderjaar gedurende meer dan zes maanden dezelfde partner
heeft, de gecombineerde heffingskorting daarna verhoogd tot het toetsniveau. De verhoging bedraagt
echter maximaal het bedrag van de door de partner verschuldigde gecombineerde inkomensheffing
verminderd met zijn gecombineerde heffingskorting.» (lid 1) «De verhoging van de gecombineerde
heffingskorting wordt verlaagd met het bedrag van de belastingvermindering volgens regelingen ter
voorkoming van dubbele belasting.» (lid 2)

`korting` and `heffing` are the taxpayer's own credit before the cap and levy, `heffingPartner` and
`kortingPartner` the partner's, `vermindering` the double-tax reduction of lid 2, and
`zelfdePartnerMeerDanZesMaanden` includes the death rule of lid 3. Nothing is paid out when the levy
covers the credit.
Model choices: the lid 2 reduction comes after the lid 1 maximum, in the order of the text; the
other order gives a larger increase when the partner's room is the limit. Lid 2 does not say whose
double-tax reduction is meant, so it is an input. -/
@[artikel "Wet IB 2001" "8.9 lid 1 en 2"]
def verhogingMinstverdienendePartner (geborenVoor1963 zelfdePartnerMeerDanZesMaanden : Bool)
    (toetsniveau korting heffing heffingPartner kortingPartner vermindering : Euro) : Euro :=
  if geborenVoor1963 && zelfdePartnerMeerDanZesMaanden && decide (heffing < korting)
      && decide (min korting heffing < toetsniveau) then
    verminderdTotNihil
      (min (toetsniveau - min korting heffing) (heffingPartner - min kortingPartner heffingPartner))
      vermindering
  else 0

/-! ## Helpers: lemmas the rest of the model uses -/

/-- The four parts of the split add up to the standaardheffingskorting: splitting the credits
over tax and premiums neither creates nor loses money. -/
lemma som_delen (p : Parameters) (k : Kortingen) (hG : gecombineerdHeffingspercentage p ≠ 0)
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
lemma voorMaximum_volledigPremieplichtig (p : Parameters) (q : Persoon)
    (hG : gecombineerdHeffingspercentage p ≠ 0)
    (hG' : gecombineerdHeffingspercentage p - p.premieAow ≠ 0)
    (h : q.premieplicht = ⟨1, 1, 1⟩) :
    gecombineerdeHeffingskortingVoorMaximum p q = standaardheffingskorting p q := by
  rw [standaardheffingskorting, ← som_delen p (kortingen p q) hG hG',
    gecombineerdeHeffingskortingVoorMaximum, heffingskortingVolksverzekeringen, h]
  ring

/-- Income tax due plus premium due is the total levy minus the total credit, never below nil:
how the credit is divided between tax and premium does not change what the taxpayer pays. -/
lemma verschuldigd_som (belasting hkIB premie hkVV : Euro) :
    verschuldigdeInkomstenbelasting belasting hkIB premie hkVV
      + verschuldigdePremie premie hkVV belasting hkIB
      = max 0 ((belasting + premie) - (hkIB + hkVV)) := by
  unfold verschuldigdeInkomstenbelasting verschuldigdePremie verminderdTotNihil
  simp only [max_def]
  split_ifs <;> linarith

/-- What is due after art. 8.8 is the levy minus the credit, or nil if the credit is larger. -/
lemma verschuldigd_eq (p : Parameters) (q : Persoon) (heffing : Euro) :
    verschuldigd p q heffing = max 0 (heffing - gecombineerdeHeffingskortingVoorMaximum p q) := by
  unfold verschuldigd gecombineerdeHeffingskorting
  simp only [min_def, max_def]
  split_ifs <;> linarith

end NlTax.Heffingskortingen
