import NlTax.Box1.Tarief

/-!
# Tests: box 1 tariff and premiums against official figures

Every `example` is checked by the kernel (`decide +kernel`). Source keys `[S..]`, test ids `T..`
and error ids `E..` are those of `(working notes, not published)`; the tariff notes are
`(working notes, not published)`.

Exact values come from the statute functions. When the official figure is a rounded number, the
test applies a practice helper (`heleEuroNaarBeneden`, `heleEuroNaarBoven`, `…Afgerond`), which
is Belastingdienst practice and not law. Official figures that the statute does not give are kept
as comments with the exact gap and a diagnosis, next to a kernel-checked statement of what the
statute gives.

Groups:
1. Kolom III as printed (observation about Belastingplan 2026 art. XLVI)
2. Combined bracket-1 rates [S1], [S2], [S11]
3. Bracket-1 rate in the year the AOW age is reached [S1], [S2], [S53]
4. Maximum premiums [S5], [S18] T05, the 2025 worksheet [S20]
5. The 2025 worksheet's bracket caps [S20]
6. Tariefsaanpassing: Kamerstuk 35 026 nr. 13, T26, T21, T21b
7. Part-year insurance T04 [S17]
8. 2027 worked examples T01, T02, T03 [S14], [S1]
9. Wage-tax table cross-check [S10]
10. Exact values from the verified notes (not official figures)
-/

namespace NlTax.Box1.Tests

open NlTax.Box1

/-! ## Test-only parameters -/

/-- The 2027 table of art. 2.10 lid 1 as adopted in Belastingplan 2027 (EK 37 022, A, art. I
onderdeel A), with the lid 2 percentage that art. 10.2a gives (49,50 − 38,02 = 11,48). Adopted by
the Eerste Kamer on 15 December 2026; no Staatsblad publication found on 19 December 2026, and the
regulation that writes 11,48% into lid 2 was not found. Used only for the 2027 examples.

«- | € 39.337 | - | 8,19%»
«€ 39.337 | € 80.819 | € 3.221 | 38,02%»
«€ 80.819 | - | € 18.992 | 49,50%» -/
@[modelkeuze "Belastingplan 2027 aangenomen, niet in Staatsblad gevonden; alleen voor tests"]
def tarief2027Aangenomen : Tariefparameters where
  grensEersteSchijf := 39337
  grensTweedeSchijf := 80819
  bedragTweedeSchijf := 3221
  bedragDerdeSchijf := 18992
  percentageEersteSchijf := pct 8.19
  percentageTweedeSchijf := pct 38.02
  percentageDerdeSchijf := pct 49.50
  percentageTariefsaanpassing := pct 11.48

/-- The 2027 table of art. 2.10a lid 1 as adopted (EK 37 022, A, art. I onderdeel B); same status
as `tarief2027Aangenomen`.

«- | € 41.763 | - | 8,19%»
«€ 41.763 | € 80.819 | € 3.420 | 38,02%»
«€ 80.819 | - | € 18.269 | 49,50%» -/
@[modelkeuze "Belastingplan 2027 aangenomen, niet in Staatsblad gevonden; alleen voor tests"]
def tarief2027Voor1946Aangenomen : Tariefparameters where
  grensEersteSchijf := 41763
  grensTweedeSchijf := 80819
  bedragTweedeSchijf := 3420
  bedragDerdeSchijf := 18269
  percentageEersteSchijf := pct 8.19
  percentageTweedeSchijf := pct 38.02
  percentageDerdeSchijf := pct 49.50
  percentageTariefsaanpassing := pct 11.48

/-- 2027 box 1 parameters: the adopted tables with the 2027 premium percentages (which are law). -/
@[modelkeuze "Belastingplan 2027 aangenomen, niet in Staatsblad gevonden; alleen voor tests"]
def jaar2027Aangenomen : Jaarparameters where
  tarief := tarief2027Aangenomen
  tariefVoor1946 := tarief2027Voor1946Aangenomen
  premies := premies2027

/-- Rounding half up to hundredths of a percent, as the Belastingdienst "Box 1" page [S1] does for
the 2026 and 2027 AOW-year rates. Not law (Regeling Wfsv art. 2.6 says down); used only to show
where that page's figures come from (E2). -/
@[modelkeuze "afronding half naar boven van pagina [S1]; geen wettelijke regel, alleen diagnose E2"]
def afgerondOpHonderdstenHalfNaarBoven (r : ℚ) : ℚ :=
  (⌊r * 10000 + 1 / 2⌋ : ℚ) / 10000

/-! ## 1. Kolom III as printed

Observation (testcases.md 1.1, tarief.md 2.2): each printed kolom III amount is the statute's own
tax at the boundary below it, rounded down to whole euros. Belastingplan 2026 art. XLVI does not
mention rounding, so the module uses the printed amounts and these checks only confirm them. -/

-- Art. 2.10 (2026): 3.149 = ⌊8,10% × 38.883⌋ and 18.001 = ⌊3.149 + 37,56% × 39.543⌋.
example : belastingWerkEnWoning tarief2026 38883 = 3149.523 := by decide +kernel
example : heleEuroNaarBeneden (belastingWerkEnWoning tarief2026 38883)
    = tarief2026.bedragTweedeSchijf := by decide +kernel
example : belastingWerkEnWoning tarief2026 78426 = 18001.3508 := by decide +kernel
example : heleEuroNaarBeneden (belastingWerkEnWoning tarief2026 78426)
    = tarief2026.bedragDerdeSchijf := by decide +kernel
-- Art. 2.10a (2026): 3.330 and 17.341.
example : belastingWerkEnWoning tarief2026Voor1946 41123 = 3330.963 := by decide +kernel
example : heleEuroNaarBeneden (belastingWerkEnWoning tarief2026Voor1946 41123)
    = tarief2026Voor1946.bedragTweedeSchijf := by decide +kernel
example : belastingWerkEnWoning tarief2026Voor1946 78426 = 17341.0068 := by decide +kernel
example : heleEuroNaarBeneden (belastingWerkEnWoning tarief2026Voor1946 78426)
    = tarief2026Voor1946.bedragDerdeSchijf := by decide +kernel
-- Art. 2.10 and 2.10a (2025): 3.140, 17.523, 3.309, 16.919.
example : heleEuroNaarBeneden (belastingWerkEnWoning tarief2025 38441)
    = tarief2025.bedragTweedeSchijf := by decide +kernel
example : heleEuroNaarBeneden (belastingWerkEnWoning tarief2025 76817)
    = tarief2025.bedragDerdeSchijf := by decide +kernel
example : heleEuroNaarBeneden (belastingWerkEnWoning tarief2025Voor1946 40502)
    = tarief2025Voor1946.bedragTweedeSchijf := by decide +kernel
example : heleEuroNaarBeneden (belastingWerkEnWoning tarief2025Voor1946 76817)
    = tarief2025Voor1946.bedragDerdeSchijf := by decide +kernel
-- The same holds for the adopted 2027 tables (testcases.md 1.1, 2027 status).
example : heleEuroNaarBeneden (belastingWerkEnWoning tarief2027Aangenomen 39337)
    = tarief2027Aangenomen.bedragTweedeSchijf := by decide +kernel
example : heleEuroNaarBeneden (belastingWerkEnWoning tarief2027Aangenomen 80819)
    = tarief2027Aangenomen.bedragDerdeSchijf := by decide +kernel
example : heleEuroNaarBeneden (belastingWerkEnWoning tarief2027Voor1946Aangenomen 41763)
    = tarief2027Voor1946Aangenomen.bedragTweedeSchijf := by decide +kernel
example : heleEuroNaarBeneden (belastingWerkEnWoning tarief2027Voor1946Aangenomen 80819)
    = tarief2027Voor1946Aangenomen.bedragDerdeSchijf := by decide +kernel
-- So the table drops by 0,523 just above 38.883 (tarief.md 2.2): T(38.884) < T(38.883).
example : belastingWerkEnWoning tarief2026 38884 = 3149.3756 := by decide +kernel
example : belastingWerkEnWoning tarief2026 38884 < belastingWerkEnWoning tarief2026 38883 := by
  decide +kernel
-- Art. 10.2a: the lid 2 percentage is the third minus the second percentage of kolom IV.
example : tarief2026.percentageTariefsaanpassing
    = tarief2026.percentageDerdeSchijf - tarief2026.percentageTweedeSchijf := by decide +kernel
example : tarief2025.percentageTariefsaanpassing
    = tarief2025.percentageDerdeSchijf - tarief2025.percentageTweedeSchijf := by decide +kernel

/-! ## 2. Combined bracket-1 rates

[S1] "Box 1: uitleg en tarieven": «Het percentage voor de inkomstenbelasting is 8,10%, het
percentage voor de premie volksverzekering 27,65%. Samen is dat 35,75%.» [S2] Fiscale informatie
2026 and [S11] tabel 1 print the same rates. -/

-- 2026, below the AOW age all year: 8,10 + 27,65 = 35,75%.
example : tarief2026.percentageEersteSchijf + premiepercentage premies2026 .onder = pct 35.75 := by
  decide +kernel
-- 2026, AOW age reached before 2026: 17,85% [S1], [S11].
example : tarief2026.percentageEersteSchijf + premiepercentage premies2026 .erboven
    = pct 17.85 := by decide +kernel
-- 2026, born before 1 January 1946: 17,85% up to and including 41.123 [S1], [S2].
example : tarief2026Voor1946.percentageEersteSchijf + premiepercentage premies2026 .erboven
    = pct 17.85 := by decide +kernel
example : maximumPremieInkomen jaar2026 true = 41123 := by decide +kernel
example : maximumPremieInkomen jaar2026 false = 38883 := by decide +kernel
-- The combined rate as one figure: tax plus premium on 20.000 is 35,75% of it (7.150).
example : gecombineerdeHeffingBox1 jaar2026 .onder false 20000 0 = pct 35.75 * 20000 := by
  decide +kernel
-- Above the cap no premium is added, so bracket 2 is 37,56% [S1]: the premium at 50.000 equals
-- the premium at 38.883.
example : premieVolksverzekeringen jaar2026 .onder false 50000
    = premieVolksverzekeringen jaar2026 .onder false 38883 := by decide +kernel
-- 2025 [S1]: 35,82% and 17,92%.
example : tarief2025.percentageEersteSchijf + premiepercentage premies2025 .onder = pct 35.82 := by
  decide +kernel
example : tarief2025.percentageEersteSchijf + premiepercentage premies2025 .erboven
    = pct 17.92 := by decide +kernel
-- 2027 [S1]: «Het percentage voor de inkomstenbelasting is 8,19%, het percentage voor de premie
-- volksverzekering 27,65%. Samen is dat 35,84%.» The 8,19% is from the adopted table, which is
-- not yet in the Staatsblad.
example : tarief2027Aangenomen.percentageEersteSchijf + premiepercentage premies2027 .onder
    = pct 35.84 := by decide +kernel
-- E1: [S2] prints 35,75% in bracket 1 for people born on or after 1 January 1946 who reached the
-- AOW age before 2026. Wfsv art. 10 lid 2 drops the AOW premium, so the law gives 17,85% ([S1]).
example : tarief2026.percentageEersteSchijf + premiepercentage premies2026 .erboven
    ≠ pct 35.75 := by decide +kernel

/-! ## 3. Bracket-1 rate in the year the AOW age is reached

Regeling Wfsv art. 2.6 rounds the blended premium percentage down to hundredths. [S2] (Fiscale
informatie 2026, 29 Belastingberekening) prints the bracket-1 rate per month of reaching the AOW
age; all twelve values follow (8,10% plus the rounded premium percentage). `bereiktInMaand m`
counts from `m = 0` for January. -/

-- [S2] 2026: 17,85 19,34 20,83 22,32 23,81 25,30 26,80 28,29 29,78 31,27 32,76 34,25.
example : tarief2026.percentageEersteSchijf + premiepercentage premies2026 (.bereiktInMaand 0)
    = pct 17.85 := by decide +kernel
example : tarief2026.percentageEersteSchijf + premiepercentage premies2026 (.bereiktInMaand 1)
    = pct 19.34 := by decide +kernel
example : tarief2026.percentageEersteSchijf + premiepercentage premies2026 (.bereiktInMaand 2)
    = pct 20.83 := by decide +kernel
example : tarief2026.percentageEersteSchijf + premiepercentage premies2026 (.bereiktInMaand 3)
    = pct 22.32 := by decide +kernel
example : tarief2026.percentageEersteSchijf + premiepercentage premies2026 (.bereiktInMaand 4)
    = pct 23.81 := by decide +kernel
example : tarief2026.percentageEersteSchijf + premiepercentage premies2026 (.bereiktInMaand 5)
    = pct 25.30 := by decide +kernel
example : tarief2026.percentageEersteSchijf + premiepercentage premies2026 (.bereiktInMaand 6)
    = pct 26.80 := by decide +kernel
example : tarief2026.percentageEersteSchijf + premiepercentage premies2026 (.bereiktInMaand 7)
    = pct 28.29 := by decide +kernel
example : tarief2026.percentageEersteSchijf + premiepercentage premies2026 (.bereiktInMaand 8)
    = pct 29.78 := by decide +kernel
example : tarief2026.percentageEersteSchijf + premiepercentage premies2026 (.bereiktInMaand 9)
    = pct 31.27 := by decide +kernel
example : tarief2026.percentageEersteSchijf + premiepercentage premies2026 (.bereiktInMaand 10)
    = pct 32.76 := by decide +kernel
example : tarief2026.percentageEersteSchijf + premiepercentage premies2026 (.bereiktInMaand 11)
    = pct 34.25 := by decide +kernel

-- [S1] 2025 row, all twelve: 17,92 19,41 20,90 22,39 23,88 25,37 26,87 28,36 29,85 31,34 32,83
-- 34,32 (this page rounded down in 2025).
example : tarief2025.percentageEersteSchijf + premiepercentage premies2025 (.bereiktInMaand 0)
    = pct 17.92 := by decide +kernel
example : tarief2025.percentageEersteSchijf + premiepercentage premies2025 (.bereiktInMaand 1)
    = pct 19.41 := by decide +kernel
example : tarief2025.percentageEersteSchijf + premiepercentage premies2025 (.bereiktInMaand 2)
    = pct 20.90 := by decide +kernel
example : tarief2025.percentageEersteSchijf + premiepercentage premies2025 (.bereiktInMaand 3)
    = pct 22.39 := by decide +kernel
example : tarief2025.percentageEersteSchijf + premiepercentage premies2025 (.bereiktInMaand 4)
    = pct 23.88 := by decide +kernel
example : tarief2025.percentageEersteSchijf + premiepercentage premies2025 (.bereiktInMaand 5)
    = pct 25.37 := by decide +kernel
example : tarief2025.percentageEersteSchijf + premiepercentage premies2025 (.bereiktInMaand 6)
    = pct 26.87 := by decide +kernel
example : tarief2025.percentageEersteSchijf + premiepercentage premies2025 (.bereiktInMaand 7)
    = pct 28.36 := by decide +kernel
example : tarief2025.percentageEersteSchijf + premiepercentage premies2025 (.bereiktInMaand 8)
    = pct 29.85 := by decide +kernel
example : tarief2025.percentageEersteSchijf + premiepercentage premies2025 (.bereiktInMaand 9)
    = pct 31.34 := by decide +kernel
example : tarief2025.percentageEersteSchijf + premiepercentage premies2025 (.bereiktInMaand 10)
    = pct 32.83 := by decide +kernel
example : tarief2025.percentageEersteSchijf + premiepercentage premies2025 (.bereiktInMaand 11)
    = pct 34.32 := by decide +kernel

/-! Not reproduced (E2): the [S1] page prints for 2026 April 22,33, May 23,82, June 25,31,
October 31,28, November 32,77 and December 34,26. The law (Regeling Wfsv art. 2.6, «afgerond op
honderdsten naar beneden») gives 22,32, 23,81, 25,30, 31,27, 32,76 and 34,25, as [S2] prints. Gap:
0,01 percentage point in each of the six months. Diagnosis: an error on the [S1] page, which rounds
the blended premium half up. The examples below show both: the statute value differs from [S1],
and half-up rounding of the exact blend gives the [S1] figure. -/
example : tarief2026.percentageEersteSchijf + premiepercentage premies2026 (.bereiktInMaand 3)
    ≠ pct 22.33 := by decide +kernel
example : tarief2026.percentageEersteSchijf
    + afgerondOpHonderdstenHalfNaarBoven (pct 9.75 + pct 17.90 * 3 / 12) = pct 22.33 := by
  decide +kernel
example : tarief2026.percentageEersteSchijf
    + afgerondOpHonderdstenHalfNaarBoven (pct 9.75 + pct 17.90 * 4 / 12) = pct 23.82 := by
  decide +kernel
example : tarief2026.percentageEersteSchijf
    + afgerondOpHonderdstenHalfNaarBoven (pct 9.75 + pct 17.90 * 5 / 12) = pct 25.31 := by
  decide +kernel
example : tarief2026.percentageEersteSchijf
    + afgerondOpHonderdstenHalfNaarBoven (pct 9.75 + pct 17.90 * 9 / 12) = pct 31.28 := by
  decide +kernel
example : tarief2026.percentageEersteSchijf
    + afgerondOpHonderdstenHalfNaarBoven (pct 9.75 + pct 17.90 * 10 / 12) = pct 32.77 := by
  decide +kernel
example : tarief2026.percentageEersteSchijf
    + afgerondOpHonderdstenHalfNaarBoven (pct 9.75 + pct 17.90 * 11 / 12) = pct 34.26 := by
  decide +kernel

/-! 2027, with the adopted table (8,19%) and the 2027 premium percentages, which are law.
[S53] (Fiscale informatie 2027) prints 17,94 19,43 20,92 22,41 23,90 25,78 26,89 28,77 29,87 31,36
32,85 34,34. Ten of twelve follow from the law. Not reproduced (E18): June 25,78 and August 28,77;
the law gives 25,39 and 28,38 (gap 0,39 points in both). Diagnosis: typos on the [S53] page; half-up
rounding would give 25,40 and 28,38, so no rounding rule explains them.
The [S1] page prints the half-up row for 2027 as well (E2): 22,42 23,91 25,40 31,37 32,86 34,35
where the law gives 22,41 23,90 25,39 31,36 32,85 34,34. Its June figure 25,40 is the rate that
T02 (section 8) uses; the last example below shows that half-up rounding gives it. -/
example : tarief2027Aangenomen.percentageEersteSchijf
    + premiepercentage premies2027 (.bereiktInMaand 0) = pct 17.94 := by decide +kernel
example : tarief2027Aangenomen.percentageEersteSchijf
    + premiepercentage premies2027 (.bereiktInMaand 1) = pct 19.43 := by decide +kernel
example : tarief2027Aangenomen.percentageEersteSchijf
    + premiepercentage premies2027 (.bereiktInMaand 2) = pct 20.92 := by decide +kernel
example : tarief2027Aangenomen.percentageEersteSchijf
    + premiepercentage premies2027 (.bereiktInMaand 3) = pct 22.41 := by decide +kernel
example : tarief2027Aangenomen.percentageEersteSchijf
    + premiepercentage premies2027 (.bereiktInMaand 4) = pct 23.90 := by decide +kernel
example : tarief2027Aangenomen.percentageEersteSchijf
    + premiepercentage premies2027 (.bereiktInMaand 5) = pct 25.39 := by decide +kernel
example : tarief2027Aangenomen.percentageEersteSchijf
    + premiepercentage premies2027 (.bereiktInMaand 6) = pct 26.89 := by decide +kernel
example : tarief2027Aangenomen.percentageEersteSchijf
    + premiepercentage premies2027 (.bereiktInMaand 7) = pct 28.38 := by decide +kernel
example : tarief2027Aangenomen.percentageEersteSchijf
    + premiepercentage premies2027 (.bereiktInMaand 8) = pct 29.87 := by decide +kernel
example : tarief2027Aangenomen.percentageEersteSchijf
    + premiepercentage premies2027 (.bereiktInMaand 9) = pct 31.36 := by decide +kernel
example : tarief2027Aangenomen.percentageEersteSchijf
    + premiepercentage premies2027 (.bereiktInMaand 10) = pct 32.85 := by decide +kernel
example : tarief2027Aangenomen.percentageEersteSchijf
    + premiepercentage premies2027 (.bereiktInMaand 11) = pct 34.34 := by decide +kernel
example : tarief2027Aangenomen.percentageEersteSchijf
    + premiepercentage premies2027 (.bereiktInMaand 5) ≠ pct 25.40 := by decide +kernel
example : tarief2027Aangenomen.percentageEersteSchijf
    + afgerondOpHonderdstenHalfNaarBoven (pct 9.75 + pct 17.90 * 5 / 12) = pct 25.40 := by
  decide +kernel

/-! ## 4. Maximum premiums

[S5] "Hoeveel moet u betalen?" prints «Maximum te betalen» 10.628 (2025), 10.751 (2026) and
10.876 (2027). [S18] (T05): «De maximuminhouding voor het hele jaar wordt bereikt bij €10.751.»
The exact amounts are 10.628,9365, 10.751,1495 and 10.876,6805: published rounded down. -/

example : premieVolksverzekeringen jaar2026 .onder false 38883 = 10751.1495 := by decide +kernel
example : premieVolksverzekeringenAfgerond jaar2026 .onder false 38883 = 10751 := by
  decide +kernel
-- Any higher income gives the same maximum.
example : premieVolksverzekeringenAfgerond jaar2026 .onder false 150000 = 10751 := by
  decide +kernel
example : premieVolksverzekeringen jaar2025 .onder false 38441 = 10628.9365 := by decide +kernel
example : premieVolksverzekeringenAfgerond jaar2025 .onder false 38441 = 10628 := by
  decide +kernel
example : premieVolksverzekeringen jaar2027Aangenomen .onder false 39337 = 10876.6805 := by
  decide +kernel
example : premieVolksverzekeringenAfgerond jaar2027Aangenomen .onder false 39337 = 10876 := by
  decide +kernel
-- [S20] (toelichting C-biljet 2025, rekenvoorbeeld box 1): «Vul maximaal € 10.628 in (of
-- € 3.747 als u vóór 2025 de AOW-leeftijd hebt bereikt)» and «Bent u geboren vóór 1 januari
-- 1946? Bereken dan 9,75% van B, maar vul maximaal € 3.948 in.»
example : premieVolksverzekeringenAfgerond jaar2025 .erboven false 38441 = 3747 := by
  decide +kernel
example : premieVolksverzekeringen jaar2025 .erboven true 40502 = 3948.945 := by decide +kernel
example : premieVolksverzekeringenAfgerond jaar2025 .erboven true 40502 = 3948 := by
  decide +kernel

/-! ## 5. The 2025 worksheet's bracket caps [S20]

The 2025 worksheet computes the tax bracket by bracket with caps: «Bereken 8,17% van D, maar vul
maximaal € 3.140 in» «(of € 3.309 als u geboren bent vóór 1 januari 1946)», «Neem over van E, maar
vul maximaal € 38.376 in (of € 36.315 [...])», «Bereken 37,48% van F, maar vul maximaal € 14.383 in
(of € 13.610 [...])». The caps are the printed kolom III amounts and their differences, so the
worksheet follows the table and not a plain sum of brackets. -/

example : heleEuroNaarBeneden (belastingWerkEnWoning tarief2025 38441) = 3140 := by decide +kernel
example : heleEuroNaarBeneden (belastingWerkEnWoning tarief2025Voor1946 40502) = 3309 := by
  decide +kernel
example : tarief2025.grensTweedeSchijf - tarief2025.grensEersteSchijf = 38376 := by decide +kernel
example : tarief2025Voor1946.grensTweedeSchijf - tarief2025Voor1946.grensEersteSchijf = 36315 := by
  decide +kernel
example : tarief2025.bedragDerdeSchijf - tarief2025.bedragTweedeSchijf = 14383 := by decide +kernel
example : heleEuroNaarBeneden (pct 37.48 * 38376) = 14383 := by decide +kernel
example : tarief2025Voor1946.bedragDerdeSchijf - tarief2025Voor1946.bedragTweedeSchijf = 13610 := by
  decide +kernel
example : heleEuroNaarBeneden (pct 37.48 * 36315) = 13610 := by decide +kernel

/-! ## 6. Tariefsaanpassing (art. 2.10 lid 2) -/

/-! Kamerstuk 35 026, nr. 13 (law of 2020, start of the top row then 68.507): income 80.000,
lijfrente 10.000 and persoonsgebonden aftrek 10.000, so `x` = 60.000 and `g` = 10.000 (lijfrente
is not on the lid 3 list). «Op een bedrag van € 70.000 – € 68.507 = € 1.493 wordt de
tariefmaatregel toegepast.» The 2020 percentage is not in the notes, so the test keeps the 2026
percentage and checks only the base 1.493. -/
example : tariefsaanpassing { tarief2026 with grensTweedeSchijf := 68507 } 60000 10000
    = pct 11.94 * 1493 := by decide +kernel

/-! T26 [S31] (Fiscale informatie 2026, 1.5.1), a gift deduction of 5.000 (persoonsgebonden
aftrek, lid 3 e). Person A, wage 85.000: «Als u het hele bedrag van de aftrekpost toerekent aan
uzelf, is het belastingvoordeel 37,56% van € 5.000 = € 1.878.» Exact: 49,50% of 5.000 less the
correction of 11,94% of 5.000. Partner B, wage 14.000: 35,75% × 5.000 = 1.787,50, published 1.788
(rounded up, a saving in the taxpayer's favour). -/
example : gecombineerdeHeffingBox1 jaar2026 .onder false 85000 0
    - gecombineerdeHeffingBox1 jaar2026 .onder false 80000 5000 = 1878 := by decide +kernel
example : gecombineerdeHeffingBox1 jaar2026 .onder false 14000 0
    - gecombineerdeHeffingBox1 jaar2026 .onder false 9000 5000 = 1787.5 := by decide +kernel
example : heleEuroNaarBoven (gecombineerdeHeffingBox1 jaar2026 .onder false 14000 0
    - gecombineerdeHeffingBox1 jaar2026 .onder false 9000 5000) = 1788 := by decide +kernel

/-! T21 [S16] (2027, adopted table): income from work and home 80.164 after 3.500 of own-home
interest and costs. «Omdat de afgetrokken rente en kosten eigen woning (€ 3.500) hoger zijn dan het
toetsingsbedrag (€ 2.845), wordt de tariefsaanpassing berekend over € 2.845. [...] De
tariefsaanpassing is € 326.» Exact 326,606, published rounded down. -/
example : voorZoverMeerDan (80164 + 3500) tarief2027Aangenomen.grensTweedeSchijf = 2845 := by
  decide +kernel
example : tariefsaanpassing tarief2027Aangenomen 80164 3500 = 326.606 := by decide +kernel
example : heleEuroNaarBeneden (tariefsaanpassing tarief2027Aangenomen 80164 3500) = 326 := by
  decide +kernel

/-! T21b (2026), UNVERIFIED: two search-engine excerpts of an older version of [S16]; not on an
official page today. Income 80.140, costs 3.500: 80.140 + 3.500 − 78.426 = 5.214 > 3.500, so the
correction is 11,94% of 3.500 = 417,90, shown as 417. A derived test, not an official one. -/
example : tariefsaanpassing tarief2026 80140 3500 = 417.9 := by decide +kernel
example : heleEuroNaarBeneden (tariefsaanpassing tarief2026 80140 3500) = 417 := by decide +kernel

/-! The sum of lid 3 (no official figure): a negative own-home amount and the MKB-winstvrijstelling
with a negative profit count as nil; the TBS-vrijstelling with a positive result counts. -/
example : somGrondslagverminderendePosten
    { ondernemersaftrek := 1000, mkbWinstvrijstelling := -200, winstNaOndernemersaftrek := -1500,
      terbeschikkingstellingsvrijstelling := 500, resultaatUitWerkzaamheden := 2000,
      aftrekbareKostenEigenWoning := -300, persoonsgebondenAftrek := 400 } = 1900 := by
  decide +kernel

/-! ## 7. Part-year insurance, T04 [S17] (Fiscale informatie 2026, 27.4.1)

Box 1 income 40.000; works in Germany from 1 August; 25.000 of the income falls under German
premium law. «Methode 1: [...] € 40.000 - € 25.000 = € 15.000.» «Voor de 210 dagen dat u in
Nederland verzekerd bent, is het maximum premie-inkomen dan 210/360 x € 38.883 = € 22.681.» «Wij
stellen het premie-inkomen daarom vast op € 15.000.» The prorated cap is 22.681,75 exactly; the
page shows it rounded down. -/
example : premieInkomenDeeljaar jaar2026 false 40000 25000 210 = 15000 := by decide +kernel
example : maximumPremieInkomen jaar2026 false * 210 / 360 = 22681.75 := by decide +kernel
example : heleEuroNaarBeneden (maximumPremieInkomen jaar2026 false * 210 / 360) = 22681 := by
  decide +kernel
-- Not official: the premium that follows, 27,65% of 15.000, and method 2 alone (no foreign part).
example : premieVolksverzekeringenDeeljaar jaar2026 .onder false 40000 25000 210 = 4147.5 := by
  decide +kernel
example : premieInkomenDeeljaar jaar2026 false 40000 0 210 = 22681.75 := by decide +kernel
-- With 360 insured days and no foreign part nothing changes.
example : premieInkomenDeeljaar jaar2026 false 40000 0 360
    = premieInkomen jaar2026 false 40000 := by decide +kernel

/-! ## 8. 2027 worked examples (adopted table, premium percentages of Stcrt. 2026, 42053) -/

/-! T01 [S1] «Rekenvoorbeeld (zonder heffingskortingen)», salary 85.000, below the AOW age:
«€ 39.337 × 35,84% = € 14.098», «€ 41.482 × 38,02% = € 15.771», «€ 4.181 × 49,50% = € 2.069»,
«In totaal betaalt u € 31.938». The statute gives 31.938,2755; rounded down it is the published
total. Each published part is also a rounded-down statutory amount: the tax plus premium at the end
of bracket 1, the step between the two kolom III amounts, and the top-rate part. -/
example : gecombineerdeHeffingBox1 jaar2027Aangenomen .onder false 85000 0 = 31938.2755 := by
  decide +kernel
example : gecombineerdeHeffingBox1Afgerond jaar2027Aangenomen .onder false 85000 0 = 31938 := by
  decide +kernel
example : heleEuroNaarBeneden (gecombineerdeHeffingBox1 jaar2027Aangenomen .onder false 39337 0)
    = 14098 := by decide +kernel
example : tarief2027Aangenomen.bedragDerdeSchijf - tarief2027Aangenomen.bedragTweedeSchijf
    = 15771 := by decide +kernel
example : heleEuroNaarBeneden
    (belastingWerkEnWoning tarief2027Aangenomen 85000 - tarief2027Aangenomen.bedragDerdeSchijf)
    = 2069 := by decide +kernel

/-! T02 [S14], NOT REPRODUCED. AOW age reached in June 2027, income 45.000: «Over de eerste
€ 39.337 betaalt u 25,40% belasting. Over het meerdere (€ 5.663) betaalt u 38,02%. Daardoor komt de
totale belasting uit op € 12.144.»
The statute gives 12.140,0366, so 12.140 after rounding down: 4 euro below the page (exact gap to
the page's own arithmetic, 12.144,6706: 4,634). Diagnosis, two departures on the page:
(1) it uses 25,40%, the half-up rounding; Regeling Wfsv art. 2.6 rounds down, so 25,39%
(0,01% × 39.337 = 3,9337); (2) it sums brackets (8,19% × 39.337 = 3.221,7003) instead of using the
printed kolom III amount 3.221 (0,7003). The page is a simplified illustration, not the statute. -/
example : gecombineerdeHeffingBox1 jaar2027Aangenomen (.bereiktInMaand 5) false 45000 0
    = 12140.0366 := by decide +kernel
example : gecombineerdeHeffingBox1Afgerond jaar2027Aangenomen (.bereiktInMaand 5) false 45000 0
    = 12140 := by decide +kernel
example : 39337 * pct 25.40 + 5663 * pct 38.02 = (12144.6706 : ℚ) := by decide +kernel

/-! T03 [S14], NOT REPRODUCED. AOW age reached before 2027, income 45.000: «Over de eerste
€ 39.337 betaalt u 17,94% belasting. Over het meerdere (€ 5.663) betaalt u 38,02%. Daardoor komt de
totale belasting uit op € 9.210.»
The statute gives 9.209,4301, so 9.209 after rounding down: 1 euro below the page. The page's own
arithmetic is 9.210,1304. Diagnosis: the page sums brackets (8,19% × 39.337 = 3.221,7003 of tax at
the end of bracket 1) where the statute adds the printed kolom III amount 3.221; the difference
0,7003 moves the total across a whole euro. testcases.md marks T03 as USE because it checked the
page against a sum of brackets, not against the table as printed. -/
example : gecombineerdeHeffingBox1 jaar2027Aangenomen .erboven false 45000 0 = 9209.4301 := by
  decide +kernel
example : gecombineerdeHeffingBox1Afgerond jaar2027Aangenomen .erboven false 45000 0 = 9209 := by
  decide +kernel
example : 39337 * pct 17.94 + 5663 * pct 38.02 = (9210.1304 : ℚ) := by decide +kernel

/-! ## 9. Cross-check against the 2026 wage-tax table [S10] (Rekenvoorschriften, tabel 2)

The wage-tax table belongs to another law (Wet LB 1964 art. 20a and 20b), with its own kolom III
for the combined rates. Where its amounts equal the income-tax statute rounded down, they are
checked here: c2.1 13.900 and c3.1 28.752 (below AOW age), c2.3 6.940 and c3.3 21.792 (AOW age,
born on or after 1946), c2.2 7.340 (born before 1946). -/
example : gecombineerdeHeffingBox1Afgerond jaar2026 .onder false 38883 0 = 13900 := by
  decide +kernel
example : gecombineerdeHeffingBox1Afgerond jaar2026 .onder false 78426 0 = 28752 := by
  decide +kernel
example : gecombineerdeHeffingBox1Afgerond jaar2026 .erboven false 38883 0 = 6940 := by
  decide +kernel
example : gecombineerdeHeffingBox1Afgerond jaar2026 .erboven false 78426 0 = 21792 := by
  decide +kernel
example : gecombineerdeHeffingBox1Afgerond jaar2026 .erboven true 41123 0 = 7340 := by
  decide +kernel

/-! Not reproduced: c3.2 21.351 (born before 1946, end of bracket 2). The income-tax statute
gives 17.341 + 0,0068 + 4.009,4925 = 21.350,4993, so 21.350; gap 0,5007 (1 euro after rounding
down). Diagnosis: not an error. The wage-tax table builds its kolom III from the rounded combined
amount, ⌊7.340 + 37,56% × 37.303⌋ = 21.351, while art. 2.10a builds 17.341 from ⌊3.330 + 37,56% ×
37.303⌋ and adds the premium separately. Wage tax is a prepayment; the assessment follows
art. 2.10a. -/
example : gecombineerdeHeffingBox1 jaar2026 .erboven true 78426 0 = 21350.4993 := by
  decide +kernel
example : heleEuroNaarBeneden (7340 + pct 37.56 * 37303) = 21351 := by decide +kernel

/-! ## 10. Exact values from the verified notes (not official figures)

tarief.md sections 2.3 and 5, recomputed by its checker with exact fractions. They exercise each
branch of the table and of the correction. -/

-- tarief.md 2.3, worked values of the correction (x, g): T(x), correction.
example : belastingWerkEnWoning tarief2026 60000 = 11080.5452 := by decide +kernel
example : tariefsaanpassing tarief2026 60000 10000 = 0 := by decide +kernel
example : belastingBox1 tarief2026 68426 10000 = 14245.3508 := by decide +kernel
example : belastingWerkEnWoning tarief2026 75000 = 16714.5452 := by decide +kernel
example : tariefsaanpassing tarief2026 75000 10000 = 784.9356 := by decide +kernel
example : belastingBox1 tarief2026 80000 10000 = 19974.13 := by decide +kernel
example : belastingBox1 tarief2026 100000 0 = 28680.13 := by decide +kernel
-- Lid 2 stands on its own: tax is due with x = 0 and g = 100.000 (tarief.md 2.4).
example : belastingBox1 tarief2026 0 100000 = 2575.9356 := by decide +kernel
-- Signed x (model choice 4): x = −10.000, g = 110.000 gives 2.575,9356, not 3.769,9356.
example : tariefsaanpassing tarief2026 (-10000) 110000 = 2575.9356 := by decide +kernel
example : tariefsaanpassing tarief2026 0 110000 = 3769.9356 := by decide +kernel
-- Nil tax for a negative income (model choice 1).
example : belastingWerkEnWoning tarief2026 (-5000) = 0 := by decide +kernel
example : gecombineerdeHeffingBox1 jaar2026 .onder false (-5000) 0 = 0 := by decide +kernel

-- tarief.md 5, tax plus premium before credits (G = 0), four groups.
example : gecombineerdeHeffingBox1 jaar2026 .onder false 38883 0 = 13900.6725 := by decide +kernel
example : gecombineerdeHeffingBox1 jaar2026 .onder false 38884 0 = 13900.5251 := by decide +kernel
example : gecombineerdeHeffingBox1 jaar2026 .onder false 50000 0 = 18075.6947 := by decide +kernel
example : gecombineerdeHeffingBox1 jaar2026 .onder false 78426 0 = 28752.5003 := by decide +kernel
example : gecombineerdeHeffingBox1 jaar2026 .onder false 100000 0 = 39431.2795 := by
  decide +kernel
example : gecombineerdeHeffingBox1 jaar2026 .erboven false 20000 0 = 3570 := by decide +kernel
example : gecombineerdeHeffingBox1 jaar2026 .erboven false 38884 0 = 6940.4681 := by
  decide +kernel
example : gecombineerdeHeffingBox1 jaar2026 .erboven false 50000 0 = 11115.6377 := by
  decide +kernel
example : gecombineerdeHeffingBox1 jaar2026 .erboven false 100000 0 = 32471.2225 := by
  decide +kernel
example : gecombineerdeHeffingBox1 jaar2026 .erboven true 38884 0 = 6940.794 := by decide +kernel
example : gecombineerdeHeffingBox1 jaar2026 .erboven true 50000 0 = 10673.6937 := by
  decide +kernel
example : gecombineerdeHeffingBox1 jaar2026 .erboven true 100000 0 = 32029.6225 := by
  decide +kernel
-- Born before 1946 pays more just above 38.883 (tarief.md 3): 6.940,794 against 6.940,4681.
example : gecombineerdeHeffingBox1 jaar2026 .erboven false 38884 0
    < gecombineerdeHeffingBox1 jaar2026 .erboven true 38884 0 := by decide +kernel
-- tarief.md 4.7: maximum premium from the AOW age and for born before 1946.
example : premieVolksverzekeringen jaar2026 .erboven false 38883 = 3791.0925 := by decide +kernel
example : premieVolksverzekeringen jaar2026 .erboven true 41123 = 4009.4925 := by decide +kernel

end NlTax.Box1.Tests
