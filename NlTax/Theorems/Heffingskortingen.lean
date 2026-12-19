import NlTax.Inkomstenbelasting

/-!
# Theorems: tax credits (heffingskortingen), 2026

Facts about `NlTax.Heffingskortingen` with the 2026 parameters `p2026`, and about what a taxpayer
owes in the whole assessment `NlTax.Inkomstenbelasting.verschuldigd` with `jaar2026`.

"An employee with wage `x`" is the return
`{ overigInkomenWerkEnWoning := x, arbeidsinkomen := x }`: born in 1946 or later, below the AOW age
all year, no own home, no deductions, no box 2 or box 3, no IACK unless stated. "A pensioner
with income `x`" is
`{ overigInkomenWerkEnWoning := x, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }`: AOW age
reached before 2026, born in 1946 or later (table of art. 2.10, not 2.10a), no work.

Caveat for every employee theorem with a wage of at most 45.592: the module computes the
arbeidskorting from the first sentence of art. 8.11 lid 2 only. The second sentence («Ingeval het
arbeidsinkomen niet meer bedraagt dan € 45.592, bedraagt de arbeidskorting ten minste de volgens
artikel 22a van de Wet op de loonbelasting 1964 toegekende arbeidskorting ...») is left out. So
these theorems describe someone whose arbeidskorting granted through the wage tax is not higher
than the first-sentence amount: no loonheffingskorting applied, or arbeidsinkomen from overige
werkzaamheden. Where the payroll granted more (the wage-tax Rekenvoorschriften round yearly
amounts up to whole euros; pay periods can differ), the assessment credit is at least that, and
the numbers of sections 1 and 2 can differ. From 45.592 up the floor plays no part.

Sections
1. Reduction: for a taxpayer with only box 1 income, what is due is the levy minus the uncapped
   credit, floored at nil. The employee and pensioner forms.
2. Arbeidskorting window (art. 8.11 lid 2 a and b, first sentence): on (11.965 ; 11.965,4012]
   both 8,324% and 31,009% accrue, the credit grows by 39,333% per euro and an employee's net levy
   FALLS by 3,583% per euro. The window is exact: the two-segment formula holds there and nowhere
   else above 11.965, and the net levy rises by 27,426% per euro just below it and 4,741% just
   above it. See the caveat above on the wage-tax floor.
3. Algemene heffingskorting (art. 8.10): nil from exactly 29.736 + 3.115 / 6,398% = 78.423,0897...,
   2,91 euro before 78.426; the employee's marginal rate is 50,468% from 45.592 to that point,
   44,07% from it to 78.426 and 56,01% from 78.426 to 132.919,19.
4. IACK (art. 8.14a): only the partner with the lower arbeidsinkomen gets it; crossing the
   partner's income loses the whole credit (up to 3.032 for one euro), while for the household it
   moves to the other partner without a jump, or is lost if that partner has no qualifying child.
5. Cap (art. 8.8, 2.7, Wfsv 9): what is due is never negative and never above the levy; splitting
   the credit over tax and premium changes nothing; with full premium liability the total due is
   `max 0 (T − C)` with `C` the plain sum of the seven credits.
6. Ouderenkorting (art. 8.17): nil from exactly 59.782; a pensioner's marginal rate is 55,7545%
   (37,56% + 15% + 6,398% × 17,85/35,75) on [46.002 ; 59.782] and 40,7545% on (38.883 ; 46.002]
   and on [59.782 ; 78.423,09].
7. Art. 8.9 under toetsniveau reading (i): an AOW-age taxpayer whose levy is below his credit is
   raised to the full art. 8.10 amount, above his own uncapped credit; his net result jumps by
   17,90/35,75 of the algemene heffingskorting when his levy crosses his credit. Shown generally
   and with a concrete return (losses carried forward).

Findings
* Art. 8.9 reading (i) (`toetsniveau`, a modelling choice; the law does not settle the toetsniveau
  at AOW age) pays an AOW-age taxpayer more than his own credit would give without any cap, and
  makes his net result jump by 17,90/35,75 of his algemene heffingskorting when his levy crosses
  his credit (section 7). With a verzamelinkomen of 59.782 or more that is at most
  1.192,65692 × 358/715 = 597,16 (at 59.782 exactly; recomputed in verify.py, not a theorem).
  Under reading (ii) neither happens. It is reachable in the assembled model: losses carried
  forward lower the levy but not the verzamelinkomen.
* Under the first sentence of art. 8.11 lid 2 alone, the tax and premium after credits falls when
  arbeidsinkomen rises on a 40-cent window above 11.965 (section 2): at most 1,4 cents in total,
  but a negative marginal rate. The floor of the second sentence (wage-tax arbeidskorting), which
  the module leaves out, can remove it for an employee on a payroll.
* No module error was found: every number in the brief was confirmed from the definitions and
  recomputed independently ((working notes, not published)).
-/

namespace NlTax.Theorems.Heffingskortingen

open NlTax NlTax.Heffingskortingen

/-! ## 1. Reduction to levy minus credit -/

/-- What a taxpayer with only box 1 income owes is the box 1 levy minus his uncapped credit, or
nil: no own home, deduction, loss, box 2 or box 3 enters.
Exact claim: for a taxpayer born in 1946 or later with box 1 income `x`, arbeidsinkomen `w`, AOW
status `s` and IACK entitlement `r`,
`Inkomstenbelasting.verschuldigd jaar2026` equals
`max 0 (gecombineerdeHeffingBox1 … x 0 − gecombineerdeHeffingskortingVoorMaximum p2026 q)` with
`q` the person with verzamelinkomen `x`. Rests on art. 2.18, 3.1, 8.1 lid 1 b, 8.8 and 2.7. -/
theorem due_only_box1_income (x w : Euro) (s : AowStatus) (r : Bool) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := w, aow := s, iackRecht := r }
    = max 0 (Box1.gecombineerdeHeffingBox1 Box1.jaar2026 (Inkomstenbelasting.aowPositie s) false
        x 0
      - gecombineerdeHeffingskortingVoorMaximum p2026
          { verzamelinkomen := x, arbeidsinkomen := w, aow := s, iackRecht := r }) := by
  have hpga : min (0 : ℚ) (max 0 x) = 0 := min_eq_left (le_max_left _ _)
  have hb3 : Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst ⟨0, 0, 0⟩ = 0 := by
    decide +kernel
  have hb3' : Box3.belastbaarInkomenSparenEnBeleggen 0 none 0 = 0 := by decide +kernel
  have hg : Box1.somGrondslagverminderendePosten ⟨0, 0, 0, 0, 0, 0, 0⟩ = 0 := by decide +kernel
  have hb3t : Box3.belastingBox3 Box3.p2026Wettekst 0 = 0 := by decide +kernel
  rw [Inkomstenbelasting.verschuldigd, verschuldigd_eq]
  simp only [Inkomstenbelasting.inkomenAanmerkelijkBelangNaAftrek_of_zero, Inkomstenbelasting.gecombineerdeInkomensheffing, Inkomstenbelasting.heffingBox1,
    Inkomstenbelasting.belastingSparenEnBeleggen,
    Inkomstenbelasting.belastbaarInkomenSparenEnBeleggen,
    Inkomstenbelasting.voordeelSparenEnBeleggen, Inkomstenbelasting.persoonsgebondenAftrekBox1,
    Inkomstenbelasting.saldoEigenWoning, Inkomstenbelasting.belastbaarInkomenWerkEnWoning,
    Inkomstenbelasting.inkomenWerkEnWoning, Inkomstenbelasting.grondslagverminderendePosten,
    Inkomstenbelasting.aftrekbareKostenEigenWoning, Inkomstenbelasting.persoon,
    Inkomstenbelasting.verzamelinkomen, Inkomstenbelasting.jaar2026, hpga, hb3, hb3', hg, hb3t,
    add_zero, sub_zero]

/-- With nothing deducted, the correction of art. 2.10 lid 2 is nil.
Exact claim: `Box1.tariefsaanpassing Box1.tarief2026 x 0 = 0` for every `x` (art. 2.10 lid 2). -/
theorem tariefsaanpassing_nothing_deducted (x : Euro) :
    Box1.tariefsaanpassing Box1.tarief2026 x 0 = 0 := by
  unfold Box1.tariefsaanpassing voorZoverMeerDan
  rw [mul_zero]
  exact min_eq_right (mul_nonneg (by norm_num [Box1.tarief2026, pct]) (le_max_left _ _))

/-- Someone born in 1946 or later is taxed under the table of art. 2.10, not 2.10a.
Exact claim: `Box1.tabel Box1.jaar2026 false = Box1.tarief2026` (art. 2.10a lid 1). -/
theorem tabel_born_1946_or_later : Box1.tabel Box1.jaar2026 false = Box1.tarief2026 := rfl

/-- An employee owes his box 1 tax plus premium minus the algemene heffingskorting, the
arbeidskorting and the IACK, or nil.
Exact claim: for wage `x` and IACK entitlement `r`, `Inkomstenbelasting.verschuldigd jaar2026`
equals `max 0 (belastingWerkEnWoning tarief2026 x + premieVolksverzekeringen jaar2026 .onder
false x − (algemeneHeffingskorting p2026 x + arbeidskorting p2026 x +
inkomensafhankelijkeCombinatiekorting p2026 x r))`. Rests on art. 2.10, Wfsv 10, art. 8.2, 8.3
to 8.6 (the split adds up for a person liable for all premiums), 8.8 and 2.7.
`arbeidskorting` is the first sentence of art. 8.11 lid 2 only; the wage-tax floor of the second
sentence is not modelled (see the module header). -/
theorem employee_due_eq (x : Euro) (r : Bool) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, iackRecht := r }
    = max 0 (Box1.belastingWerkEnWoning Box1.tarief2026 x
        + Box1.premieVolksverzekeringen Box1.jaar2026 .onder false x
        - (algemeneHeffingskorting p2026 x + arbeidskorting p2026 x
          + inkomensafhankelijkeCombinatiekorting p2026 x r)) := by
  have h := due_only_box1_income x x .nietBereikt r
  rw [voorMaximum_volledigPremieplichtig _ _ (by decide +kernel) (by decide +kernel) rfl] at h
  rw [h]
  simp only [Box1.gecombineerdeHeffingBox1, Box1.belastingBox1, Inkomstenbelasting.aowPositie,
    tabel_born_1946_or_later, tariefsaanpassing_nothing_deducted, add_zero,
    standaardheffingskorting, som, kortingen, jonggehandicaptenkorting,
    jonggehandicaptenkortingGeldt, ouderenkortingGeldt, alleenstaandeOuderenkorting,
    kortingGroeneBeleggingen, Bool.false_eq_true, Bool.and_false, Bool.false_and, ite_false]
  norm_num [p2026, pct]

/-- A pensioner keeps the algemene heffingskorting without its AOW part (17,85/35,75 of it) and
the full ouderenkorting.
Exact claim: for the pensioner with verzamelinkomen `v` and no work,
`gecombineerdeHeffingskortingVoorMaximum p2026 q = algemeneHeffingskorting p2026 v ×
(35,75% − 17,90%)/35,75% + ouderenkorting p2026 v`. Rests on art. 8.3 to 8.7 and Wfsv 12
lid 1 a (no AOW premium, so no AOW part). -/
theorem pensioner_credit_eq (v : Euro) :
    gecombineerdeHeffingskortingVoorMaximum p2026
      { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
    = algemeneHeffingskorting p2026 v
        * ((gecombineerdHeffingspercentage p2026 - p2026.premieAow)
          / gecombineerdHeffingspercentage p2026)
      + ouderenkorting p2026 v := by
  have hak : arbeidskorting p2026 0 = 0 := by decide +kernel
  simp only [gecombineerdeHeffingskortingVoorMaximum, heffingskortingInkomstenbelasting,
    heffingskortingVolksverzekeringen, heffingskortingAow, heffingskortingAnw,
    heffingskortingWlz, deelMetAowDeel, deelZonderAowDeel, kortingen, hak,
    inkomensafhankelijkeCombinatiekorting, jonggehandicaptenkorting,
    jonggehandicaptenkortingGeldt, ouderenkortingGeldt, alleenstaandeOuderenkorting,
    kortingGroeneBeleggingen, premieplichtIngezetene, premieplichtAowFractie]
  generalize algemeneHeffingskorting p2026 v = A
  generalize ouderenkorting p2026 v = O
  simp only [gecombineerdHeffingspercentage, p2026, pct]
  norm_num
  ring

/-- Someone who pays no AOW premium keeps 17,85/35,75 = 357/715 of the algemene
heffingskorting, arbeidskorting, IACK and jonggehandicaptenkorting.
Exact claim: `(gecombineerdHeffingspercentage p2026 − p2026.premieAow) /
gecombineerdHeffingspercentage p2026 = 357/715` (art. 8.1 lid 1 c, Wfsv 11; the factor comes from
art. 8.3 to 8.6 with Wfsv 12 lid 1 a, not from art. 8.7, which covers the other three credits). -/
theorem aow_factor_eq : (gecombineerdHeffingspercentage p2026 - p2026.premieAow)
    / gecombineerdHeffingspercentage p2026 = 357 / 715 := by
  decide +kernel

/-- A pensioner owes his box 1 tax plus the Anw and Wlz premium minus 17,85/35,75 of the algemene
heffingskorting and the full ouderenkorting, or nil.
Exact claim: `Inkomstenbelasting.verschuldigd jaar2026` of the pensioner with income `x` equals
`max 0 (belastingWerkEnWoning tarief2026 x + premieVolksverzekeringen jaar2026 .erboven false x −
(algemeneHeffingskorting p2026 x × 357/715 + ouderenkorting p2026 x))`. Rests on art. 2.10,
Wfsv 10 lid 2, art. 8.3 to 8.8 and Wfsv 12. -/
theorem pensioner_due_eq (x : Euro) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
    = max 0 (Box1.belastingWerkEnWoning Box1.tarief2026 x
        + Box1.premieVolksverzekeringen Box1.jaar2026 .erboven false x
        - (algemeneHeffingskorting p2026 x * (357 / 715) + ouderenkorting p2026 x)) := by
  have h := due_only_box1_income x 0 .bereiktVoorHetJaar false
  rw [h, pensioner_credit_eq, aow_factor_eq]
  simp only [Box1.gecombineerdeHeffingBox1, Box1.belastingBox1, Inkomstenbelasting.aowPositie,
    tabel_born_1946_or_later, tariefsaanpassing_nothing_deducted, add_zero]

/-! ### The pieces on each range -/

/-- The part above a threshold, once the threshold is passed (the formula «voor zover meer dan»).
Exact claim: `g ≤ x → voorZoverMeerDan x g = x − g`. -/
theorem voorZoverMeerDan_of_le {x g : Euro} (h : g ≤ x) : voorZoverMeerDan x g = x - g :=
  max_eq_right (by linarith)

/-- Below a threshold nothing is above it. Exact claim: `x ≤ g → voorZoverMeerDan x g = 0`. -/
theorem voorZoverMeerDan_of_ge {x g : Euro} (h : x ≤ g) : voorZoverMeerDan x g = 0 :=
  max_eq_left (by linarith)

/-- A reduction that does not reach nil is a plain subtraction («doch niet verder dan tot
nihil»). Exact claim: `a ≤ x → verminderdTotNihil x a = x − a`. -/
theorem verminderdTotNihil_of_le {x a : Euro} (h : a ≤ x) : verminderdTotNihil x a = x - a :=
  max_eq_right (by linarith)

/-- A reduction at least as large as the amount gives nil. Exact claim:
`x ≤ a → verminderdTotNihil x a = 0`. -/
theorem verminderdTotNihil_of_ge {x a : Euro} (h : x ≤ a) : verminderdTotNihil x a = 0 :=
  max_eq_left (by linarith)

/-- In the first bracket the tax is 8,10% of the income (art. 2.10 lid 1, first row). -/
theorem tax_first_bracket {x : Euro} (h0 : 0 < x) (h1 : x ≤ 38883) :
    Box1.belastingWerkEnWoning Box1.tarief2026 x = pct 8.10 * x := by
  have hx : ¬ x ≤ 0 := by linarith
  simp only [Box1.belastingWerkEnWoning, Box1.tarief2026, hx, h1, ↓reduceIte]

/-- In the second bracket the tax is 3.149 plus 37,56% above 38.883 (art. 2.10 lid 1, second
row, kolom III as printed). -/
theorem tax_second_bracket {x : Euro} (h1 : 38883 < x) (h2 : x ≤ 78426) :
    Box1.belastingWerkEnWoning Box1.tarief2026 x = 3149 + pct 37.56 * (x - 38883) := by
  have hx : ¬ x ≤ 0 := by linarith
  have hx' : ¬ x ≤ 38883 := by linarith
  simp only [Box1.belastingWerkEnWoning, Box1.tarief2026, hx, hx', h2, ↓reduceIte]

/-- In the third bracket the tax is 18.001 plus 49,50% above 78.426 (art. 2.10 lid 1, third
row, kolom III as printed). -/
theorem tax_third_bracket {x : Euro} (h1 : 78426 < x) :
    Box1.belastingWerkEnWoning Box1.tarief2026 x = 18001 + pct 49.50 * (x - 78426) := by
  have hx : ¬ x ≤ 0 := by linarith
  have hx' : ¬ x ≤ 38883 := by linarith
  have hx'' : ¬ x ≤ 78426 := by linarith
  simp only [Box1.belastingWerkEnWoning, Box1.tarief2026, hx, hx', hx'', ↓reduceIte]

/-- Below the AOW age the premium is 27,65% of the income up to 38.883 (Wfsv 8 lid 3, 10, 11). -/
theorem premium_below_aow_age {x : Euro} (h0 : 0 ≤ x) :
    Box1.premieVolksverzekeringen Box1.jaar2026 .onder false x = pct 27.65 * min x 38883 := by
  simp only [Box1.premieVolksverzekeringen, Box1.premiepercentage, Box1.premieInkomen,
    Box1.maximumPremieInkomen, Box1.jaar2026, Box1.premies2026, Box1.tarief2026, max_eq_right h0]
  norm_num [pct]

/-- At AOW age the premium is 9,75% (Anw and Wlz) of the income up to 38.883 (Wfsv 8 lid 3,
10 lid 2, 11). -/
theorem premium_at_aow_age {x : Euro} (h0 : 0 ≤ x) :
    Box1.premieVolksverzekeringen Box1.jaar2026 .erboven false x = pct 9.75 * min x 38883 := by
  simp only [Box1.premieVolksverzekeringen, Box1.premiepercentage, Box1.premieInkomen,
    Box1.maximumPremieInkomen, Box1.jaar2026, Box1.premies2026, Box1.tarief2026, max_eq_right h0]
  norm_num [pct]

/-- Up to 29.736 the algemene heffingskorting is the full 3.115 (art. 8.10 lid 2). -/
theorem ahk_full {v : Euro} (h : v ≤ 29736) : algemeneHeffingskorting p2026 v = 3115 := by
  unfold algemeneHeffingskorting
  rw [voorZoverMeerDan_of_ge (by simpa [p2026] using h), mul_zero,
    verminderdTotNihil_of_le (by norm_num [p2026])]
  norm_num [p2026]

/-- From 29.736 to its zero point the algemene heffingskorting is 3.115 minus 6,398% above
29.736 (art. 8.10 lid 2). -/
theorem ahk_phaseout {v : Euro} (h1 : 29736 ≤ v) (h2 : v ≤ 29736 + 3115 / pct 6.398) :
    algemeneHeffingskorting p2026 v = 3115 - pct 6.398 * (v - 29736) := by
  unfold algemeneHeffingskorting
  rw [voorZoverMeerDan_of_le (by simpa [p2026] using h1),
    verminderdTotNihil_of_le (by norm_num [p2026, pct] at h2 ⊢; linarith)]
  rfl

/-- Up to 46.002 the ouderenkorting is the full 2.067 (art. 8.17 lid 2). -/
theorem ouk_full {v : Euro} (h : v ≤ 46002) : ouderenkorting p2026 v = 2067 := by
  unfold ouderenkorting
  rw [voorZoverMeerDan_of_ge (by simpa [p2026] using h), mul_zero,
    verminderdTotNihil_of_le (by norm_num [p2026])]
  norm_num [p2026]

/-- From 46.002 to 59.782 the ouderenkorting is 2.067 minus 15% above 46.002 (art. 8.17
lid 2). -/
theorem ouk_phaseout {v : Euro} (h1 : 46002 ≤ v) (h2 : v ≤ 59782) :
    ouderenkorting p2026 v = 2067 - pct 15 * (v - 46002) := by
  unfold ouderenkorting
  rw [voorZoverMeerDan_of_le (by simpa [p2026] using h1),
    verminderdTotNihil_of_le (by norm_num [p2026, pct]; linarith)]
  rfl

/-- In the window just above 11.965 the arbeidskorting is the sum of onderdeel a (8,324% of the
whole arbeidsinkomen, not yet at its maximum of 996) and onderdeel b (31,009% above 11.965) (art.
8.11 lid 2 a and b). -/
theorem ak_window {x : Euro} (h1 : 11965 < x) (h2 : x ≤ 996 / pct 8.324) :
    arbeidskorting p2026 x = pct 8.324 * x + pct 31.009 * (x - 11965) := by
  have hw : 996 / pct 8.324 < 11966 := by norm_num [pct]
  have hA : arbeidskortingA p2026 x = pct 8.324 * x := by
    unfold arbeidskortingA
    rw [min_eq_left (by norm_num [p2026, pct] at h2 ⊢; linarith)]
    rfl
  have hAB : arbeidskortingAB p2026 x = pct 8.324 * x + pct 31.009 * (x - 11965) := by
    unfold arbeidskortingAB
    rw [hA, voorZoverMeerDan_of_le (by simp only [p2026]; linarith),
      min_eq_left (by norm_num [p2026, pct]; linarith)]
    rfl
  have hABC : arbeidskortingABC p2026 x = pct 8.324 * x + pct 31.009 * (x - 11965) := by
    unfold arbeidskortingABC
    rw [hAB, voorZoverMeerDan_of_ge (by simp only [p2026]; linarith), mul_zero, add_zero,
      min_eq_left (by norm_num [p2026, pct]; linarith)]
  unfold arbeidskorting
  rw [hABC, voorZoverMeerDan_of_ge (by simp only [p2026]; linarith), mul_zero,
    verminderdTotNihil_of_le (by norm_num [pct]; linarith), sub_zero]

/-- Up to 11.965 the arbeidskorting is 8,324% of the arbeidsinkomen (art. 8.11 lid 2 a). -/
theorem ak_below_window {x : Euro} (h0 : 0 ≤ x) (h1 : x ≤ 11965) :
    arbeidskorting p2026 x = pct 8.324 * x := by
  have hA : arbeidskortingA p2026 x = pct 8.324 * x := by
    unfold arbeidskortingA
    rw [min_eq_left (by norm_num [p2026, pct]; linarith)]
    rfl
  have hAB : arbeidskortingAB p2026 x = pct 8.324 * x := by
    unfold arbeidskortingAB
    rw [hA, voorZoverMeerDan_of_ge (by simp only [p2026]; linarith), mul_zero, add_zero,
      min_eq_left (by norm_num [p2026, pct]; linarith)]
  have hABC : arbeidskortingABC p2026 x = pct 8.324 * x := by
    unfold arbeidskortingABC
    rw [hAB, voorZoverMeerDan_of_ge (by simp only [p2026]; linarith), mul_zero, add_zero,
      min_eq_left (by norm_num [p2026, pct]; linarith)]
  unfold arbeidskorting
  rw [hABC, voorZoverMeerDan_of_ge (by simp only [p2026]; linarith), mul_zero,
    verminderdTotNihil_of_le (by norm_num [pct]; linarith), sub_zero]

/-- After the window, until onderdeel b reaches its maximum of 5.300 at 11.965 + 4.304 / 31,009%
(= 25.844,84), the arbeidskorting is 996 plus 31,009% above 11.965 (art. 8.11 lid 2 a and b). -/
theorem ak_after_window {x : Euro} (h1 : 996 / pct 8.324 ≤ x)
    (h2 : x ≤ 11965 + 4304 / pct 31.009) :
    arbeidskorting p2026 x = 996 + pct 31.009 * (x - 11965) := by
  have hw : (11965 : ℚ) < 996 / pct 8.324 := by norm_num [pct]
  have hc : 11965 + 4304 / pct 31.009 < 25845 := by norm_num [pct]
  have hA : arbeidskortingA p2026 x = 996 := by
    unfold arbeidskortingA
    rw [min_eq_right (by norm_num [p2026, pct] at h1 ⊢; linarith)]
    rfl
  have hAB : arbeidskortingAB p2026 x = 996 + pct 31.009 * (x - 11965) := by
    unfold arbeidskortingAB
    rw [hA, voorZoverMeerDan_of_le (by simp only [p2026]; linarith),
      min_eq_left (by norm_num [p2026, pct] at h2 ⊢; linarith)]
    rfl
  have hABC : arbeidskortingABC p2026 x = 996 + pct 31.009 * (x - 11965) := by
    unfold arbeidskortingABC
    rw [hAB, voorZoverMeerDan_of_ge (by simp only [p2026]; linarith), mul_zero, add_zero,
      min_eq_left (by norm_num [p2026, pct] at h2 ⊢; linarith)]
  unfold arbeidskorting
  rw [hABC, voorZoverMeerDan_of_ge (by simp only [p2026]; linarith), mul_zero,
    verminderdTotNihil_of_le (by norm_num [pct]; linarith), sub_zero]

/-- From 45.592 to its zero point the arbeidskorting is 5.685 minus 6,51% above 45.592 (art.
8.11 lid 2 c and d). -/
theorem ak_phaseout {x : Euro} (h1 : 45592 ≤ x) (h2 : x ≤ 45592 + 5685 / pct 6.51) :
    arbeidskorting p2026 x = 5685 - pct 6.51 * (x - 45592) := by
  have hA : arbeidskortingA p2026 x = 996 := by
    unfold arbeidskortingA
    rw [min_eq_right (by norm_num [p2026, pct]; linarith)]
    rfl
  have hAB : arbeidskortingAB p2026 x = 5300 := by
    unfold arbeidskortingAB
    rw [hA, voorZoverMeerDan_of_le (by simp only [p2026]; linarith),
      min_eq_right (by norm_num [p2026, pct]; linarith)]
    rfl
  have hABC : arbeidskortingABC p2026 x = 5685 := by
    unfold arbeidskortingABC
    rw [hAB, voorZoverMeerDan_of_le (by simp only [p2026]; linarith),
      min_eq_right (by norm_num [p2026, pct]; linarith)]
    rfl
  unfold arbeidskorting
  rw [hABC, voorZoverMeerDan_of_le (by simp only [p2026]; linarith),
    verminderdTotNihil_of_le (by norm_num [p2026, pct] at h2 ⊢; linarith)]
  rfl

/-- Without the right to it the IACK is nil (art. 8.14a lid 1). -/
theorem iack_without_right (x : Euro) : inkomensafhankelijkeCombinatiekorting p2026 x false = 0 :=
  rfl

/-- With the right to it and an arbeidsinkomen of at least 6.239 + 3.032 / 11,45% = 32.719,35
the IACK is its maximum of 3.032 (art. 8.14a lid 2). -/
theorem iack_maximum {x : Euro} (h : 7492731 / 229 ≤ x) :
    inkomensafhankelijkeCombinatiekorting p2026 x true = 3032 := by
  show min (p2026.iackPercentage * voorZoverMeerDan x p2026.iackGrens) p2026.iackMaximum = 3032
  rw [voorZoverMeerDan_of_le (by simp only [p2026]; linarith),
    min_eq_right (by norm_num [p2026, pct]; linarith)]
  rfl

/-! ## 2. The arbeidskorting window: both onderdeel a and b accrue -/

/-- The window where onderdeel a has not reached its maximum but onderdeel b already runs is 40
cents wide: from 11.965 to 996 / 8,324% = 24.900.000/2.081 = 11.965,4012.
Exact claim: `p2026.akMaximumA / p2026.akPercentageA = 24900000/2081`, `p2026.akGrensB = 11965`
and `11965 < 24900000/2081 < 11965,41` (art. 8.11 lid 2 a and b). -/
theorem arbeidskorting_window_bounds :
    p2026.akMaximumA / p2026.akPercentageA = 24900000 / 2081 ∧ p2026.akGrensB = 11965
    ∧ (11965 : ℚ) < 24900000 / 2081 ∧ (24900000 : ℚ) / 2081 < 11965.41 := by
  decide +kernel

/-- Above the window the two-segment formula overstates the arbeidskorting (helper for
`arbeidskorting_two_segments_iff`). Exact claim: for `x > 996 / 8,324%`,
`arbeidskorting p2026 x < 8,324% × x + 31,009% × (x − 11965)` (art. 8.11 lid 2 a to d). -/
theorem ak_above_window_lt {x : Euro} (h : 11965 < x) (hw : 996 / pct 8.324 < x) :
    arbeidskorting p2026 x < pct 8.324 * x + pct 31.009 * (x - 11965) := by
  have hw' : 24900000 / 2081 < x := by
    have := hw
    norm_num [pct] at this
    exact this
  have hA : arbeidskortingA p2026 x ≤ 996 := min_le_right _ _
  have hAB : arbeidskortingAB p2026 x
      ≤ arbeidskortingA p2026 x + pct 31.009 * voorZoverMeerDan x 11965 := min_le_left _ _
  have hABC1 : arbeidskortingABC p2026 x
      ≤ arbeidskortingAB p2026 x + pct 1.950 * voorZoverMeerDan x 25845 := min_le_left _ _
  have hABC2 : arbeidskortingABC p2026 x ≤ 5685 := min_le_right _ _
  have hD : 0 ≤ pct 6.51 * voorZoverMeerDan x 45592 :=
    mul_nonneg (by norm_num [pct]) (le_max_left _ _)
  have hAK : arbeidskorting p2026 x ≤ max 0 (arbeidskortingABC p2026 x) :=
    max_le_max le_rfl (by simp only [p2026]; linarith)
  have hpos : 0 < pct 8.324 * x + pct 31.009 * (x - 11965) := by norm_num [pct]; linarith
  have hlt : arbeidskortingABC p2026 x < pct 8.324 * x + pct 31.009 * (x - 11965) := by
    rcases le_total x 25845 with hx | hx
    · rw [voorZoverMeerDan_of_ge hx] at hABC1
      rw [voorZoverMeerDan_of_le h.le] at hAB
      norm_num [pct] at hABC1 hAB hA ⊢
      linarith
    · norm_num [pct] at hABC2 ⊢
      linarith
  exact lt_of_le_of_lt hAK (max_lt hpos hlt)

/-- Above 11.965 the arbeidskorting is 8,324% of the whole arbeidsinkomen plus 31,009% of the
part above 11.965 exactly up to 996 / 8,324%, and nowhere further up.
Exact claim: for every `x > 11965`, `arbeidskorting p2026 x = 8,324% × x + 31,009% × (x − 11965)`
if and only if `x ≤ 996 / 8,324%`; and for `x > 996 / 8,324%` the credit is strictly smaller than
that formula (art. 8.11 lid 2 a to d, first sentence). -/
theorem arbeidskorting_two_segments_iff {x : Euro} (h : 11965 < x) :
    (arbeidskorting p2026 x = pct 8.324 * x + pct 31.009 * (x - 11965) ↔ x ≤ 996 / pct 8.324)
    ∧ (996 / pct 8.324 < x →
      arbeidskorting p2026 x < pct 8.324 * x + pct 31.009 * (x - 11965)) := by
  have hgt : 996 / pct 8.324 < x →
      arbeidskorting p2026 x < pct 8.324 * x + pct 31.009 * (x - 11965) :=
    ak_above_window_lt h
  refine ⟨⟨fun heq => ?_, ak_window h⟩, hgt⟩
  by_contra hw
  have := hgt (not_le.mp hw)
  rw [heq] at this
  exact lt_irrefl _ this

/-- In the window every extra euro of arbeidsinkomen adds 39,333 cents of arbeidskorting.
Exact claim: for `11965 < x ≤ y ≤ 996 / 8,324%`,
`arbeidskorting p2026 y − arbeidskorting p2026 x = (8,324% + 31,009%) × (y − x)` (art. 8.11
lid 2 a and b). -/
theorem arbeidskorting_slope_in_window {x y : Euro} (hx : 11965 < x) (hxy : x ≤ y)
    (hy : y ≤ 996 / pct 8.324) :
    arbeidskorting p2026 y - arbeidskorting p2026 x = (pct 8.324 + pct 31.009) * (y - x) := by
  rw [ak_window hx (le_trans hxy hy), ak_window (lt_of_lt_of_le hx hxy) hy]
  ring

/-- In the window an employee's tax and premium after credits is a falling line: 31,009% of
11.965, minus 3.115, minus 3,583% of the wage.
Exact claim: for `11965 < x ≤ 996 / 8,324%`, an employee with wage `x` owes
`31,009% × 11965 − 3115 − 3,583% × x` (= 595,22685 − 3,583% × x, between 166,50 and 166,53).
Rests on art. 2.10 lid 1 (8,10%), Wfsv 10 (27,65%), art. 8.10 (3.115), art. 8.11 lid 2 a and b
(first sentence only; the wage-tax floor of the second sentence is not modelled), 8.8. -/
theorem employee_due_in_window {x : Euro} (h1 : 11965 < x) (h2 : x ≤ 996 / pct 8.324) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x }
    = pct 31.009 * 11965 - 3115 - pct 3.583 * x := by
  have hw : 996 / pct 8.324 < 11966 := by norm_num [pct]
  rw [employee_due_eq x false, tax_first_bracket (by linarith) (by linarith),
    premium_below_aow_age (by linarith), min_eq_left (by linarith), ahk_full (by linarith),
    ak_window h1 h2, iack_without_right]
  rw [max_eq_right (by norm_num [pct]; linarith)]
  norm_num [pct]
  ring

/-- In the window a higher wage means LESS tax and premium after credits: every extra euro
lowers what the employee owes by 3,583 cents, a marginal rate of −3,583%
(8,10% + 27,65% − 8,324% − 31,009%).
Exact claim: for `11965 < x < y ≤ 996 / 8,324%`, an employee with wage `y` owes
`3,583% × (y − x)` less than one with wage `x`, so strictly less. The rate is
`gecombineerdHeffingspercentage p2026 − 8,324% − 31,009% = −3,583%`. Rests on art. 2.10 lid 1,
Wfsv 10, art. 8.10, 8.11 lid 2 a and b, 8.8.
Holds for arbeidskorting under the first sentence of art. 8.11 lid 2. For an employee whose
payroll granted a higher arbeidskorting (art. 22a Wet LB 1964, rounded up to whole euros in
practice), the second sentence makes that the minimum and the fall can disappear; the module does
not model that floor. -/
theorem employee_due_falls_in_window {x y : Euro} (hx : 11965 < x) (hxy : x < y)
    (hy : y ≤ 996 / pct 8.324) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := y, arbeidsinkomen := y }
      - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x }
      = -(pct 3.583) * (y - x)
    ∧ Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := y, arbeidsinkomen := y }
      < Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x }
    ∧ gecombineerdHeffingspercentage p2026 - p2026.akPercentageA - p2026.akPercentageB
      = -(pct 3.583) := by
  rw [employee_due_in_window (lt_trans hx hxy) hy, employee_due_in_window hx (le_trans hxy.le hy)]
  refine ⟨by ring, by norm_num [pct]; linarith, by decide +kernel⟩

/-- On both sides of the window the employee's net levy rises again: just below it each extra
euro costs 27,426 cents (35,75% − 8,324%), just above it 4,741 cents (35,75% − 31,009%).
Exact claim: for `3115 / (35,75% − 8,324%) ≤ x < y ≤ 11965` (from 11.357,84, where something is
first due) the employee with wage `y` owes `(35,75% − 8,324%) × (y − x)` more than with wage
`x`; for `996 / 8,324% ≤ x < y ≤ 11965 + 4304 / 31,009%` (to 25.844,84) he owes
`(35,75% − 31,009%) × (y − x)` more. Rests on art. 2.10 lid 1, Wfsv 10, art. 8.10, 8.11 lid 2 a
and b (first sentence only, as the module models it), 8.8. -/
theorem employee_marginal_rate_around_window :
    (∀ x y : Euro, 3115 / (pct 35.75 - pct 8.324) ≤ x → x < y → y ≤ 11965 →
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := y, arbeidsinkomen := y }
        - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := x, arbeidsinkomen := x }
        = (pct 35.75 - pct 8.324) * (y - x))
    ∧ (∀ x y : Euro, 996 / pct 8.324 ≤ x → x < y → y ≤ 11965 + 4304 / pct 31.009 →
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := y, arbeidsinkomen := y }
        - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := x, arbeidsinkomen := x }
        = (pct 35.75 - pct 31.009) * (y - x)) := by
  have hl : (11357 : ℚ) < 3115 / (pct 35.75 - pct 8.324) := by norm_num [pct]
  have hw : (11965 : ℚ) < 996 / pct 8.324 := by norm_num [pct]
  have hc : 11965 + 4304 / pct 31.009 < 25845 := by norm_num [pct]
  constructor
  · intro x y hx hxy hy
    rw [employee_due_eq y false, employee_due_eq x false,
      tax_first_bracket (by linarith) (by linarith), tax_first_bracket (by linarith) (by linarith),
      premium_below_aow_age (by linarith), premium_below_aow_age (by linarith),
      min_eq_left (by linarith), min_eq_left (by linarith),
      ahk_full (by linarith), ahk_full (by linarith),
      ak_below_window (by linarith) hy, ak_below_window (by linarith) (by linarith),
      iack_without_right, iack_without_right]
    have hx' : 3115 ≤ (pct 35.75 - pct 8.324) * x := by
      rw [div_le_iff₀ (by norm_num [pct])] at hx
      linarith
    rw [max_eq_right (by norm_num [pct] at hx' ⊢; linarith),
      max_eq_right (by norm_num [pct] at hx' ⊢; linarith)]
    norm_num [pct]
    ring
  · intro x y hx hxy hy
    rw [employee_due_eq y false, employee_due_eq x false,
      tax_first_bracket (by linarith) (by linarith), tax_first_bracket (by linarith) (by linarith),
      premium_below_aow_age (by linarith), premium_below_aow_age (by linarith),
      min_eq_left (by linarith), min_eq_left (by linarith),
      ahk_full (by linarith), ahk_full (by linarith),
      ak_after_window (by linarith) hy, ak_after_window hx (by linarith),
      iack_without_right, iack_without_right]
    rw [max_eq_right (by norm_num [pct] at hx ⊢; linarith),
      max_eq_right (by norm_num [pct] at hx ⊢; linarith)]
    norm_num [pct]
    ring

/-! ## 3. The algemene heffingskorting reaches nil before 78.426 -/

/-- The algemene heffingskorting is nil exactly from 29.736 + 3.115 / 6,398% = 78.423,0897...,
and positive below it.
Exact claim: `algemeneHeffingskorting p2026 v = 0 ↔ 29736 + 3115 / 6,398% ≤ v` for every `v`
(art. 8.10 lid 2). -/
theorem algemeneHeffingskorting_eq_zero_iff (v : Euro) :
    algemeneHeffingskorting p2026 v = 0 ↔ 29736 + 3115 / pct 6.398 ≤ v := by
  unfold algemeneHeffingskorting verminderdTotNihil
  rw [max_eq_left_iff]
  rcases le_total v 29736 with h | h
  · rw [voorZoverMeerDan_of_ge (by simpa [p2026] using h)]
    norm_num [p2026, pct]
    linarith
  · rw [voorZoverMeerDan_of_le (by simpa [p2026] using h)]
    norm_num [p2026, pct]
    constructor <;> intro <;> linarith

/-- The zero point lies 2,91 euro before the 78.426 at which the Belastingdienst tables end the
phase-out and the top bracket starts.
Exact claim: `29736 + 3115 / 6,398% = 35839352/457`, and `78426 − 35839352/457 = 1330/457`
(art. 8.10 lid 2, art. 2.10 lid 1). -/
theorem ahk_zero_point_value :
    29736 + 3115 / pct 6.398 = 35839352 / 457
    ∧ (78426 : ℚ) - 35839352 / 457 = 1330 / 457
    ∧ (78423.08 : ℚ) < 35839352 / 457 ∧ (35839352 : ℚ) / 457 < 78423.09 := by
  decide +kernel

/-- Above 45.592 and before the zero point, an employee pays 50,468% on each extra euro:
37,56% tax, 6,398% lost algemene heffingskorting, 6,51% lost arbeidskorting.
Exact claim: for `45592 ≤ x < y ≤ 29736 + 3115 / 6,398%`, the employee with wage `y` owes
`(37,56% + 6,398% + 6,51%) × (y − x)` more than with wage `x`. Rests on art. 2.10 lid 1, Wfsv 8
lid 3, art. 8.10 lid 2, 8.11 lid 2 d, 8.8. -/
theorem employee_marginal_rate_before_ahk_zero {x y : Euro} (hx : 45592 ≤ x) (hxy : x < y)
    (hy : y ≤ 29736 + 3115 / pct 6.398) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := y, arbeidsinkomen := y }
      - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x }
      = (pct 37.56 + pct 6.398 + pct 6.51) * (y - x) := by
  have hz : 29736 + 3115 / pct 6.398 < 78424 := by norm_num [pct]
  have hk : (78424 : ℚ) < 45592 + 5685 / pct 6.51 := by norm_num [pct]
  rw [employee_due_eq y false, employee_due_eq x false,
    tax_second_bracket (by linarith) (by linarith), tax_second_bracket (by linarith) (by linarith),
    premium_below_aow_age (by linarith), premium_below_aow_age (by linarith),
    min_eq_right (by linarith), min_eq_right (by linarith),
    ahk_phaseout (by linarith) hy, ahk_phaseout (by linarith) (by linarith),
    ak_phaseout (by linarith) (by linarith), ak_phaseout (by linarith) (by linarith),
    iack_without_right, iack_without_right]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  ring

/-- From the zero point of the algemene heffingskorting up to 78.426 the employee's marginal
rate DIPS to 44,07% (37,56% tax plus 6,51% lost arbeidskorting): the phase-out has ended and the
top bracket has not begun.
Exact claim: for `29736 + 3115 / 6,398% ≤ x < y ≤ 78426`, the employee with wage `y` owes
`(37,56% + 6,51%) × (y − x)` more than with wage `x`. Rests on art. 2.10 lid 1, Wfsv 8 lid 3,
art. 8.10 lid 2, 8.11 lid 2 d, 8.8. -/
theorem employee_marginal_rate_dip {x y : Euro} (hx : 29736 + 3115 / pct 6.398 ≤ x)
    (hxy : x < y) (hy : y ≤ 78426) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := y, arbeidsinkomen := y }
      - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x }
      = (pct 37.56 + pct 6.51) * (y - x) := by
  have hz : (78423 : ℚ) < 29736 + 3115 / pct 6.398 := by norm_num [pct]
  have hk : (78426 : ℚ) < 45592 + 5685 / pct 6.51 := by norm_num [pct]
  rw [employee_due_eq y false, employee_due_eq x false,
    tax_second_bracket (by linarith) hy, tax_second_bracket (by linarith) (by linarith),
    premium_below_aow_age (by linarith), premium_below_aow_age (by linarith),
    min_eq_right (by linarith), min_eq_right (by linarith),
    (algemeneHeffingskorting_eq_zero_iff y).2 (by linarith),
    (algemeneHeffingskorting_eq_zero_iff x).2 hx,
    ak_phaseout (by linarith) (by linarith), ak_phaseout (by linarith) (by linarith),
    iack_without_right, iack_without_right]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  ring

/-- Above 78.426 (and while some arbeidskorting is left) the employee's marginal rate is 56,01%:
49,50% tax plus 6,51% lost arbeidskorting.
Exact claim: for `78426 < x < y ≤ 45592 + 5685 / 6,51%` (= 132.919,19), the employee with wage
`y` owes `(49,50% + 6,51%) × (y − x)` more than with wage `x`. Rests on art. 2.10 lid 1, Wfsv 8
lid 3, art. 8.10 lid 2, 8.11 lid 2 d, 8.8. -/
theorem employee_marginal_rate_top {x y : Euro} (hx : 78426 < x) (hxy : x < y)
    (hy : y ≤ 45592 + 5685 / pct 6.51) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := y, arbeidsinkomen := y }
      - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x }
      = (pct 49.50 + pct 6.51) * (y - x) := by
  have hz : 29736 + 3115 / pct 6.398 < 78426 := by norm_num [pct]
  rw [employee_due_eq y false, employee_due_eq x false,
    tax_third_bracket (by linarith), tax_third_bracket hx,
    premium_below_aow_age (by linarith), premium_below_aow_age (by linarith),
    min_eq_right (by linarith), min_eq_right (by linarith),
    (algemeneHeffingskorting_eq_zero_iff y).2 (by linarith),
    (algemeneHeffingskorting_eq_zero_iff x).2 (by linarith),
    ak_phaseout (by linarith) hy, ak_phaseout (by linarith) (by linarith),
    iack_without_right, iack_without_right]
  rw [max_eq_right (by norm_num [pct] at hy ⊢; linarith),
    max_eq_right (by norm_num [pct] at hy ⊢; linarith)]
  ring

/-! ## 4. IACK: only the partner with the lower arbeidsinkomen -/

/-- A parent with a qualifying child and one partner has the right to the IACK exactly when his
arbeidsinkomen is above 6.239 and below the partner's, or equal to it and he is the older one.
Exact claim: `iackRecht p2026 a true [⟨b, o, k⟩] = true ↔ 6239 < a ∧ (a < b ∨ (a = b ∧ o = true))`
(art. 8.14a lid 1 a and c, lid 3). Statute only: the short-partnership flag `k` plays no part;
the policy approval for partnerships under six months is `iackRechtMetGoedkeuring`. -/
theorem iackRecht_one_partner_iff (a b : Euro) (o k : Bool) :
    iackRecht p2026 a true [⟨b, o, k⟩] = true ↔ 6239 < a ∧ (a < b ∨ (a = b ∧ o = true)) := by
  simp only [iackRecht, lagerArbeidsinkomenDan, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  rfl

/-- A parent's IACK given one partner: the IACK on his own arbeidsinkomen if he is the lower
earner (the older one on a tie), else nil.
Exact claim: `inkomensafhankelijkeCombinatiekorting p2026 a (iackRecht p2026 a true [⟨b, o, k⟩])
= if a < b ∨ (a = b ∧ o = true) then inkomensafhankelijkeCombinatiekorting p2026 a true else 0`
(art. 8.14a lid 1 to 3). -/
theorem iack_one_partner (a b : Euro) (o k : Bool) :
    inkomensafhankelijkeCombinatiekorting p2026 a (iackRecht p2026 a true [⟨b, o, k⟩])
    = if a < b ∨ (a = b ∧ o = true) then inkomensafhankelijkeCombinatiekorting p2026 a true
      else 0 := by
  have hlow : a ≤ 6239 → inkomensafhankelijkeCombinatiekorting p2026 a true = 0 := by
    intro ha
    show min (p2026.iackPercentage * voorZoverMeerDan a p2026.iackGrens) p2026.iackMaximum = 0
    rw [voorZoverMeerDan_of_ge (by simpa [p2026] using ha), mul_zero]
    norm_num [p2026]
  by_cases hc : a < b ∨ (a = b ∧ o = true)
  · rw [ite_eq_left hc]
    by_cases ha : 6239 < a
    · rw [(iackRecht_one_partner_iff a b o k).2 ⟨ha, hc⟩]
    · have hr : iackRecht p2026 a true [⟨b, o, k⟩] = false := by
        rw [Bool.eq_false_iff]
        intro h
        exact ha ((iackRecht_one_partner_iff a b o k).1 h).1
      rw [hr, hlow (not_lt.mp ha)]
      rfl
  · rw [ite_eq_right hc]
    have hr : iackRecht p2026 a true [⟨b, o, k⟩] = false := by
      rw [Bool.eq_false_iff]
      intro h
      exact hc ((iackRecht_one_partner_iff a b o k).1 h).2
    rw [hr]
    rfl

/-- The lower-earning parent gets 11,45% of his arbeidsinkomen above 6.239, at most 3.032; the
higher-earning parent gets nothing.
Exact claim: for `6239 < a < b`, the IACK of the parent with `a` (partner record `⟨b, o, k⟩`) is
`min (11,45% × (a − 6239)) 3032`, and for `b < a` it is nil (art. 8.14a lid 1 c and lid 2). -/
theorem iack_lower_and_higher_parent {a b : Euro} (o k : Bool) :
    (6239 < a → a < b → inkomensafhankelijkeCombinatiekorting p2026 a
        (iackRecht p2026 a true [⟨b, o, k⟩]) = min (pct 11.45 * (a - 6239)) 3032)
    ∧ (b < a → inkomensafhankelijkeCombinatiekorting p2026 a
        (iackRecht p2026 a true [⟨b, o, k⟩]) = 0) := by
  constructor
  · intro ha hab
    rw [iack_one_partner, ite_eq_left (Or.inl hab)]
    show min (p2026.iackPercentage * voorZoverMeerDan a p2026.iackGrens) p2026.iackMaximum = _
    rw [voorZoverMeerDan_of_le (by simp only [p2026]; linarith)]
    rfl
  · intro hba
    rw [iack_one_partner, ite_eq_right (by rintro (h | ⟨h, _⟩) <;> linarith)]

/-- Earning more than the partner instead of less costs the whole IACK at once: one euro of extra
arbeidsinkomen can cost 3.032.
Exact claim: for `6239 < a < b < a'`, the parent's IACK at `a` minus that at `a'` (partner
income `b` both times) is `min (11,45% × (a − 6239)) 3032`; and for every partner income
`b ≥ 7492731/229 + 1/2` (32.719,85), the IACK at `b − 1/2` is 3.032 and at `b + 1/2` it is nil
(art. 8.14a lid 1 c and lid 2). -/
theorem iack_cliff_at_partner_income (o k : Bool) :
    (∀ a a' b : Euro, 6239 < a → a < b → b < a' →
      inkomensafhankelijkeCombinatiekorting p2026 a (iackRecht p2026 a true [⟨b, o, k⟩])
        - inkomensafhankelijkeCombinatiekorting p2026 a' (iackRecht p2026 a' true [⟨b, o, k⟩])
      = min (pct 11.45 * (a - 6239)) 3032)
    ∧ (∀ b : Euro, 7492731 / 229 + 1 / 2 ≤ b →
      inkomensafhankelijkeCombinatiekorting p2026 (b - 1 / 2)
          (iackRecht p2026 (b - 1 / 2) true [⟨b, o, k⟩]) = 3032
      ∧ inkomensafhankelijkeCombinatiekorting p2026 (b + 1 / 2)
          (iackRecht p2026 (b + 1 / 2) true [⟨b, o, k⟩]) = 0) := by
  constructor
  · intro a a' b ha hab hba
    rw [(iack_lower_and_higher_parent o k).1 ha hab, (iack_lower_and_higher_parent o k).2 hba,
      sub_zero]
  · intro b hb
    have h1 : (7492731 : ℚ) / 229 > 6239 := by norm_num
    refine ⟨?_, (iack_lower_and_higher_parent o k).2 (by linarith)⟩
    rw [(iack_lower_and_higher_parent o k).1 (by linarith) (by linarith),
      min_eq_right (by norm_num [pct] at hb ⊢; linarith)]

/-- For a parent earning between 45.592 and 78.423, crossing the partner's arbeidsinkomen raises
what he owes by the whole 3.032 on top of the normal 50,468% marginal rate: one euro more wage
costs 3.032,50.
Exact claim: for `45592 ≤ a < b < a' ≤ 29736 + 3115 / 6,398%`, a parent with a qualifying child
(IACK right per `iackRecht p2026 _ true [⟨b, o, k⟩]`) owes at wage `a'` exactly
`3032 + (37,56% + 6,398% + 6,51%) × (a' − a)` more than at wage `a`. Rests on art. 8.14a lid 1 c
and lid 2, art. 2.10, Wfsv 10, art. 8.10, 8.11, 8.8. -/
theorem parent_due_jumps_when_crossing_partner {a a' b : Euro} (o k : Bool) (ha : 45592 ≤ a)
    (hab : a < b) (hba : b < a') (ha' : a' ≤ 29736 + 3115 / pct 6.398) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := a', arbeidsinkomen := a',
          iackRecht := iackRecht p2026 a' true [⟨b, o, k⟩] }
      - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := a, arbeidsinkomen := a,
          iackRecht := iackRecht p2026 a true [⟨b, o, k⟩] }
      = 3032 + (pct 37.56 + pct 6.398 + pct 6.51) * (a' - a) := by
  have hz : 29736 + 3115 / pct 6.398 < 78424 := by norm_num [pct]
  have hk : (78424 : ℚ) < 45592 + 5685 / pct 6.51 := by norm_num [pct]
  rw [employee_due_eq a', employee_due_eq a, (iack_lower_and_higher_parent o k).2 hba,
    (iack_lower_and_higher_parent o k).1 (by linarith) hab,
    min_eq_right (by norm_num [pct]; linarith),
    tax_second_bracket (by linarith) (by linarith), tax_second_bracket (by linarith) (by linarith),
    premium_below_aow_age (by linarith), premium_below_aow_age (by linarith),
    min_eq_right (by linarith), min_eq_right (by linarith),
    ahk_phaseout (by linarith) ha', ahk_phaseout (by linarith) (by linarith),
    ak_phaseout (by linarith) (by linarith), ak_phaseout (by linarith) (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  ring

/-- Concrete case: with a partner earning 50.000, a parent who earns 50.000,50 instead of
49.999,50 owes 3.032,50468 more.
Exact claim: the difference of `Inkomstenbelasting.verschuldigd jaar2026` between wage 50000,5
and wage 49999,5, with IACK right per `iackRecht p2026 _ true [⟨50000, o, k⟩]`, is 3032,50468
(art. 8.14a, 2.10, 8.10, 8.11, 8.8; from `parent_due_jumps_when_crossing_partner`). -/
theorem parent_due_jump_example (o k : Bool) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := 50000.5, arbeidsinkomen := 50000.5,
          iackRecht := iackRecht p2026 50000.5 true [⟨50000, o, k⟩] }
      - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := 49999.5, arbeidsinkomen := 49999.5,
          iackRecht := iackRecht p2026 49999.5 true [⟨50000, o, k⟩] }
      = 3032.50468 := by
  rw [parent_due_jumps_when_crossing_partner o k (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [pct])]
  norm_num [pct]

/-- For the couple the IACK does not jump when one partner overtakes the other: it moves to the
other partner and is always the IACK on the lower of the two arbeidsinkomens, provided both have
the child in their household. If the other partner has no qualifying child, it is lost.
Exact claim: (1) for all `a b o kA kB`, the IACK of A (partner record `⟨b, o, kA⟩`) plus that of
B (partner record `⟨a, !o, kB⟩`, so exactly one of them is the older), both with `kind = true`,
equals `inkomensafhankelijkeCombinatiekorting p2026 (min a b) true`; (2) if B's child condition
fails (`kind = false`) and `b < a`, both are nil (art. 8.14a lid 1 to 3). Partners born on the
same day (the law is silent, lid 3) are not covered. -/
theorem iack_couple_total (a b : Euro) (o kA kB : Bool) :
    inkomensafhankelijkeCombinatiekorting p2026 a (iackRecht p2026 a true [⟨b, o, kA⟩])
      + inkomensafhankelijkeCombinatiekorting p2026 b (iackRecht p2026 b true [⟨a, !o, kB⟩])
      = inkomensafhankelijkeCombinatiekorting p2026 (min a b) true
    ∧ (b < a → inkomensafhankelijkeCombinatiekorting p2026 a (iackRecht p2026 a true [⟨b, o, kA⟩])
      + inkomensafhankelijkeCombinatiekorting p2026 b (iackRecht p2026 b false [⟨a, !o, kB⟩])
      = 0) := by
  constructor
  · rw [iack_one_partner, iack_one_partner]
    rcases lt_trichotomy a b with h | rfl | h
    · rw [ite_eq_left (Or.inl h), ite_eq_right (by rintro (h' | ⟨h', _⟩) <;> linarith),
        add_zero, min_eq_left h.le]
    · cases o <;> simp
    · rw [ite_eq_right (by rintro (h' | ⟨h', _⟩) <;> linarith), ite_eq_left (Or.inl h),
        zero_add, min_eq_right h.le]
  · intro hba
    have hB : iackRecht p2026 b false [⟨a, !o, kB⟩] = false := by
      simp [iackRecht]
    rw [(iack_lower_and_higher_parent o kA).2 hba, hB, zero_add]
    rfl

/-! ## 5. The cap of art. 8.8 -/

/-- Credits never make what is due negative, for any parameters, person and levy, and nothing is
due exactly when the credit covers the levy.
Exact claim: for all `p q heffing`, `0 ≤ verschuldigd p q heffing`, and `verschuldigd p q heffing
= 0 ↔ heffing ≤ gecombineerdeHeffingskortingVoorMaximum p q` (art. 8.8, 2.7, Wfsv 9). The
increase of art. 8.9, which can turn the result into a payment to the taxpayer, is separate
(`verhogingMinstverdienendePartner`) and not part of `verschuldigd`. -/
theorem due_after_credits_nonneg (p : Parameters) (q : Persoon) (heffing : Euro) :
    0 ≤ verschuldigd p q heffing
    ∧ (verschuldigd p q heffing = 0 ↔ heffing ≤ gecombineerdeHeffingskortingVoorMaximum p q) := by
  rw [verschuldigd_eq]
  refine ⟨le_max_left _ _, ?_⟩
  rw [max_eq_left_iff]
  constructor <;> intro h <;> linarith

/-- Income tax and premium computed separately, each with its own share of the credit and the
cross-offsets of art. 2.7 lid 3 and Wfsv 9 lid 2, add up to the capped total, for every person,
every premium liability and every split of the levy into tax and premium.
Exact claim: for all `p q B P`, `verschuldigdeInkomstenbelasting B hkIB P hkVV +
verschuldigdePremie P hkVV B hkIB = verschuldigd p q (B + P)`, with `hkIB` the art. 8.3 part and
`hkVV` the Wfsv 12 parts of `q`'s credits. It rests on the module's reading that each offset
("verrekenen") stops at nil, which the text of art. 2.7 lid 3 and Wfsv 9 lid 2 does not spell out
(`verschuldigdeInkomstenbelasting`). -/
theorem split_over_tax_and_premium_irrelevant (p : Parameters) (q : Persoon) (B P : Euro) :
    verschuldigdeInkomstenbelasting B (heffingskortingInkomstenbelasting p (kortingen p q)) P
        (heffingskortingVolksverzekeringen p (kortingen p q) q.premieplicht)
      + verschuldigdePremie P (heffingskortingVolksverzekeringen p (kortingen p q) q.premieplicht)
        B (heffingskortingInkomstenbelasting p (kortingen p q))
    = verschuldigd p q (B + P) := by
  rw [verschuldigd_som, verschuldigd_eq]
  rfl

/-- For someone liable for all three premiums all year, income tax plus premium due is the levy
minus the plain sum of the seven credits, or nil: the split of art. 8.3 to 8.6 is irrelevant.
Exact claim: if `q.premieplicht = ⟨1, 1, 1⟩`, then for every income tax `B` and premium `P`,
`verschuldigdeInkomstenbelasting B hkIB P hkVV + verschuldigdePremie P hkVV B hkIB
= max 0 (B + P − standaardheffingskorting p2026 q)` (art. 8.2 to 8.8, 2.7, Wfsv 9 and 12). -/
theorem total_due_full_premium_liability (q : Persoon) (hq : q.premieplicht = ⟨1, 1, 1⟩)
    (B P : Euro) :
    verschuldigdeInkomstenbelasting B (heffingskortingInkomstenbelasting p2026 (kortingen p2026 q))
        P (heffingskortingVolksverzekeringen p2026 (kortingen p2026 q) q.premieplicht)
      + verschuldigdePremie P
        (heffingskortingVolksverzekeringen p2026 (kortingen p2026 q) q.premieplicht) B
        (heffingskortingInkomstenbelasting p2026 (kortingen p2026 q))
    = max 0 (B + P - standaardheffingskorting p2026 q) := by
  rw [split_over_tax_and_premium_irrelevant, verschuldigd_eq,
    voorMaximum_volledigPremieplichtig _ _ (by decide +kernel) (by decide +kernel) hq]

/-- In 2026 the combined credit before the cap is never negative when the premium-liability
fractions and the exempt green investments are not negative.
Exact claim: `0 ≤ gecombineerdeHeffingskortingVoorMaximum p2026 q` when `q.premieplicht.aow`,
`.anw`, `.wlz` and `q.groeneVrijstelling` are `≥ 0` (art. 8.2 to 8.19, Wfsv 12). -/
theorem credit_nonneg_2026 (q : Persoon) (h1 : 0 ≤ q.premieplicht.aow)
    (h2 : 0 ≤ q.premieplicht.anw) (h3 : 0 ≤ q.premieplicht.wlz) (hg : 0 ≤ q.groeneVrijstelling) :
    0 ≤ gecombineerdeHeffingskortingVoorMaximum p2026 q := by
  have hahk : 0 ≤ algemeneHeffingskorting p2026 q.verzamelinkomen := le_max_left _ _
  have hak : 0 ≤ arbeidskorting p2026 q.arbeidsinkomen := le_max_left _ _
  have hiack : 0 ≤ inkomensafhankelijkeCombinatiekorting p2026 q.arbeidsinkomen q.iackRecht := by
    unfold inkomensafhankelijkeCombinatiekorting
    split_ifs
    · exact le_min (mul_nonneg (by norm_num [p2026, pct]) (le_max_left _ _))
        (by norm_num [p2026])
    · exact le_rfl
  have hjgk :
      0 ≤ jonggehandicaptenkorting p2026 (jonggehandicaptenkortingGeldt q.wajong q.aow) := by
    unfold jonggehandicaptenkorting
    split_ifs <;> norm_num [p2026]
  have houk : 0 ≤ (if ouderenkortingGeldt q.aow then ouderenkorting p2026 q.verzamelinkomen
      else 0) := by
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have haok : 0 ≤ alleenstaandeOuderenkorting p2026
      (q.alleenstaandeOuderenkortingRecht && ouderenkortingGeldt q.aow) := by
    unfold alleenstaandeOuderenkorting
    split_ifs <;> norm_num [p2026]
  have hgr : 0 ≤ kortingGroeneBeleggingen p2026 q.groeneVrijstelling :=
    mul_nonneg (by norm_num [p2026, pct]) hg
  have hA : 0 ≤ deelMetAowDeel (kortingen p2026 q) := by
    simp only [deelMetAowDeel, kortingen]
    linarith
  have hZ : 0 ≤ deelZonderAowDeel (kortingen p2026 q) := by
    simp only [deelZonderAowDeel, kortingen]
    linarith
  simp only [gecombineerdeHeffingskortingVoorMaximum, heffingskortingInkomstenbelasting,
    heffingskortingVolksverzekeringen, heffingskortingAow, heffingskortingAnw, heffingskortingWlz]
  generalize deelMetAowDeel (kortingen p2026 q) = A at *
  generalize deelZonderAowDeel (kortingen p2026 q) = Z at *
  simp only [gecombineerdHeffingspercentage, p2026, pct]
  norm_num
  nlinarith [mul_nonneg h1 hA, mul_nonneg h2 hA, mul_nonneg h2 hZ, mul_nonneg h3 hA,
    mul_nonneg h3 hZ]

/-- In the whole 2026 assessment, what is due is never negative and never more than the levy
(when the levy is positive): the credits only lower it, and at most to nil.
Exact claim: for every return `a`, `0 ≤ Inkomstenbelasting.verschuldigd jaar2026 a ≤
max 0 (gecombineerdeInkomensheffing jaar2026 a)` (art. 8.8, 2.7, Wfsv 9 and 12). The assessment
leaves out the payout of art. 8.9, which can make the result negative (section 7). -/
theorem assessment_due_between_nil_and_levy (a : Inkomstenbelasting.Aangifte) :
    0 ≤ Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026 a
    ∧ Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026 a
      ≤ max 0 (Inkomstenbelasting.gecombineerdeInkomensheffing Inkomstenbelasting.jaar2026 a) := by
  have hf : 0 ≤ premieplichtAowFractie a.aow := by
    cases a.aow <;> simp only [premieplichtAowFractie] <;> positivity
  have hC : 0 ≤ gecombineerdeHeffingskortingVoorMaximum p2026
      (Inkomstenbelasting.persoon Inkomstenbelasting.jaar2026 a) :=
    credit_nonneg_2026 _ hf (by norm_num [Inkomstenbelasting.persoon, premieplichtIngezetene])
      (by norm_num [Inkomstenbelasting.persoon, premieplichtIngezetene])
      (by norm_num [Inkomstenbelasting.persoon])
  have hp : Inkomstenbelasting.jaar2026.kortingen = p2026 := rfl
  rw [Inkomstenbelasting.verschuldigd, verschuldigd_eq, hp]
  exact ⟨le_max_left _ _, max_le_max le_rfl (by linarith)⟩

/-! ## 6. Ouderenkorting: the AOW-age marginal rate -/

/-- The ouderenkorting is nil exactly from a verzamelinkomen of 59.782.
Exact claim: `ouderenkorting p2026 v = 0 ↔ 59782 ≤ v` for every `v` (art. 8.17 lid 2). -/
theorem ouderenkorting_eq_zero_iff (v : Euro) : ouderenkorting p2026 v = 0 ↔ 59782 ≤ v := by
  unfold ouderenkorting verminderdTotNihil
  rw [max_eq_left_iff]
  rcases le_total v 46002 with h | h
  · rw [voorZoverMeerDan_of_ge (by simpa [p2026] using h)]
    norm_num [p2026, pct]
    linarith
  · rw [voorZoverMeerDan_of_le (by simpa [p2026] using h)]
    norm_num [p2026, pct]
    constructor <;> intro <;> linarith

/-- Where the ouderenkorting phases out (46.002 to 59.782), a pensioner pays 55,7545% on each
extra euro: 37,56% tax, 15% lost ouderenkorting and 3,1945% lost algemene heffingskorting (6,398%
times the AOW-age factor 17,85/35,75).
Exact claim: for `46002 ≤ x < y ≤ 59782`, the pensioner with income `y` owes
`(37,56% + 15% + 6,398% × (35,75% − 17,90%)/35,75%) × (y − x)` more than with income `x`, and that
rate is `19932243/35750000`. Rests on art. 2.10 lid 1, Wfsv 10 lid 2, art. 8.7, 8.10 lid 2, 8.17
lid 2, 8.8 and Wfsv 12 lid 1 a. -/
theorem pensioner_marginal_rate_in_overlap {x y : Euro} (hx : 46002 ≤ x) (hxy : x < y)
    (hy : y ≤ 59782) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := y, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
      - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
      = (pct 37.56 + pct 15 + pct 6.398 * ((gecombineerdHeffingspercentage p2026 - p2026.premieAow)
          / gecombineerdHeffingspercentage p2026)) * (y - x)
    ∧ pct 37.56 + pct 15 + pct 6.398 * ((gecombineerdHeffingspercentage p2026 - p2026.premieAow)
          / gecombineerdHeffingspercentage p2026) = 19932243 / 35750000 := by
  have hz : (78423 : ℚ) < 29736 + 3115 / pct 6.398 := by norm_num [pct]
  rw [aow_factor_eq]
  refine ⟨?_, by norm_num [pct]⟩
  rw [pensioner_due_eq y, pensioner_due_eq x,
    tax_second_bracket (by linarith) (by linarith), tax_second_bracket (by linarith) (by linarith),
    premium_at_aow_age (by linarith), premium_at_aow_age (by linarith),
    min_eq_right (by linarith), min_eq_right (by linarith),
    ahk_phaseout (by linarith) (by linarith), ahk_phaseout (by linarith) (by linarith),
    ouk_phaseout (by linarith) hy, ouk_phaseout hx (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  ring

/-- On either side of the ouderenkorting phase-out (38.883 to 46.002, and 59.782 to the zero
point of the algemene heffingskorting) the pensioner's marginal rate is 15 points lower:
40,7545% (37,56% tax and 3,1945% lost algemene heffingskorting).
Exact claim: for `38883 < x < y ≤ 46002`, and for `59782 ≤ x < y ≤ 29736 + 3115 / 6,398%`, the
pensioner with income `y` owes `(37,56% + 6,398% × 357/715) × (y − x)` more than with income `x`,
and `37,56% + 6,398% × 357/715 = 14569743/35750000`. Rests on the same articles as
`pensioner_marginal_rate_in_overlap`. -/
theorem pensioner_marginal_rate_outside_overlap :
    (∀ x y : Euro, 38883 < x → x < y → y ≤ 46002 →
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := y, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
        - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := x, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
        = (pct 37.56 + pct 6.398 * (357 / 715)) * (y - x))
    ∧ (∀ x y : Euro, 59782 ≤ x → x < y → y ≤ 29736 + 3115 / pct 6.398 →
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := y, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
        - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := x, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
        = (pct 37.56 + pct 6.398 * (357 / 715)) * (y - x))
    ∧ pct 37.56 + pct 6.398 * (357 / 715) = 14569743 / 35750000 := by
  have hz : (78423 : ℚ) < 29736 + 3115 / pct 6.398 := by norm_num [pct]
  have hz' : 29736 + 3115 / pct 6.398 < 78424 := by norm_num [pct]
  refine ⟨fun x y hx hxy hy => ?_, fun x y hx hxy hy => ?_, by norm_num [pct]⟩
  · rw [pensioner_due_eq y, pensioner_due_eq x,
      tax_second_bracket (by linarith) (by linarith),
      tax_second_bracket (by linarith) (by linarith),
      premium_at_aow_age (by linarith), premium_at_aow_age (by linarith),
      min_eq_right (by linarith), min_eq_right (by linarith),
      ahk_phaseout (by linarith) (by linarith), ahk_phaseout (by linarith) (by linarith),
      ouk_full hy, ouk_full (by linarith)]
    rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
    ring
  · rw [pensioner_due_eq y, pensioner_due_eq x,
      tax_second_bracket (by linarith) (by linarith),
      tax_second_bracket (by linarith) (by linarith),
      premium_at_aow_age (by linarith), premium_at_aow_age (by linarith),
      min_eq_right (by linarith), min_eq_right (by linarith),
      ahk_phaseout (by linarith) hy, ahk_phaseout (by linarith) (by linarith),
      (ouderenkorting_eq_zero_iff y).2 (by linarith), (ouderenkorting_eq_zero_iff x).2 hx]
    rw [max_eq_right (by norm_num [pct] at hy ⊢; linarith),
      max_eq_right (by norm_num [pct] at hy ⊢; linarith)]
    ring

/-! ## 7. Art. 8.9 under toetsniveau reading (i) -/

/-- Reading (ii) of the toetsniveau for a pensioner is his algemene heffingskorting without its
AOW part. Exact claim: `toetsniveauZonderAowDeel p2026 q = algemeneHeffingskorting p2026 v ×
357/715` for the pensioner `q` with verzamelinkomen `v` (art. 8.3 to 8.6, Wfsv 12 lid 1 a). -/
theorem toetsniveauZonderAowDeel_pensioner (v : Euro) :
    toetsniveauZonderAowDeel p2026
      { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
    = algemeneHeffingskorting p2026 v * (357 / 715) := by
  simp only [toetsniveauZonderAowDeel, heffingskortingInkomstenbelasting,
    heffingskortingVolksverzekeringen, heffingskortingAow, heffingskortingAnw,
    heffingskortingWlz, deelMetAowDeel, deelZonderAowDeel, premieplichtIngezetene,
    premieplichtAowFractie]
  generalize algemeneHeffingskorting p2026 v = A
  simp only [gecombineerdHeffingspercentage, p2026, pct]
  norm_num
  ring

/-- Under toetsniveau reading (i), a pensioner with no ouderenkorting left whose own levy is
below his credit is raised, from his partner's room, to the FULL art. 8.10 amount: more than his
credit would be with no cap at all, by 17,90/35,75 of his algemene heffingskorting. Under reading
(ii) he is raised exactly to his own credit. His net result therefore jumps by that 17,90/35,75
share when his levy crosses his credit.
Exact claim: let `q` be the pensioner with verzamelinkomen `v`, `59782 ≤ v < 29736 + 3115 /
6,398%`, and `k` his credit before the cap. Take art. 8.9 with born before 1963 and the same
partner for more than six months (both `true`) and no double-tax reduction. For every own levy
`h < k` and partner levy `hp` and credit `kp` with `algemeneHeffingskorting p2026 v − h ≤
hp − min kp hp`:
(1) capped credit plus increase (`verhogingMinstverdienendePartner` with `toetsniveau`) is
`algemeneHeffingskorting p2026 v`; (2) `k = algemeneHeffingskorting p2026 v × 357/715`, which is
`algemeneHeffingskorting p2026 v × 17,90%/35,75%` less and so strictly less; (3) with
`toetsniveauZonderAowDeel` the sum is `k`; (4) for a levy `h' ≥ k` there is no increase and the
credit is `k`. Rests on art. 8.8, 8.9 lid 1, 8.10, 8.17, Wfsv 12 lid 1 a. -/
theorem reading_i_raises_pensioner_above_own_credit {v h hp kp : Euro} (hv1 : 59782 ≤ v)
    (hv2 : v < 29736 + 3115 / pct 6.398)
    (hh : h < gecombineerdeHeffingskortingVoorMaximum p2026
      { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar })
    (hroom : algemeneHeffingskorting p2026 v - h ≤ hp - min kp hp) :
    gecombineerdeHeffingskorting p2026
        { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar } h
      + verhogingMinstverdienendePartner true true
        (toetsniveau p2026
          { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar })
        (gecombineerdeHeffingskortingVoorMaximum p2026
          { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }) h hp kp 0
      = algemeneHeffingskorting p2026 v
    ∧ gecombineerdeHeffingskortingVoorMaximum p2026
        { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
      = algemeneHeffingskorting p2026 v
        - algemeneHeffingskorting p2026 v * (p2026.premieAow / gecombineerdHeffingspercentage p2026)
    ∧ gecombineerdeHeffingskortingVoorMaximum p2026
        { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
      < algemeneHeffingskorting p2026 v
    ∧ gecombineerdeHeffingskorting p2026
        { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar } h
      + verhogingMinstverdienendePartner true true
        (toetsniveauZonderAowDeel p2026
          { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar })
        (gecombineerdeHeffingskortingVoorMaximum p2026
          { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }) h hp kp 0
      = gecombineerdeHeffingskortingVoorMaximum p2026
          { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
    ∧ ∀ h' : Euro, gecombineerdeHeffingskortingVoorMaximum p2026
          { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar } ≤ h' →
        gecombineerdeHeffingskorting p2026
            { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar } h'
          + verhogingMinstverdienendePartner true true
            (toetsniveau p2026
              { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar })
            (gecombineerdeHeffingskortingVoorMaximum p2026
              { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }) h' hp kp 0
          = gecombineerdeHeffingskortingVoorMaximum p2026
              { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar } := by
  have hk : gecombineerdeHeffingskortingVoorMaximum p2026
      { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
      = algemeneHeffingskorting p2026 v * (357 / 715) := by
    rw [pensioner_credit_eq, aow_factor_eq, (ouderenkorting_eq_zero_iff v).2 hv1, add_zero]
  have hpos : 0 < algemeneHeffingskorting p2026 v := by
    rcases (le_max_left _ _ : 0 ≤ algemeneHeffingskorting p2026 v).lt_or_eq with h | h
    · exact h
    · exact absurd ((algemeneHeffingskorting_eq_zero_iff v).1 h.symm) (not_le.mpr hv2)
  have hT : toetsniveau p2026
      { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
      = algemeneHeffingskorting p2026 v := rfl
  rw [hk] at hh ⊢
  rw [hT, toetsniveauZonderAowDeel_pensioner]
  generalize algemeneHeffingskorting p2026 v = A at *
  have hmin : min (A * (357 / 715)) h = h := min_eq_right hh.le
  refine ⟨?_, by norm_num [p2026, gecombineerdHeffingspercentage, pct]; ring, by linarith, ?_, ?_⟩
  · unfold gecombineerdeHeffingskorting verhogingMinstverdienendePartner
    rw [hk, hmin, ite_eq_left (by simp [hh, show h < A by linarith]),
      min_eq_left hroom, verminderdTotNihil_of_le (by linarith)]
    ring
  · unfold gecombineerdeHeffingskorting verhogingMinstverdienendePartner
    rw [hk, hmin, ite_eq_left (by simp [hh]),
      min_eq_left (by linarith), verminderdTotNihil_of_le (by linarith)]
    ring
  · intro h' hh'
    unfold gecombineerdeHeffingskorting verhogingMinstverdienendePartner
    rw [hk, min_eq_left hh', ite_eq_right (by simp [not_lt.mpr hh'])]
    ring

/- The hypotheses of `reading_i_raises_pensioner_above_own_credit` hold together, so it is not
vacuous: verzamelinkomen 70.000, own levy 53,55 and a partner with levy 20.000 and credit 5.000
(the numbers of `reading_i_example_with_losses`). -/
example : (59782 : ℚ) ≤ 70000 ∧ (70000 : ℚ) < 29736 + 3115 / pct 6.398
    ∧ (53.55 : ℚ) < gecombineerdeHeffingskortingVoorMaximum p2026
      { verzamelinkomen := 70000, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
    ∧ algemeneHeffingskorting p2026 70000 - 53.55 ≤ 20000 - min 5000 20000 := by
  decide +kernel

/-- A concrete return: a pensioner with box 1 income 70.000 and 69.700 of losses carried
forward. The verzamelinkomen counts the income before loss set-off (70.000), the levy is on the
300 after it (53,55), his credit before the cap is 269,08, yet under reading (i) art. 8.9 lifts
him to the full 538,91 of art. 8.10 and he receives 485,36 net; under reading (ii) he would
receive 215,53.
Exact claim: for the return `a` above and a partner with levy 20.000 and credit 5.000: the
verzamelinkomen is 70.000, the levy 53,55, the credit before the cap `92495487/343750`
(269,08), the assessment `Inkomstenbelasting.verschuldigd` is nil, the toetsniveau 538,90928,
the increase 485,35928 under reading (i) and `k − 53,55` under reading (ii). Rests on art. 2.18,
3.1, 3.150, 8.8, 8.9, 8.10, Wfsv 12. -/
theorem reading_i_example_with_losses :
    let a : Inkomstenbelasting.Aangifte :=
      { aow := .bereiktVoorHetJaar, overigInkomenWerkEnWoning := 70000, arbeidsinkomen := 0,
        teVerrekenenVerliezen := 69700 }
    let q := Inkomstenbelasting.persoon Inkomstenbelasting.jaar2026 a
    let h := Inkomstenbelasting.gecombineerdeInkomensheffing Inkomstenbelasting.jaar2026 a
    let k := gecombineerdeHeffingskortingVoorMaximum p2026 q
    q.verzamelinkomen = 70000 ∧ h = 53.55 ∧ k = 92495487 / 343750
    ∧ Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026 a = 0
    ∧ toetsniveau p2026 q = 538.90928
    ∧ verhogingMinstverdienendePartner true true (toetsniveau p2026 q) k h 20000 5000 0
      = 485.35928
    ∧ verhogingMinstverdienendePartner true true (toetsniveauZonderAowDeel p2026 q) k h 20000 5000 0
      = k - 53.55 := by
  decide +kernel

end NlTax.Theorems.Heffingskortingen
