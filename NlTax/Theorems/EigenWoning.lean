import NlTax.Inkomstenbelasting

/-!
# Theorems: the own home in box 1 (tax year 2026)

Results about `NlTax.Box1.EigenWoning`, alone and in the whole assessment
(`NlTax.Inkomstenbelasting.verschuldigd`).

In this file
1. The eigenwoningforfait (art. 3.112 lid 1): where it jumps and by how much. It never falls when
   the home is worth more.
2. What an extra euro of mortgage interest saves, for costs below and above the forfait, and two
   places where it raises the tax (art. 3.123a, 2.10).
3. The repayment curve (art. 3.119c lid 1), and a decree whose rounded figure lies above it.
4. The limit for renting out a room (art. 3.114 lid 1).

Left out
* In section 2: partners, letting and part of a year. It is about an employee with one main home,
  whose costs are paid in the year they belong to.

Open legal questions: those of `NlTax.Box1.EigenWoning`. Section 3 rests on two of them, the curve
at a zero rate and the monthly rate as one twelfth of the yearly rate.

All amounts are exact.
-/

namespace NlTax.Theorems.EigenWoning

open NlTax NlTax.EigenWoning Filter Topology Set
open NlTax.Inkomstenbelasting (verschuldigd belastbaarInkomenWerkEnWoning jaar2025 jaar2026)

/-! ## The example taxpayer of section 2 -/

/-- An employee who owns a home: wage `x`, WOZ value `woz`, and `k` of deductible costs such as
mortgage interest. Everything else is at its default: under the AOW age, no partner, no box 2 and no
wealth in box 3. -/
@[modelkeuze "voorbeeldprofiel: werknemer met een eigen woning"]
abbrev huiseigenaar (x woz k : Euro) : Inkomstenbelasting.Aangifte :=
  { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) }

/-! ## Helpers -/

/-! ### The rows of the forfait table, and continuity -/

/-- Up to € 12.500 the 2026 forfait is nil. -/
lemma forfait_row0 (w : Euro) (h : w ≤ 12500) : eigenwoningforfait p2026 w = 0 := by
  unfold eigenwoningforfait
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- The 0,10% row of 2026. -/
lemma forfait_row1 (w : Euro) (h1 : 12500 < w) (h2 : w ≤ 25000) :
    eigenwoningforfait p2026 w = pct 0.10 * w := by
  unfold eigenwoningforfait
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- The 0,20% row of 2026. -/
lemma forfait_row2 (w : Euro) (h1 : 25000 < w) (h2 : w ≤ 50000) :
    eigenwoningforfait p2026 w = pct 0.20 * w := by
  unfold eigenwoningforfait
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- The 0,25% row of 2026. -/
lemma forfait_row3 (w : Euro) (h1 : 50000 < w) (h2 : w ≤ 75000) :
    eigenwoningforfait p2026 w = pct 0.25 * w := by
  unfold eigenwoningforfait
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- The 0,35% row of 2026. -/
lemma forfait_row4 (w : Euro) (h1 : 75000 < w) (h2 : w ≤ 1350000) :
    eigenwoningforfait p2026 w = pct 0.35 * w := by
  unfold eigenwoningforfait
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- The top row of 2026: € 4.725 plus 2,35% of the part above € 1.350.000. -/
lemma forfait_row5 (w : Euro) (h : 1350000 < w) :
    eigenwoningforfait p2026 w = 4725 + pct 2.35 * (w - 1350000) := by
  have hm : voorZoverMeerDan w 1350000 = w - 1350000 := max_eq_right (by linarith)
  unfold eigenwoningforfait
  split_ifs <;> norm_num [p2026, pct, hm] at * <;> linarith

/-- A function that rises by at least `J > 0` just to the right of `b` is not continuous at `b`. -/
lemma not_continuousAt_of_jump (f : ℚ → ℚ) (b J r : ℚ) (hJ : 0 < J) (hr : 0 < r)
    (h : ∀ ε, 0 < ε → ε ≤ r → J ≤ f (b + ε) - f b) : ¬ ContinuousAt f b := by
  intro hc
  have hmem : f ⁻¹' Iio (f b + J) ∈ 𝓝 b := hc (Iio_mem_nhds (by linarith))
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hmem
  set ε := min ((u - b) / 2) r with hε
  have hε0 : 0 < ε := lt_min (by linarith) hr
  have hεu : ε ≤ (u - b) / 2 := min_le_left _ _
  have hin : b + ε ∈ Ioo l u := ⟨by linarith, by linarith⟩
  have hlt : f (b + ε) < f b + J := hsub hin
  have := h ε hε0 (min_le_right _ _)
  linarith

/-- A function that agrees near `w` with a function continuous at `w` is continuous at `w`. -/
lemma continuousAt_of_eqOn_Ioo (f g : ℚ → ℚ) (a b w : ℚ) (ha : a < w) (hb : w < b)
    (hg : ContinuousAt g w) (h : ∀ y, a < y → y < b → f y = g y) : ContinuousAt f w := by
  refine hg.congr ?_
  filter_upwards [Ioo_mem_nhds ha hb] with y hy
  exact (h y hy.1 hy.2).symm

/-! ### What the example taxpayer owes -/

/-- The belastbaar inkomen uit werk en woning of this employee: the wage plus what the home adds. -/
lemma belastbaar_werknemer (j : Inkomstenbelasting.Jaar) (x woz k : Euro) :
    belastbaarInkomenWerkEnWoning j (huiseigenaar x woz k) =
      x + saldoEigenWoning j.eigenWoning woz k := by
  simp [belastbaarInkomenWerkEnWoning, Inkomstenbelasting.inkomenWerkEnWoning,
    Inkomstenbelasting.persoonsgebondenAftrekBox1, Inkomstenbelasting.saldoEigenWoning]

/-- What this employee owes: the box 1 levy (tax, the correction of art. 2.10 lid 2 on the costs
`k`, and premium) minus the algemene heffingskorting and the arbeidskorting, and never below nil.
The conditions on the year hold for 2025 and 2026. -/
lemma verschuldigd_werknemer (j : Inkomstenbelasting.Jaar) (x woz k : Euro) (hk : 0 ≤ k)
    (hG : Heffingskortingen.gecombineerdHeffingspercentage j.kortingen ≠ 0)
    (hG' : Heffingskortingen.gecombineerdHeffingspercentage j.kortingen - j.kortingen.premieAow ≠ 0)
    (h3 : Box3.belastbaarInkomenSparenEnBeleggen (Box3.voordeelUitSparenEnBeleggen j.box3 ⟨0, 0, 0⟩)
      none 0 = 0) :
    verschuldigd j (huiseigenaar x woz k) =
      max 0 (Box1.gecombineerdeHeffingBox1 j.box1 .onder false
          (x + saldoEigenWoning j.eigenWoning woz k) k -
        (Heffingskortingen.algemeneHeffingskorting j.kortingen
            (x + saldoEigenWoning j.eigenWoning woz k) +
          Heffingskortingen.arbeidskorting j.kortingen x)) := by
  have hpga : Inkomstenbelasting.persoonsgebondenAftrekBox1 j (huiseigenaar x woz k) = 0 := by
    simp [Inkomstenbelasting.persoonsgebondenAftrekBox1]
  have hy := belastbaar_werknemer j x woz k
  have hb3 : Inkomstenbelasting.belastbaarInkomenSparenEnBeleggen j (huiseigenaar x woz k) = 0 := by
    unfold Inkomstenbelasting.belastbaarInkomenSparenEnBeleggen
      Inkomstenbelasting.voordeelSparenEnBeleggen
    rw [hpga]; simpa using h3
  have hv : Inkomstenbelasting.verzamelinkomen j (huiseigenaar x woz k) =
      x + saldoEigenWoning j.eigenWoning woz k := by
    unfold Inkomstenbelasting.verzamelinkomen
    rw [hb3]
    simp [Inkomstenbelasting.inkomenWerkEnWoning, hpga, Inkomstenbelasting.saldoEigenWoning]
  have hg : Box1.somGrondslagverminderendePosten (Inkomstenbelasting.grondslagverminderendePosten j
      (huiseigenaar x woz k)) = k := by
    simp [Box1.somGrondslagverminderendePosten, Inkomstenbelasting.grondslagverminderendePosten,
      Inkomstenbelasting.aftrekbareKostenEigenWoning, hpga, hk]
  unfold Inkomstenbelasting.verschuldigd
  rw [Heffingskortingen.verschuldigd_eq,
    Heffingskortingen.voorMaximum_volledigPremieplichtig _ _ hG hG' rfl]
  congr 1
  unfold Inkomstenbelasting.gecombineerdeInkomensheffing Inkomstenbelasting.heffingBox1
    Inkomstenbelasting.belastingSparenEnBeleggen
  rw [hy, hg, hb3]
  simp only [Heffingskortingen.standaardheffingskorting, Heffingskortingen.som,
    Heffingskortingen.kortingen, Inkomstenbelasting.persoon, hv]
  simp [Box3.belastingBox3, Heffingskortingen.inkomensafhankelijkeCombinatiekorting,
    Heffingskortingen.jonggehandicaptenkorting, Heffingskortingen.jonggehandicaptenkortingGeldt,
    Heffingskortingen.ouderenkortingGeldt, Heffingskortingen.alleenstaandeOuderenkorting,
    Heffingskortingen.kortingGroeneBeleggingen, Inkomstenbelasting.aowPositie]

/-- The arbeidskorting is never more than its maximum (art. 8.11 lid 2 c). -/
lemma arbeidskorting_le_maximum (p : Heffingskortingen.Parameters) (hM : 0 ≤ p.akMaximumC)
    (hp : 0 ≤ p.akAfbouwpercentage) (x : Euro) :
    Heffingskortingen.arbeidskorting p x ≤ p.akMaximumC :=
  max_le hM ((sub_le_self _ (mul_nonneg hp (le_max_left _ _))).trans (min_le_right _ _))

/-- `belastbaar_werknemer` for 2026. -/
lemma belastbaar_werknemer_2026 (x woz k : Euro) :
    belastbaarInkomenWerkEnWoning jaar2026 (huiseigenaar x woz k) =
      x + saldoEigenWoning p2026 woz k :=
  belastbaar_werknemer jaar2026 x woz k

/-- What the employee owes in 2026, given what the home adds (`s`), the box 1 levy (`H`) and the
algemene heffingskorting (`A`), when the levy is at least the largest possible credits. -/
lemma verschuldigd_werknemer_2026 (x woz : Euro) {k s H A : Euro} (hk : 0 ≤ k)
    (hs : saldoEigenWoning p2026 woz k = s)
    (hH : Box1.gecombineerdeHeffingBox1 Box1.jaar2026 .onder false (x + s) k = H)
    (hA : Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026 (x + s) = A)
    (h : A + 5685 ≤ H) :
    verschuldigd jaar2026 (huiseigenaar x woz k) =
      H - (A + Heffingskortingen.arbeidskorting Heffingskortingen.p2026 x) := by
  have hak : Heffingskortingen.arbeidskorting Heffingskortingen.p2026 x ≤ 5685 :=
    arbeidskorting_le_maximum _ (by decide +kernel) (by decide +kernel) x
  subst hs hH hA
  exact (verschuldigd_werknemer jaar2026 x woz k hk (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).trans
      (max_eq_right (sub_nonneg.mpr ((add_le_add le_rfl hak).trans h)))

/-- The same for 2025. -/
lemma verschuldigd_werknemer_2025 (x woz : Euro) {k s H A : Euro} (hk : 0 ≤ k)
    (hs : saldoEigenWoning p2025 woz k = s)
    (hH : Box1.gecombineerdeHeffingBox1 Box1.jaar2025 .onder false (x + s) k = H)
    (hA : Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2025 (x + s) = A)
    (h : A + 5599 ≤ H) :
    verschuldigd jaar2025 (huiseigenaar x woz k) =
      H - (A + Heffingskortingen.arbeidskorting Heffingskortingen.p2025 x) := by
  have hak : Heffingskortingen.arbeidskorting Heffingskortingen.p2025 x ≤ 5599 :=
    arbeidskorting_le_maximum _ (by decide +kernel) (by decide +kernel) x
  subst hs hH hA
  exact (verschuldigd_werknemer jaar2025 x woz k hk (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).trans
      (max_eq_right (sub_nonneg.mpr ((add_le_add le_rfl hak).trans h)))

/-! ### The box 1 levy under the AOW age, by income range

`y` is the belastbaar inkomen and `g` the home costs that art. 2.10 lid 2 corrects. Each lemma gives
the tax of art. 2.10 lid 1, the correction of lid 2 and the premium, at most 27,65% of € 38.883. -/

/-- Writes out the levy and compares it with the claim in every row of the table. -/
local macro "levy_by_row" : tactic => `(tactic| (
  simp only [Box1.gecombineerdeHeffingBox1, Box1.belastingBox1, Box1.belastingWerkEnWoning,
    Box1.tariefsaanpassing, Box1.premieVolksverzekeringen, Box1.premieInkomen,
    Box1.maximumPremieInkomen, Box1.premiepercentage, Box1.tabel, voorZoverMeerDan, max_def,
    min_def]
  norm_num [Box1.jaar2026, Box1.tarief2026, Box1.premies2026, Box1.jaar2025, Box1.tarief2025,
    Box1.premies2025, pct]
  split_ifs <;> linarith))

/-- 2026, income above 78.426: all costs are corrected by 11,94%. -/
lemma heffing2026_top (y g : Euro) (hy : 78426 < y) (hg : 0 ≤ g) :
    Box1.gecombineerdeHeffingBox1 Box1.jaar2026 .onder false y g =
      18001 + pct 49.50 * (y - 78426) + pct 11.94 * g + pct 27.65 * 38883 := by
  levy_by_row

/-- 2026, income above 38.883, and income plus costs at most 78.426: no correction. -/
lemma heffing2026_middle (y g : Euro) (hy : 38883 < y) (hyg : y + g ≤ 78426) (hg : 0 ≤ g) :
    Box1.gecombineerdeHeffingBox1 Box1.jaar2026 .onder false y g =
      3149 + pct 37.56 * (y - 38883) + pct 27.65 * 38883 := by
  levy_by_row

/-- 2026, income from 38.883 to 78.426, and income plus costs above 78.426: the part above it is
corrected by 11,94%. -/
lemma heffing2026_middle_capped (y g : Euro) (hy : 38883 < y) (hy2 : y ≤ 78426)
    (hyg : 78426 ≤ y + g) :
    Box1.gecombineerdeHeffingBox1 Box1.jaar2026 .onder false y g =
      3149 + pct 37.56 * (y - 38883) + pct 11.94 * (y + g - 78426) + pct 27.65 * 38883 := by
  levy_by_row

/-- 2026, income up to 38.883, and income plus costs at most 78.426. -/
lemma heffing2026_first (y g : Euro) (hy : 0 < y) (hy2 : y ≤ 38883) (hyg : y + g ≤ 78426)
    (hg : 0 ≤ g) :
    Box1.gecombineerdeHeffingBox1 Box1.jaar2026 .onder false y g =
      pct 8.10 * y + pct 27.65 * y := by
  levy_by_row

/-- 2025, income above 76.817: the correction is 12,02% and the premium is capped at 38.441. -/
lemma heffing2025_top (y g : Euro) (hy : 76817 < y) (hg : 0 ≤ g) :
    Box1.gecombineerdeHeffingBox1 Box1.jaar2025 .onder false y g =
      17523 + pct 49.50 * (y - 76817) + pct 12.02 * g + pct 27.65 * 38441 := by
  levy_by_row

/-! ### The algemene heffingskorting by income range (art. 8.10) -/

private lemma ahk2026_eq (v : Euro) :
    Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026 v =
      max 0 (3115 - pct 6.398 * max 0 (v - 29736)) := rfl

/-- 2026, up to 29.736: the full € 3.115. -/
lemma ahk2026_full (v : Euro) (h : v ≤ 29736) :
    Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026 v = 3115 := by
  rw [ahk2026_eq, max_eq_left (by linarith : v - 29736 ≤ (0 : ℚ))]
  norm_num

/-- 2026, from 29.736 to 78.423: 6,398% less of every euro above 29.736. -/
lemma ahk2026_phaseout (v : Euro) (h1 : 29736 ≤ v) (h2 : v ≤ 78423) :
    Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026 v =
      3115 - pct 6.398 * (v - 29736) := by
  rw [ahk2026_eq, max_eq_right (by linarith : (0 : ℚ) ≤ v - 29736)]
  exact max_eq_right (by norm_num [pct]; linarith)

/-- 2026, from 78.424: nil. -/
lemma ahk2026_zero (v : Euro) (h : 78424 ≤ v) :
    Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026 v = 0 := by
  rw [ahk2026_eq, max_eq_right (by linarith : (0 : ℚ) ≤ v - 29736)]
  exact max_eq_left (by norm_num [pct]; linarith)

/-- 2025, from 76.821: nil. -/
lemma ahk2025_zero (v : Euro) (h : 76821 ≤ v) :
    Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2025 v = 0 := by
  have e : Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2025 v =
      max 0 (3068 - pct 6.337 * max 0 (v - 28406)) := rfl
  rw [e, max_eq_right (by linarith : (0 : ℚ) ≤ v - 28406)]
  exact max_eq_left (by norm_num [pct]; linarith)

/-- Compares amounts: writes percentages as fractions, then does linear arithmetic. -/
local macro "amounts" : tactic => `(tactic| (simp only [pct] at *; linarith))

/-! ### The repayment curve -/

/-- The repayment curve depends continuously on the monthly rate above −100%, also at zero. -/
lemma maximaleEigenwoningschuld_continuousAt_rate (b0 : ℚ) (n x : ℕ) (hn : n ≠ 0) (i : ℚ)
    (hi : -1 < i) : ContinuousAt (fun r => maximaleEigenwoningschuld b0 r n x) i := by
  simp only [maximaleEigenwoningschuld_meetkundig]
  exact continuousAt_const.mul (continuousAt_const.sub
    (ContinuousAt.div₀ (by fun_prop) (by fun_prop) (geom_sum_rate_pos i hi n hn).ne'))

/-! ## 1. Eigenwoningforfait (art. 3.112 lid 1) -/

/-- A home with a higher WOZ value never has a lower eigenwoningforfait in 2026 (art. 3.112 lid 1).

`Monotone (eigenwoningforfait p2026)`: the percentages rise from row to row, so every jump goes up.
-/
theorem eigenwoningforfait_monotone : Monotone (eigenwoningforfait p2026) := by
  intro a b hab
  simp only [eigenwoningforfait, voorZoverMeerDan, max_def]
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- One euro of WOZ value past € 12.500, € 25.000, € 50.000 or € 75.000 adds about € 12,50, € 25,
€ 25 or € 75 to the eigenwoningforfait of 2026, because the higher percentage then applies to the
whole value.

For every increase `ε` that stays inside the next row of art. 3.112 lid 1, with `F` the forfait:
* `F(12.500 + ε) − F(12.500) = 12,50 + 0,10% × ε`, for `0 < ε ≤ 12.500`;
* `F(25.000 + ε) − F(25.000) = 25 + 0,20% × ε`, for `0 < ε ≤ 25.000`;
* `F(50.000 + ε) − F(50.000) = 25 + 0,25% × ε`, for `0 < ε ≤ 25.000`;
* `F(75.000 + ε) − F(75.000) = 75 + 0,35% × ε`, for `0 < ε ≤ 1.275.000`.

For an owner without home costs only 28,133% of a jump is taxed (`saldo_without_debt`). -/
theorem eigenwoningforfait_jumps :
    (∀ ε : Euro, 0 < ε → ε ≤ 12500 →
      eigenwoningforfait p2026 (12500 + ε) - eigenwoningforfait p2026 12500 = 12.5 + pct 0.10 * ε) ∧
    (∀ ε : Euro, 0 < ε → ε ≤ 25000 →
      eigenwoningforfait p2026 (25000 + ε) - eigenwoningforfait p2026 25000 = 25 + pct 0.20 * ε) ∧
    (∀ ε : Euro, 0 < ε → ε ≤ 25000 →
      eigenwoningforfait p2026 (50000 + ε) - eigenwoningforfait p2026 50000 = 25 + pct 0.25 * ε) ∧
    (∀ ε : Euro, 0 < ε → ε ≤ 1275000 →
      eigenwoningforfait p2026 (75000 + ε) - eigenwoningforfait p2026 75000 =
        75 + pct 0.35 * ε) := by
  refine ⟨fun ε h1 h2 => ?_, fun ε h1 h2 => ?_, fun ε h1 h2 => ?_, fun ε h1 h2 => ?_⟩
  · rw [forfait_row1 _ (by linarith) (by linarith), forfait_row0 _ le_rfl]; norm_num [pct]; ring
  · rw [forfait_row2 _ (by linarith) (by linarith), forfait_row1 _ (by norm_num) le_rfl]
    norm_num [pct]; ring
  · rw [forfait_row3 _ (by linarith) (by linarith), forfait_row2 _ (by norm_num) le_rfl]
    norm_num [pct]; ring
  · rw [forfait_row4 _ (by linarith) (by linarith), forfait_row3 _ (by norm_num) le_rfl]
    norm_num [pct]; ring

/-- The steps for exactly one euro in 2026: € 12.501 instead of € 12.500 adds € 12,501 of forfait,
€ 25.001 adds € 25,002, € 50.001 adds € 25,0025 and € 75.001 adds € 75,0035. From € 1.350.000 to
€ 1.350.001 it is only € 0,0235 (art. 3.112 lid 1). -/
theorem eigenwoningforfait_one_euro_steps :
    eigenwoningforfait p2026 12501 - eigenwoningforfait p2026 12500 = 12.501 ∧
    eigenwoningforfait p2026 25001 - eigenwoningforfait p2026 25000 = 25.002 ∧
    eigenwoningforfait p2026 50001 - eigenwoningforfait p2026 50000 = 25.0025 ∧
    eigenwoningforfait p2026 75001 - eigenwoningforfait p2026 75000 = 75.0035 ∧
    eigenwoningforfait p2026 1350001 - eigenwoningforfait p2026 1350000 = 0.0235 := by
  decide +kernel

/-- € 12.500, € 25.000, € 50.000 and € 75.000 are the only WOZ values where the eigenwoningforfait
of 2026 jumps. At € 1.350.000, where the 2,35% row starts, only the slope changes.

`eigenwoningforfait p2026` is continuous at `w` (over the rational numbers) exactly when `w` is not
one of those four values (art. 3.112 lid 1). -/
theorem eigenwoningforfait_continuousAt_iff (w : Euro) :
    ContinuousAt (eigenwoningforfait p2026) w ↔
      w ≠ 12500 ∧ w ≠ 25000 ∧ w ≠ 50000 ∧ w ≠ 75000 := by
  obtain ⟨j1, j2, j3, j4⟩ := eigenwoningforfait_jumps
  constructor
  · intro hc
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;>
      refine not_continuousAt_of_jump _ _ 12.5 12500 (by norm_num) (by norm_num)
        (fun ε h1 h2 => ?_) hc
    · rw [j1 ε h1 h2]; amounts
    · rw [j2 ε h1 (by linarith)]; amounts
    · rw [j3 ε h1 (by linarith)]; amounts
    · rw [j4 ε h1 (by linarith)]; amounts
  · rintro ⟨n1, n2, n3, n4⟩
    rcases lt_or_gt_of_ne n1 with h1 | h1
    · exact continuousAt_of_eqOn_Ioo _ (fun _ => 0) (w - 1) 12500 w (by linarith) h1
        continuousAt_const (fun y _ hy => forfait_row0 y hy.le)
    rcases lt_or_gt_of_ne n2 with h2 | h2
    · exact continuousAt_of_eqOn_Ioo _ (fun y => pct 0.10 * y) 12500 25000 w h1 h2
        (by fun_prop) (fun y hy1 hy2 => forfait_row1 y hy1 hy2.le)
    rcases lt_or_gt_of_ne n3 with h3 | h3
    · exact continuousAt_of_eqOn_Ioo _ (fun y => pct 0.20 * y) 25000 50000 w h2 h3
        (by fun_prop) (fun y hy1 hy2 => forfait_row2 y hy1 hy2.le)
    rcases lt_or_gt_of_ne n4 with h4 | h4
    · exact continuousAt_of_eqOn_Ioo _ (fun y => pct 0.25 * y) 50000 75000 w h3 h4
        (by fun_prop) (fun y hy1 hy2 => forfait_row3 y hy1 hy2.le)
    · refine continuousAt_of_eqOn_Ioo _ (fun y => pct 0.35 * y + pct 2 * max 0 (y - 1350000))
        75000 (w + 1) w h4 (by linarith) (by fun_prop) (fun y hy1 _ => ?_)
      rcases le_or_gt y 1350000 with hy | hy
      · rw [forfait_row4 y hy1 hy, max_eq_left (by linarith)]; ring
      · rw [forfait_row5 y hy, max_eq_right (by linarith)]; norm_num [pct]; ring

/-- A home worth just over € 1.350.000 does not cost noticeably more than one worth € 1.350.000: the
forfait is continuous there, because the € 4.725 of the top row is exactly 0,35% of € 1.350.000
(art. 3.112 lid 1). -/
theorem eigenwoningforfait_continuousAt_1350000 :
    ContinuousAt (eigenwoningforfait p2026) 1350000 :=
  (eigenwoningforfait_continuousAt_iff 1350000).mpr (by norm_num)

/-! ## 2. What an extra euro of mortgage interest saves (art. 3.123a and 2.10)

For the employee `huiseigenaar x woz k` in 2026. `verschuldigd(k)` in the texts below is the tax and
premium this employee owes after the credits, with home costs `k`. "Below the forfait" means that
the home costs stay at or below the eigenwoningforfait, so that the Hillen deduction applies.

| belastbaar inkomen | home costs | one extra euro of interest saves |
|---|---|---|
| 24.700 to 29.736 | below the forfait | 10,1 cents |
| 29.736 to 38.883 | below the forfait | 11,9 cents |
| above 38.883, with the costs added at most 78.423 | below the forfait | 12,4 cents |
| up to 78.423, with the costs added at least 78.426 | below the forfait | 3,8 cents |
| above 78.426 | below the forfait | 2,0 cents |
| above 78.426 | above the forfait | 37,6 cents |

When the extra interest takes the income back over 38.883 or 78.426, it can raise the tax. The exact
conditions are in the theorems. -/

/-- When the home costs are at most the eigenwoningforfait, only 28,133% of the difference between
the two is taxed in 2026.

For every WOZ value and costs `k ≤ eigenwoningforfait p2026 woz`:
`saldoEigenWoning p2026 woz k = 28,133% × (forfait − k)`. The Hillen deduction of art. 3.123a lid 2
takes away the other 71,867%. -/
theorem saldo_hillen_zone (woz k : Euro) (hk : k ≤ eigenwoningforfait p2026 woz) :
    saldoEigenWoning p2026 woz k = pct 28.133 * (eigenwoningforfait p2026 woz - k) := by
  rw [saldo_hillen_zone_param p2026 woz k hk]
  norm_num [p2026, pct]

/-- A home without a mortgage or other home costs adds 28,133% of its eigenwoningforfait to box 1
income in 2026.

`saldoEigenWoning p2026 woz 0 = 28,133% × eigenwoningforfait p2026 woz` for every WOZ value
(art. 3.112 lid 1, 3.110, 3.123a lid 2). -/
theorem saldo_without_debt (woz : Euro) :
    saldoEigenWoning p2026 woz 0 = pct 28.133 * eigenwoningforfait p2026 woz := by
  rw [saldo_hillen_zone woz 0 (forfait_nonneg woz), sub_zero]

/-- When the home costs are at least the eigenwoningforfait, the home adds forfait minus costs to
box 1 income: zero or a deduction.

`saldoEigenWoning p2026 woz k = forfait − k` for every `k ≥ eigenwoningforfait p2026 woz`. There is
no Hillen deduction then (art. 3.110, art. 3.123a lid 1). -/
theorem saldo_above_forfait (woz k : Euro) (hk : eigenwoningforfait p2026 woz ≤ k) :
    saldoEigenWoning p2026 woz k = eigenwoningforfait p2026 woz - k :=
  saldo_above_forfait_param p2026 woz k hk

/-- As long as the home costs stay at or below the eigenwoningforfait, an extra euro of mortgage
interest lowers box 1 income in 2026 by about 28 cents (€ 0,28133), not by a euro.

For `δ ≥ 0` with `k + δ ≤ eigenwoningforfait p2026 woz`: `saldoEigenWoning p2026 woz k −
saldoEigenWoning p2026 woz (k + δ) = 28,133% × δ` (art. 3.110, art. 3.123a lid 2). Above the forfait
a euro of interest lowers income by a full euro (`saldo_above_forfait`). -/
theorem extra_interest_in_hillen_zone (woz k δ : Euro)
    (h : k + δ ≤ eigenwoningforfait p2026 woz) (hδ : 0 ≤ δ) :
    saldoEigenWoning p2026 woz k - saldoEigenWoning p2026 woz (k + δ) = pct 28.133 * δ ∧
    (δ = 1 → saldoEigenWoning p2026 woz k - saldoEigenWoning p2026 woz (k + δ) = 0.28133) := by
  have h1 : saldoEigenWoning p2026 woz k - saldoEigenWoning p2026 woz (k + δ) = pct 28.133 * δ := by
    rw [saldo_hillen_zone woz k (by linarith), saldo_hillen_zone woz (k + δ) h]; ring
  refine ⟨h1, fun h2 => ?_⟩
  rw [h1, h2]; norm_num [pct]

/-- An extra euro of mortgage interest saves an employee with an income above € 78.426 only about
2 cents of tax in 2026, if the home costs stay at or below the eigenwoningforfait.

For the employee `huiseigenaar x woz k` with costs `k ≥ 0`, `δ ≥ 0`, `k + δ ≤ forfait`, and a
belastbaar inkomen above 78.426 after the extra costs: `verschuldigd(k) − verschuldigd(k + δ) =
0,01985835 × δ`. The euro lowers income by 0,28133 (art. 3.123a lid 2), which is worth 49,50% of
that, but art. 2.10 lid 2 takes back 11,94% of the whole euro. -/
theorem extra_interest_saving_hillen_top_bracket (x woz k δ : Euro) (hk : 0 ≤ k) (hδ : 0 ≤ δ)
    (hF : k + δ ≤ eigenwoningforfait p2026 woz)
    (hy : 78426 < belastbaarInkomenWerkEnWoning jaar2026 (huiseigenaar x woz (k + δ))) :
    verschuldigd jaar2026 (huiseigenaar x woz k) -
      verschuldigd jaar2026 (huiseigenaar x woz (k + δ)) = 0.01985835 * δ := by
  have s0 := saldo_hillen_zone woz k (by linarith)
  have s1 := saldo_hillen_zone woz (k + δ) hF
  rw [belastbaar_werknemer_2026, s1] at hy
  rw [verschuldigd_werknemer_2026 x woz hk s0 (heffing2026_top _ _ (by amounts) hk)
      (ahk2026_zero _ (by amounts)) (by amounts),
    verschuldigd_werknemer_2026 x woz (by linarith) s1 (heffing2026_top _ _ hy (by linarith))
      (ahk2026_zero _ (by linarith)) (by amounts)]
  norm_num [pct]; ring

/-- An extra euro of mortgage interest saves an employee with an income above € 38.883 about 12,4
cents of tax in 2026, if the home costs stay at or below the eigenwoningforfait, and income and home
costs together at or below € 78.423.

For the employee `huiseigenaar x woz k` with costs `k ≥ 0`, `δ ≥ 0`, `k + δ ≤ forfait`, and a
belastbaar inkomen after the extra costs that is above 38.883 and, with the costs `k + δ` added, at
most 78.423: `verschuldigd(k) − verschuldigd(k + δ) = 0,1236670414 × δ`. That is 0,28133 × (37,56% +
6,398%): the rate of art. 2.10 lid 1 plus the algemene heffingskorting that comes back
(art. 8.10). -/
theorem extra_interest_saving_hillen_second_bracket (x woz k δ : Euro) (hk : 0 ≤ k) (hδ : 0 ≤ δ)
    (hF : k + δ ≤ eigenwoningforfait p2026 woz)
    (hy : 38883 < belastbaarInkomenWerkEnWoning jaar2026 (huiseigenaar x woz (k + δ)))
    (hcap : belastbaarInkomenWerkEnWoning jaar2026 (huiseigenaar x woz (k + δ)) + (k + δ) ≤
      78423) :
    verschuldigd jaar2026 (huiseigenaar x woz k) -
      verschuldigd jaar2026 (huiseigenaar x woz (k + δ)) = 0.1236670414 * δ := by
  have s0 := saldo_hillen_zone woz k (by linarith)
  have s1 := saldo_hillen_zone woz (k + δ) hF
  rw [belastbaar_werknemer_2026, s1] at hy hcap
  rw [verschuldigd_werknemer_2026 x woz hk s0
      (heffing2026_middle _ _ (by amounts) (by amounts) hk)
      (ahk2026_phaseout _ (by amounts) (by amounts)) (by amounts),
    verschuldigd_werknemer_2026 x woz (by linarith) s1
      (heffing2026_middle _ _ hy (by linarith) (by linarith))
      (ahk2026_phaseout _ (by linarith) (by linarith)) (by amounts)]
  norm_num [pct]; ring

/-- An extra euro of mortgage interest saves an employee only about 3,8 cents of tax in 2026 when
the home costs stay at or below the eigenwoningforfait, income is at most € 78.423, and income and
home costs together are at least € 78.426.

For the employee `huiseigenaar x woz k` with costs `k ≥ 0`, `δ ≥ 0`, `k + δ ≤ forfait`, a belastbaar
inkomen above 38.883 after the extra costs and at most 78.423 before them, and income plus costs of
at least 78.426 before them: `verschuldigd(k) − verschuldigd(k + δ) = 0,0378578434 × δ`. Income
falls by 0,28133 per euro, but income plus costs rise by 0,71867, and art. 2.10 lid 2 takes 11,94%
of that. -/
theorem extra_interest_saving_hillen_second_bracket_capped (x woz k δ : Euro) (hk : 0 ≤ k)
    (hδ : 0 ≤ δ) (hF : k + δ ≤ eigenwoningforfait p2026 woz)
    (hy : 38883 < belastbaarInkomenWerkEnWoning jaar2026 (huiseigenaar x woz (k + δ)))
    (hy0 : belastbaarInkomenWerkEnWoning jaar2026 (huiseigenaar x woz k) ≤ 78423)
    (hcap : 78426 ≤ belastbaarInkomenWerkEnWoning jaar2026 (huiseigenaar x woz k) + k) :
    verschuldigd jaar2026 (huiseigenaar x woz k) -
      verschuldigd jaar2026 (huiseigenaar x woz (k + δ)) = 0.0378578434 * δ := by
  have s0 := saldo_hillen_zone woz k (by linarith)
  have s1 := saldo_hillen_zone woz (k + δ) hF
  rw [belastbaar_werknemer_2026, s1] at hy
  rw [belastbaar_werknemer_2026, s0] at hy0 hcap
  rw [verschuldigd_werknemer_2026 x woz hk s0
      (heffing2026_middle_capped _ _ (by amounts) (by linarith) hcap)
      (ahk2026_phaseout _ (by amounts) hy0) (by amounts),
    verschuldigd_werknemer_2026 x woz (by linarith) s1
      (heffing2026_middle_capped _ _ hy (by amounts) (by amounts))
      (ahk2026_phaseout _ (by linarith) (by amounts)) (by amounts)]
  norm_num [pct]; ring

/-- An extra euro of mortgage interest saves an employee with an income between € 29.736 and
€ 38.883 about 11,9 cents of tax and premium in 2026, if the home costs stay at or below the
eigenwoningforfait.

For the employee `huiseigenaar x woz k` with costs `k ≥ 0`, `δ ≥ 0`, `k + δ ≤ forfait`, a belastbaar
inkomen of at least 29.736 after the extra costs and at most 38.883 before them, and income plus
costs of at most 78.426 after them: `verschuldigd(k) − verschuldigd(k + δ) = 0,1185749684 × δ`. That
is 0,28133 × (8,10% + 27,65% + 6,398%): tax (art. 2.10 lid 1), premium (Wfsv art. 10) and the
algemene heffingskorting that comes back (art. 8.10). -/
theorem extra_interest_saving_hillen_first_bracket (x woz k δ : Euro) (hk : 0 ≤ k) (hδ : 0 ≤ δ)
    (hF : k + δ ≤ eigenwoningforfait p2026 woz)
    (hy : 29736 ≤ belastbaarInkomenWerkEnWoning jaar2026 (huiseigenaar x woz (k + δ)))
    (hy0 : belastbaarInkomenWerkEnWoning jaar2026 (huiseigenaar x woz k) ≤ 38883)
    (hcap : belastbaarInkomenWerkEnWoning jaar2026 (huiseigenaar x woz (k + δ)) + (k + δ) ≤
      78426) :
    verschuldigd jaar2026 (huiseigenaar x woz k) -
      verschuldigd jaar2026 (huiseigenaar x woz (k + δ)) = 0.1185749684 * δ := by
  have s0 := saldo_hillen_zone woz k (by linarith)
  have s1 := saldo_hillen_zone woz (k + δ) hF
  rw [belastbaar_werknemer_2026, s1] at hy hcap
  rw [belastbaar_werknemer_2026, s0] at hy0
  rw [verschuldigd_werknemer_2026 x woz hk s0
      (heffing2026_first _ _ (by amounts) hy0 (by amounts) hk)
      (ahk2026_phaseout _ (by amounts) (by linarith)) (by amounts),
    verschuldigd_werknemer_2026 x woz (by linarith) s1
      (heffing2026_first _ _ (by linarith) (by amounts) hcap (by linarith))
      (ahk2026_phaseout _ hy (by amounts)) (by amounts)]
  norm_num [pct]; ring

/-- An extra euro of mortgage interest saves an employee with an income between € 24.700 and
€ 29.736 about 10,1 cents of tax and premium in 2026, if the home costs stay at or below the
eigenwoningforfait.

For the employee `huiseigenaar x woz k` with costs `k ≥ 0`, `δ ≥ 0`, `k + δ ≤ forfait`, a belastbaar
inkomen of at least 24.700 after the extra costs and at most 29.736 before them, and income plus
costs of at most 78.426 after them: `verschuldigd(k) − verschuldigd(k + δ) = 0,100575475 × δ`, which
is 0,28133 × (8,10% + 27,65%). From 24.700 the levy is always more than the largest credits. At low
enough incomes there is nothing left to pay, and extra interest saves nothing (art. 8.8). -/
theorem extra_interest_saving_hillen_first_bracket_low (x woz k δ : Euro) (hk : 0 ≤ k)
    (hδ : 0 ≤ δ) (hF : k + δ ≤ eigenwoningforfait p2026 woz)
    (hy : 24700 ≤ belastbaarInkomenWerkEnWoning jaar2026 (huiseigenaar x woz (k + δ)))
    (hy0 : belastbaarInkomenWerkEnWoning jaar2026 (huiseigenaar x woz k) ≤ 29736)
    (hcap : belastbaarInkomenWerkEnWoning jaar2026 (huiseigenaar x woz (k + δ)) + (k + δ) ≤
      78426) :
    verschuldigd jaar2026 (huiseigenaar x woz k) -
      verschuldigd jaar2026 (huiseigenaar x woz (k + δ)) = 0.100575475 * δ := by
  have s0 := saldo_hillen_zone woz k (by linarith)
  have s1 := saldo_hillen_zone woz (k + δ) hF
  rw [belastbaar_werknemer_2026, s1] at hy hcap
  rw [belastbaar_werknemer_2026, s0] at hy0
  rw [verschuldigd_werknemer_2026 x woz hk s0
      (heffing2026_first _ _ (by amounts) (by linarith) (by amounts) hk)
      (ahk2026_full _ hy0) (by amounts),
    verschuldigd_werknemer_2026 x woz (by linarith) s1
      (heffing2026_first _ _ (by linarith) (by amounts) hcap (by linarith))
      (ahk2026_full _ (by amounts)) (by amounts)]
  norm_num [pct]; ring

/-- Extra mortgage interest that takes an employee's income from above € 78.426 to just below it
raises the tax of 2026, if it is less than about € 17,66 and the home costs stay at or below the
eigenwoningforfait.

For the employee `huiseigenaar x woz k` with costs `k ≥ 0`, `δ ≥ 0`, `k + δ ≤ forfait`, a belastbaar
inkomen above 78.426 before the extra costs and from 78.424 to 78.426 after them:
`verschuldigd(k + δ) − verschuldigd(k) = 0,3508 − 0,01985835 × δ`. The cause is a rounded amount in
the table of art. 2.10 lid 1: at 78.426 the second row reaches € 18.001,3508, but the third row
starts at € 18.001, so the tax drops by € 0,3508 there. -/
theorem extra_interest_crossing_78426_in_hillen_zone (x woz k δ : Euro) (hk : 0 ≤ k) (hδ : 0 ≤ δ)
    (hF : k + δ ≤ eigenwoningforfait p2026 woz)
    (hy0 : 78426 < belastbaarInkomenWerkEnWoning jaar2026 (huiseigenaar x woz k))
    (hy1 : 78424 ≤ belastbaarInkomenWerkEnWoning jaar2026 (huiseigenaar x woz (k + δ)))
    (hy2 : belastbaarInkomenWerkEnWoning jaar2026 (huiseigenaar x woz (k + δ)) ≤ 78426) :
    verschuldigd jaar2026 (huiseigenaar x woz (k + δ)) -
      verschuldigd jaar2026 (huiseigenaar x woz k) = 0.3508 - 0.01985835 * δ := by
  have s0 := saldo_hillen_zone woz k (by linarith)
  have s1 := saldo_hillen_zone woz (k + δ) hF
  rw [belastbaar_werknemer_2026, s1] at hy1 hy2
  rw [belastbaar_werknemer_2026, s0] at hy0
  rw [verschuldigd_werknemer_2026 x woz hk s0 (heffing2026_top _ _ hy0 hk)
      (ahk2026_zero _ (by linarith)) (by amounts),
    verschuldigd_werknemer_2026 x woz (by linarith) s1
      (heffing2026_middle_capped _ _ (by linarith) hy2 (by amounts)) (ahk2026_zero _ hy1)
      (by amounts)]
  norm_num [pct]; ring

/-- Paying one euro more mortgage interest can raise your tax: with a wage of € 77.722,90 and a home
with a WOZ value of € 1.000.000, € 1.001 of interest instead of € 1.000 costs about 33 cents more
tax in 2026 (€ 0,33094165).

So it is not true that extra interest never raises what is due, the second part of the statement.
The belastbaar inkomen goes from 78.426,225 to 78.425,94367, across the drop in the table of
art. 2.10 lid 1 that `extra_interest_crossing_78426_in_hillen_zone` describes. At 38.883 the rise is
larger (`extra_interest_can_raise_tax_2026_near_38883`). -/
theorem extra_interest_can_raise_tax_2026 :
    verschuldigd jaar2026 (huiseigenaar 77722.9 1000000 1001) -
      verschuldigd jaar2026 (huiseigenaar 77722.9 1000000 1000) = 0.33094165 ∧
    ¬ (∀ x woz k : Euro, 0 ≤ k →
      verschuldigd jaar2026 (huiseigenaar x woz (k + 1)) ≤
        verschuldigd jaar2026 (huiseigenaar x woz k)) := by
  refine ⟨by decide +kernel, fun hall => absurd (hall 77722.9 1000000 1000 (by norm_num)) ?_⟩
  decide +kernel

/-- Extra mortgage interest that takes an employee's income from above € 38.883 to € 38.883 or less
can raise the tax and premium of 2026, by at most about 52 cents, when the home costs stay at or
below the eigenwoningforfait. If the extra interest is less than about € 4,22 it always does.

For the employee `huiseigenaar x woz k` with costs `k ≥ 0`, `δ ≥ 0`, `k + δ ≤ forfait`, a belastbaar
inkomen `y₀` above 38.883 before the extra costs and `y₁` from 29.736 to 38.883 after them, and
`y₁ + k + δ ≤ 78.426`: `verschuldigd(k + δ) − verschuldigd(k) = 0,523 − 37,56% × (y₀ − 38.883) −
35,75% × (38.883 − y₁) − 0,0179994934 × δ`, which is at least `0,523 − 0,1236670414 × δ`. The cause
is a rounded amount in the table of art. 2.10 lid 1: at 38.883 the first row reaches € 3.149,523,
but the second row starts at € 3.149. -/
theorem extra_interest_crossing_38883_in_hillen_zone (x woz k δ : Euro) (hk : 0 ≤ k) (hδ : 0 ≤ δ)
    (hF : k + δ ≤ eigenwoningforfait p2026 woz)
    (hy0 : 38883 < belastbaarInkomenWerkEnWoning jaar2026 (huiseigenaar x woz k))
    (hy1 : 29736 ≤ belastbaarInkomenWerkEnWoning jaar2026 (huiseigenaar x woz (k + δ)))
    (hy2 : belastbaarInkomenWerkEnWoning jaar2026 (huiseigenaar x woz (k + δ)) ≤ 38883)
    (hcap : belastbaarInkomenWerkEnWoning jaar2026 (huiseigenaar x woz (k + δ)) + (k + δ) ≤
      78426) :
    verschuldigd jaar2026 (huiseigenaar x woz (k + δ)) -
      verschuldigd jaar2026 (huiseigenaar x woz k) =
      0.523 -
        0.3756 * (belastbaarInkomenWerkEnWoning jaar2026 (huiseigenaar x woz k) - 38883) -
        0.3575 * (38883 - belastbaarInkomenWerkEnWoning jaar2026 (huiseigenaar x woz (k + δ))) -
        0.0179994934 * δ ∧
    0.523 - 0.1236670414 * δ ≤
      verschuldigd jaar2026 (huiseigenaar x woz (k + δ)) -
        verschuldigd jaar2026 (huiseigenaar x woz k) := by
  have s0 := saldo_hillen_zone woz k (by linarith)
  have s1 := saldo_hillen_zone woz (k + δ) hF
  simp only [belastbaar_werknemer_2026, s0, s1] at hy0 hy1 hy2 hcap ⊢
  rw [verschuldigd_werknemer_2026 x woz hk s0
      (heffing2026_middle _ _ hy0 (by amounts) hk)
      (ahk2026_phaseout _ (by linarith) (by amounts)) (by amounts),
    verschuldigd_werknemer_2026 x woz (by linarith) s1
      (heffing2026_first _ _ (by linarith) hy2 hcap (by linarith))
      (ahk2026_phaseout _ hy1 (by linarith)) (by amounts)]
  constructor
  · norm_num [pct]; ring
  · amounts

/-- One euro more mortgage interest can also raise your tax near an income of € 38.883: with a wage
of € 38.179,90 and a home with a WOZ value of € 1.000.000, € 1.001 of interest instead of € 1.000
costs about 40 cents more in 2026 (€ 0,4003525316).

The belastbaar inkomen goes from 38.883,225 to 38.882,94367, across the drop that
`extra_interest_crossing_38883_in_hillen_zone` describes. -/
theorem extra_interest_can_raise_tax_2026_near_38883 :
    verschuldigd jaar2026 (huiseigenaar 38179.9 1000000 1001) -
      verschuldigd jaar2026 (huiseigenaar 38179.9 1000000 1000) = 0.4003525316 := by
  decide +kernel

/-- When the home costs are above the eigenwoningforfait, the normal case with a mortgage, an extra
euro of mortgage interest saves an employee with an income above € 78.426 37,56 cents of tax in
2026, not 49,50.

For the employee `huiseigenaar x woz k` with costs `k ≥ forfait`, `δ ≥ 0` and a belastbaar inkomen
above 78.426 after the extra costs: `verschuldigd(k) − verschuldigd(k + δ) = 0,3756 × δ`. That is
49,50% of the euro minus the 11,94% of art. 2.10 lid 2. Below the forfait it is about 2 cents
(`extra_interest_saving_hillen_top_bracket`). -/
theorem extra_interest_saving_above_forfait_top_bracket (x woz k δ : Euro) (hk0 : 0 ≤ k)
    (hk : eigenwoningforfait p2026 woz ≤ k) (hδ : 0 ≤ δ)
    (hy : 78426 < belastbaarInkomenWerkEnWoning jaar2026 (huiseigenaar x woz (k + δ))) :
    verschuldigd jaar2026 (huiseigenaar x woz k) -
      verschuldigd jaar2026 (huiseigenaar x woz (k + δ)) = 0.3756 * δ := by
  have s0 := saldo_above_forfait woz k hk
  have s1 := saldo_above_forfait woz (k + δ) (by linarith)
  rw [belastbaar_werknemer_2026, s1] at hy
  rw [verschuldigd_werknemer_2026 x woz hk0 s0 (heffing2026_top _ _ (by linarith) hk0)
      (ahk2026_zero _ (by linarith)) (by simp only [pct]; linarith),
    verschuldigd_werknemer_2026 x woz (by linarith) s1 (heffing2026_top _ _ hy (by linarith))
      (ahk2026_zero _ (by linarith)) (by simp only [pct]; linarith)]
  norm_num [pct]; ring

/-- In 2025 an extra euro of mortgage interest raised the tax of an employee with an income of at
least € 76.821 by about half a cent, when the home costs stayed at or below the eigenwoningforfait.
In 2026 it lowers the tax by about 2 cents (`extra_interest_saving_hillen_top_bracket`).

With the 2025 figures, costs `k ≥ 0`, `δ ≥ 0`, `k + δ ≤ eigenwoningforfait p2025 woz`, and a
belastbaar inkomen of at least 76.821 after the extra costs: `verschuldigd(k) − verschuldigd(k + δ)
= −0,0047 × δ`. The euro lowered income by 7/30 (art. 3.123a lid 2: 1 − 76 2/3%), which saved 11,55
cents at 49,50%, while art. 2.10 lid 2 added 12,02 cents. -/
theorem extra_interest_raised_tax_hillen_top_bracket_2025 (x woz k δ : Euro) (hk : 0 ≤ k)
    (hδ : 0 ≤ δ) (hF : k + δ ≤ eigenwoningforfait p2025 woz)
    (hy : 76821 ≤ belastbaarInkomenWerkEnWoning jaar2025 (huiseigenaar x woz (k + δ))) :
    verschuldigd jaar2025 (huiseigenaar x woz k) -
      verschuldigd jaar2025 (huiseigenaar x woz (k + δ)) = -0.0047 * δ := by
  have hs : ∀ c ≤ eigenwoningforfait p2025 woz,
      saldoEigenWoning p2025 woz c = 7 / 30 * (eigenwoningforfait p2025 woz - c) := by
    intro c hc
    rw [saldo_hillen_zone_param p2025 woz c hc]
    norm_num [p2025, pct]
  have s0 := hs k (by linarith)
  have s1 := hs (k + δ) hF
  rw [belastbaar_werknemer, show jaar2025.eigenWoning = p2025 from rfl, s1] at hy
  rw [verschuldigd_werknemer_2025 x woz hk s0 (heffing2025_top _ _ (by linarith) hk)
      (ahk2025_zero _ (by linarith)) (by simp only [pct]; linarith),
    verschuldigd_werknemer_2025 x woz (by linarith) s1
      (heffing2025_top _ _ (by linarith) (by linarith)) (ahk2025_zero _ hy)
      (by simp only [pct]; linarith)]
  norm_num [pct]; ring

/-! ## 3. The repayment curve (art. 3.119c lid 1) -/

/-- The repayment curve starts at the whole debt and ends at zero: nothing has to be repaid at the
start, and everything by the end of the term.

For every term `n ≥ 1` and every monthly rate `i` above −100%, zero and negative rates included:
`maximaleEigenwoningschuld b0 i n 0 = b0` and `maximaleEigenwoningschuld b0 i n n = 0` (art. 3.119c
lid 1). -/
theorem maximaleEigenwoningschuld_start_and_end (b0 i : ℚ) (n : ℕ) (hi : -1 < i) (hn : n ≠ 0) :
    maximaleEigenwoningschuld b0 i n 0 = b0 ∧ maximaleEigenwoningschuld b0 i n n = 0 := by
  refine ⟨maximaleEigenwoningschuld_start b0 i n, ?_⟩
  rw [maximaleEigenwoningschuld_meetkundig, div_self (geom_sum_rate_pos i hi n hn).ne']
  ring

/-- The debt that still counts as eigenwoningschuld gets smaller every month.

For a start amount `b0 > 0`, a term `n ≥ 1` and a monthly rate `i` above −100%,
`maximaleEigenwoningschuld b0 i n x` strictly decreases in the months `x` that have passed
(art. 3.119c lid 1). -/
theorem maximaleEigenwoningschuld_strictAnti (b0 i : ℚ) (n : ℕ) (hb : 0 < b0) (hi : -1 < i)
    (hn : n ≠ 0) : StrictAnti (fun x : ℕ => maximaleEigenwoningschuld b0 i n x) := by
  intro x y hxy
  simp only [maximaleEigenwoningschuld_meetkundig]
  have hS := geom_sum_rate_pos i hi n hn
  have hlt : ∑ j ∈ Finset.range x, (1 + i) ^ j < ∑ j ∈ Finset.range y, (1 + i) ^ j :=
    Finset.sum_lt_sum_of_subset (Finset.range_mono hxy.le) (Finset.mem_range.mpr hxy)
      (by simp) (pow_pos (by linarith) x) (fun j _ _ => (pow_pos (by linarith) j).le)
  have := div_lt_div_of_pos_right hlt hS
  exact mul_lt_mul_of_pos_left (by linarith) hb

/-- For a loan without interest the model lets the curve fall by the same amount every month. The
printed formula is 0/0 at a zero rate, and this is the only value it can approach.

For a term `n ≥ 1`: as the rate `r ≠ 0` goes to 0, `maximaleEigenwoningschuld b0 r n x` tends to
`b0 × (1 − x/n)`, and it has no other limit. The law is silent about a zero rate
(art. 3.119c lid 1); this shows that the model's choice is the only one that keeps the formula
continuous. -/
theorem zero_rate_value_is_limit_of_printed_formula (b0 : ℚ) (n x : ℕ) (hn : n ≠ 0) :
    Tendsto (fun r => maximaleEigenwoningschuld b0 r n x) (𝓝[≠] 0) (𝓝 (b0 * (1 - (x : ℚ) / n))) ∧
    ∀ v, Tendsto (fun r => maximaleEigenwoningschuld b0 r n x) (𝓝[≠] 0) (𝓝 v) →
      v = b0 * (1 - (x : ℚ) / n) := by
  have h0 : maximaleEigenwoningschuld b0 0 n x = b0 * (1 - (x : ℚ) / n) := by
    unfold maximaleEigenwoningschuld; simp
  have ht : Tendsto (fun r => maximaleEigenwoningschuld b0 r n x) (𝓝[≠] 0)
      (𝓝 (b0 * (1 - (x : ℚ) / n))) := by
    rw [← h0]
    exact tendsto_nhdsWithin_of_tendsto_nhds
      (maximaleEigenwoningschuld_continuousAt_rate b0 n x hn 0 (by norm_num)).tendsto
  exact ⟨ht, fun v hv => tendsto_nhds_unique hv ht⟩

/-- A loan repaid in equal monthly amounts over the full term always passes the repayment test,
unless its interest rate is negative.

For `b0 > 0`, a monthly rate `i` above −100% and `0 < x < n`: a debt of `b0 × (1 − x/n)` satisfies
`voldoetAanAflossingseis` exactly when `i ≥ 0` (art. 3.119c lid 1). At a negative rate it is above
the curve at every moment within the term. -/
theorem linear_schedule_passes_iff_rate_nonneg (b0 i : ℚ) (n x : ℕ) (hb : 0 < b0) (hi : -1 < i)
    (hx0 : 0 < x) (hxn : x < n) :
    voldoetAanAflossingseis (b0 * (1 - (x : ℚ) / n)) b0 i n x ↔ 0 ≤ i := by
  have hn : n ≠ 0 := by omega
  have hSn := geom_sum_rate_pos i hi n hn
  have hnq : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hxq : (0 : ℚ) < x := by exact_mod_cast hx0
  have hxnq : (x : ℚ) < n := by exact_mod_cast hxn
  have hcast : ((n - x : ℕ) : ℚ) = n - x := Nat.cast_sub hxn.le
  have hsplit := Finset.sum_range_add_sum_Ico (fun j => (1 + i) ^ j) hxn.le
  unfold voldoetAanAflossingseis
  rw [maximaleEigenwoningschuld_meetkundig, mul_le_mul_iff_of_pos_left hb, sub_le_sub_iff_left,
    div_le_div_iff₀ hSn hnq]
  constructor
  · intro h
    by_contra hneg
    push Not at hneg
    have hq0 : 0 < 1 + i := by linarith
    have hq1 : 1 + i < 1 := by linarith
    have h1 : (x : ℚ) * (1 + i) ^ x < ∑ j ∈ Finset.range x, (1 + i) ^ j := by
      have := Finset.sum_lt_sum_of_nonempty (s := Finset.range x) (f := fun _ => (1 + i) ^ x)
        (g := fun j => (1 + i) ^ j) (Finset.nonempty_range_iff.mpr (by omega))
        (fun j hj => pow_lt_pow_right_of_lt_one₀ hq0 hq1 (Finset.mem_range.mp hj))
      simpa using this
    have h2 : ∑ j ∈ Finset.Ico x n, (1 + i) ^ j ≤ ((n - x : ℕ) : ℚ) * (1 + i) ^ x := by
      have := Finset.sum_le_card_nsmul (Finset.Ico x n) (fun j => (1 + i) ^ j) ((1 + i) ^ x)
        (fun j hj => pow_le_pow_of_le_one hq0.le hq1.le (Finset.mem_Ico.mp hj).1)
      simpa using this
    rw [hcast] at h2
    rw [← hsplit] at h
    nlinarith [mul_lt_mul_of_pos_left h1 (by linarith : (0 : ℚ) < n - x),
      mul_le_mul_of_nonneg_left h2 hxq.le]
  · intro hi0
    have hq1 : 1 ≤ 1 + i := by linarith
    have h1 : ∑ j ∈ Finset.range x, (1 + i) ^ j ≤ (x : ℚ) * (1 + i) ^ x := by
      have := Finset.sum_le_card_nsmul (Finset.range x) (fun j => (1 + i) ^ j) ((1 + i) ^ x)
        (fun j hj => pow_le_pow_right₀ hq1 (Finset.mem_range.mp hj).le)
      simpa using this
    have h2 : ((n - x : ℕ) : ℚ) * (1 + i) ^ x ≤ ∑ j ∈ Finset.Ico x n, (1 + i) ^ j := by
      have := Finset.card_nsmul_le_sum (Finset.Ico x n) (fun j => (1 + i) ^ j) ((1 + i) ^ x)
        (fun j hj => pow_le_pow_right₀ hq1 (Finset.mem_Ico.mp hj).1)
      simpa using this
    rw [hcast] at h2
    rw [← hsplit]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℚ) ≤ n - x),
      mul_le_mul_of_nonneg_left h2 hxq.le]

/-- A balance that a decree treats as on the repayment curve is 59 cents above it: € 305.227 fails
the test of art. 3.119c lid 1, and € 305.226 passes.

The decree of 24 January 2025 (BWBR0050717) has a loan of € 320.000 from 1 March 2020, at a market
rate of 4,5%, and a curve of € 305.227 on 30 November 2022, after 33 months. The exact value is
€ 305.226,41…, which the decree rounds up; the statute says «niet meer bedraagt dan» and has no
rounding rule. This uses the model's monthly rate, one twelfth of the yearly rate; with compound
interest both amounts would fail. The decree is an approval, so it may be more generous than the
statute. -/
theorem decree_2025_balance_305227_fails_repayment_test :
    verstrekenGeheleKalendermaanden 2020 3 1 2022 11 true = 33 ∧
    305226.41 < maximaleEigenwoningschuld 320000 (maandelijkseRentevoet (pct 4.5)) maximaleLooptijd
      (verstrekenGeheleKalendermaanden 2020 3 1 2022 11 true) ∧
    maximaleEigenwoningschuld 320000 (maandelijkseRentevoet (pct 4.5)) maximaleLooptijd
      (verstrekenGeheleKalendermaanden 2020 3 1 2022 11 true) < 305226.42 ∧
    ¬ voldoetAanAflossingseis 305227 320000 (maandelijkseRentevoet (pct 4.5)) maximaleLooptijd
      (verstrekenGeheleKalendermaanden 2020 3 1 2022 11 true) ∧
    voldoetAanAflossingseis 305226 320000 (maandelijkseRentevoet (pct 4.5)) maximaleLooptijd
      (verstrekenGeheleKalendermaanden 2020 3 1 2022 11 true) := by
  decide +kernel

/-! ## 4. Room letting (art. 3.114 lid 1) -/

/-- Renting out a room for at most € 6.633 in 2026 passes the amount test of the exemption. One cent
more fails it, and there is no partial exemption.

`kamerverhuurvrijstelling p2026 r` holds exactly when `r ≤ 6.633`, so for no `6.633 + ε` with `ε >
0` (art. 3.114 lid 1: «niet meer bedragen dan € 6.633 per jaar»). How the rent is taxed when the
test fails is not modelled. -/
theorem room_letting_exemption_cliff :
    (∀ r : Euro, kamerverhuurvrijstelling p2026 r ↔ r ≤ 6633) ∧
    kamerverhuurvrijstelling p2026 6633 ∧ ¬ kamerverhuurvrijstelling p2026 6634 ∧
    ∀ ε : Euro, 0 < ε → ¬ kamerverhuurvrijstelling p2026 (6633 + ε) := by
  refine ⟨fun r => by simp [kamerverhuurvrijstelling, p2026], by decide +kernel,
    by decide +kernel, fun ε hε h => ?_⟩
  simp only [kamerverhuurvrijstelling, p2026] at h
  linarith

end NlTax.Theorems.EigenWoning
