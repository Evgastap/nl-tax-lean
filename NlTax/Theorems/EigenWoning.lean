import NlTax.Inkomstenbelasting

/-!
# Theorems: the own home in box 1, tax year 2026

Statements about the real functions of `NlTax.Box1.EigenWoning`, `NlTax.Box1.Tarief`,
`NlTax.Heffingskortingen` and `NlTax.Inkomstenbelasting`, with the 2026 parameter sets
(`EigenWoning.p2026`, `Inkomstenbelasting.jaar2026`). Four areas:

1. The eigenwoningforfait of art. 3.112 lid 1: where it jumps, by exactly how much, where it is
   continuous, and that it never falls when the WOZ value rises.
2. The Hillen deduction of art. 3.123a: what is left of the forfait, what an extra euro of
   deductible interest does to income, and what it saves in tax in each part of the box 1 table
   once art. 2.10 lid 2 is applied (whole assessment, credits included), and the two places
   (38.883 and 78.426) where extra interest raises the tax because kolom III of art. 2.10 lid 1
   is printed a little below the exact amount.
3. The repayment test of art. 3.119c: start and end values, strictly falling curve, the zero-rate
   choice of the module as the limit of the printed formula, the linear schedule, and the decree
   example of 24 January 2025.
4. The room-letting exemption of art. 3.114 lid 1: the amount test at € 6.633.

Throughout section 2 the costs `k` are both the costs paid in the year (art. 3.110) and the costs
allocated to the year (art. 3.123a lid 4), as `saldoEigenWoning` assumes; one owner, no partner,
no letting. All amounts are exact: the law has no rounding rule for them.
-/

namespace NlTax.Theorems.EigenWoning

open NlTax NlTax.EigenWoning Filter Topology Set

/-! ## 1. Eigenwoningforfait (art. 3.112 lid 1) -/

/-- For a WOZ value of at most € 12.500 the forfait is nil (art. 3.112 lid 1, first row). -/
theorem forfait_row0 (w : Euro) (h : w ≤ 12500) : eigenwoningforfait p2026 w = 0 := by
  unfold eigenwoningforfait
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- Between € 12.500 and € 25.000 the forfait is 0,10% of the whole value (second row). -/
theorem forfait_row1 (w : Euro) (h1 : 12500 < w) (h2 : w ≤ 25000) :
    eigenwoningforfait p2026 w = pct 0.10 * w := by
  unfold eigenwoningforfait
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- Between € 25.000 and € 50.000 the forfait is 0,20% of the whole value (third row). -/
theorem forfait_row2 (w : Euro) (h1 : 25000 < w) (h2 : w ≤ 50000) :
    eigenwoningforfait p2026 w = pct 0.20 * w := by
  unfold eigenwoningforfait
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- Between € 50.000 and € 75.000 the forfait is 0,25% of the whole value (fourth row). -/
theorem forfait_row3 (w : Euro) (h1 : 50000 < w) (h2 : w ≤ 75000) :
    eigenwoningforfait p2026 w = pct 0.25 * w := by
  unfold eigenwoningforfait
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- Between € 75.000 and € 1.350.000 the forfait is 0,35% of the whole value (fifth row). -/
theorem forfait_row4 (w : Euro) (h1 : 75000 < w) (h2 : w ≤ 1350000) :
    eigenwoningforfait p2026 w = pct 0.35 * w := by
  unfold eigenwoningforfait
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- Above € 1.350.000 the forfait is € 4.725 plus 2,35% of the part above € 1.350.000 (top row). -/
theorem forfait_row5 (w : Euro) (h : 1350000 < w) :
    eigenwoningforfait p2026 w = 4725 + pct 2.35 * (w - 1350000) := by
  have hm : voorZoverMeerDan w 1350000 = w - 1350000 := by
    unfold voorZoverMeerDan; exact max_eq_right (by linarith)
  unfold eigenwoningforfait
  split_ifs <;> norm_num [p2026, pct, hm] at * <;> linarith

/-- The forfait is never negative. -/
theorem forfait_nonneg (w : Euro) : 0 ≤ eigenwoningforfait p2026 w := by
  rcases le_or_gt w 12500 with h0 | h0
  · rw [forfait_row0 w h0]
  rcases le_or_gt w 25000 with h1 | h1
  · rw [forfait_row1 w h0 h1]; norm_num [pct]; linarith
  rcases le_or_gt w 50000 with h2 | h2
  · rw [forfait_row2 w h1 h2]; norm_num [pct]; linarith
  rcases le_or_gt w 75000 with h3 | h3
  · rw [forfait_row3 w h2 h3]; norm_num [pct]; linarith
  rcases le_or_gt w 1350000 with h4 | h4
  · rw [forfait_row4 w h3 h4]; norm_num [pct]; linarith
  · rw [forfait_row5 w h4]; norm_num [pct]; linarith

/-- A higher WOZ value never gives a lower eigenwoningforfait.

`Monotone (eigenwoningforfait p2026)`: for all values `a ≤ b`, the forfait of `a` is at most the
forfait of `b`. Although each of the first rows takes its percentage of the whole value, the
percentages rise from row to row, so the jumps all go up (art. 3.112 lid 1, 2026 table). -/
theorem eigenwoningforfait_monotone : Monotone (eigenwoningforfait p2026) := by
  intro a b hab
  simp only [eigenwoningforfait, voorZoverMeerDan]
  simp only [max_def]
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- One euro of WOZ value past € 12.500, € 25.000, € 50.000 or € 75.000 adds about € 12,50,
€ 25, € 25 or € 75 to the eigenwoningforfait, because the next row's percentage then applies
to the whole value (for an owner in the Hillen zone only 28,133% of that reaches box 1 income).

The exact jumps, for every increase `ε` that stays inside the next row (art. 3.112 lid 1, the
rows are «meer dan … maar niet meer dan» and each percentage is «van deze waarde»):
* at 12.500: `F(12.500 + ε) − F(12.500) = 12,50 + 0,10% × ε` for `0 < ε ≤ 12.500`;
* at 25.000: `F(25.000 + ε) − F(25.000) = 25 + 0,20% × ε` for `0 < ε ≤ 25.000`;
* at 50.000: `F(50.000 + ε) − F(50.000) = 25 + 0,25% × ε` for `0 < ε ≤ 25.000`;
* at 75.000: `F(75.000 + ε) − F(75.000) = 75 + 0,35% × ε` for `0 < ε ≤ 1.275.000`. -/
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

/-- The concrete one-euro steps in 2026: € 12.501 instead of € 12.500 adds € 12,501 of forfait,
€ 25.001 adds € 25,002, € 50.001 adds € 25,0025, € 75.001 adds € 75,0035, and € 1.350.001
instead of € 1.350.000 adds only € 0,0235 (art. 3.112 lid 1). -/
theorem eigenwoningforfait_one_euro_steps :
    eigenwoningforfait p2026 12501 - eigenwoningforfait p2026 12500 = 12.501 ∧
    eigenwoningforfait p2026 25001 - eigenwoningforfait p2026 25000 = 25.002 ∧
    eigenwoningforfait p2026 50001 - eigenwoningforfait p2026 50000 = 25.0025 ∧
    eigenwoningforfait p2026 75001 - eigenwoningforfait p2026 75000 = 75.0035 ∧
    eigenwoningforfait p2026 1350001 - eigenwoningforfait p2026 1350000 = 0.0235 := by
  decide +kernel

/-- A function that rises by at least `J > 0` just to the right of `b` is not continuous at `b`. -/
theorem not_continuousAt_of_jump (f : ℚ → ℚ) (b J r : ℚ) (hJ : 0 < J) (hr : 0 < r)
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
theorem continuousAt_of_eqOn_Ioo (f g : ℚ → ℚ) (a b w : ℚ) (ha : a < w) (hb : w < b)
    (hg : ContinuousAt g w) (h : ∀ y, a < y → y < b → f y = g y) : ContinuousAt f w := by
  refine hg.congr ?_
  filter_upwards [Ioo_mem_nhds ha hb] with y hy
  exact (h y hy.1 hy.2).symm

/-- The eigenwoningforfait is continuous at every WOZ value except € 12.500, € 25.000, € 50.000
and € 75.000; in particular it is continuous at € 1.350.000, where only its slope changes.

`ContinuousAt (eigenwoningforfait p2026) w ↔ w ∉ {12.500, 25.000, 50.000, 75.000}` (topology of ℚ).
At the four low boundaries the percentage of the next row applies to the whole value
(art. 3.112 lid 1, «van deze waarde»); at € 1.350.000 the top row starts at
0,35% × 1.350.000 = € 4.725, the amount the fifth row reaches. -/
theorem eigenwoningforfait_continuousAt_iff (w : Euro) :
    ContinuousAt (eigenwoningforfait p2026) w ↔
      w ≠ 12500 ∧ w ≠ 25000 ∧ w ≠ 50000 ∧ w ≠ 75000 := by
  obtain ⟨j1, j2, j3, j4⟩ := eigenwoningforfait_jumps
  constructor
  · intro hc
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
    · exact not_continuousAt_of_jump _ _ 12.5 12500 (by norm_num) (by norm_num)
        (fun ε h1 h2 => by rw [j1 ε h1 h2]; norm_num [pct]; linarith) hc
    · exact not_continuousAt_of_jump _ _ 25 25000 (by norm_num) (by norm_num)
        (fun ε h1 h2 => by rw [j2 ε h1 h2]; norm_num [pct]; linarith) hc
    · exact not_continuousAt_of_jump _ _ 25 25000 (by norm_num) (by norm_num)
        (fun ε h1 h2 => by rw [j3 ε h1 h2]; norm_num [pct]; linarith) hc
    · exact not_continuousAt_of_jump _ _ 75 1275000 (by norm_num) (by norm_num)
        (fun ε h1 h2 => by rw [j4 ε h1 h2]; norm_num [pct]; linarith) hc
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

/-- The forfait is continuous at € 1.350.000, the start of the 2,35% top row (art. 3.112 lid 1):
the top row's € 4.725 is exactly 0,35% of € 1.350.000. -/
theorem eigenwoningforfait_continuousAt_1350000 :
    ContinuousAt (eigenwoningforfait p2026) 1350000 :=
  (eigenwoningforfait_continuousAt_iff 1350000).mpr (by norm_num)

/-! ## 2. The Hillen deduction (art. 3.123a) and what an extra euro of interest is worth -/

/-- For any parameter set: while the deductible costs stay at or below the forfait, the own home
adds `(1 − Hillen percentage) × (forfait − costs)` to box 1 income (art. 3.110, 3.123a lid 2,
3.1 lid 2 e and h). -/
theorem saldo_hillen_zone_param (p : Parameters) (woz k : Euro)
    (hk : k ≤ eigenwoningforfait p woz) :
    saldoEigenWoning p woz k = (1 - p.hillenPct) * (eigenwoningforfait p woz - k) := by
  unfold saldoEigenWoning belastbareInkomstenEigenWoning belastbareInkomsten
    aftrekGeenOfGeringeEigenwoningschuld voorZoverMeerDan
  rw [max_eq_right (by linarith)]
  ring

/-- A home owner whose deductible costs are at most the forfait is taxed in box 1 on only
28,133% of the difference between forfait and costs.

For every WOZ value and every `k ≤ eigenwoningforfait p2026 woz`:
`saldoEigenWoning p2026 woz k = 28,133% × (forfait − k)`, because the Hillen deduction of
art. 3.123a lid 2 takes away 71,867% of that difference (art. 3.110, 3.123a lid 1 and 2,
3.1 lid 2 e and h). -/
theorem saldo_hillen_zone (woz k : Euro) (hk : k ≤ eigenwoningforfait p2026 woz) :
    saldoEigenWoning p2026 woz k = pct 28.133 * (eigenwoningforfait p2026 woz - k) := by
  rw [saldo_hillen_zone_param p2026 woz k hk]
  norm_num [p2026, pct]

/-- A home without any debt (no deductible costs) adds exactly 28,133% of its forfait to box 1
income in 2026.

For every WOZ value: `saldoEigenWoning p2026 woz 0 = 28,133% × eigenwoningforfait p2026 woz`
(art. 3.112 lid 1, 3.110, 3.123a lid 2 with 71,867%). -/
theorem saldo_without_debt (woz : Euro) :
    saldoEigenWoning p2026 woz 0 = pct 28.133 * eigenwoningforfait p2026 woz := by
  rw [saldo_hillen_zone woz 0 (forfait_nonneg woz), sub_zero]

/-- Once the deductible costs reach the forfait, there is no Hillen deduction and the own home
adds forfait minus costs to box 1 income (a negative amount above the forfait).

For every WOZ value and every `k ≥ eigenwoningforfait p2026 woz`:
`saldoEigenWoning p2026 woz k = forfait − k` (art. 3.110; art. 3.123a lid 1 needs the benefits to
exceed the costs). -/
theorem saldo_above_forfait (woz k : Euro) (hk : eigenwoningforfait p2026 woz ≤ k) :
    saldoEigenWoning p2026 woz k = eigenwoningforfait p2026 woz - k := by
  unfold saldoEigenWoning belastbareInkomstenEigenWoning belastbareInkomsten
    aftrekGeenOfGeringeEigenwoningschuld voorZoverMeerDan
  rw [max_eq_left (by linarith)]
  ring

/-- While the costs stay at or below the forfait, an extra euro of deductible interest lowers
box 1 income by only € 0,28133, not by a euro.

For all `k`, `δ` with `k + δ ≤ eigenwoningforfait p2026 woz`:
`saldoEigenWoning p2026 woz k − saldoEigenWoning p2026 woz (k + δ) = 28,133% × δ`; for `δ = 1`
that is 0,28133 (art. 3.110 with art. 3.123a lid 2, 71,867%). Above the forfait the same euro
lowers income by a full euro (`saldo_above_forfait`). -/
theorem extra_interest_in_hillen_zone (woz k δ : Euro)
    (h : k + δ ≤ eigenwoningforfait p2026 woz) (hδ : 0 ≤ δ) :
    saldoEigenWoning p2026 woz k - saldoEigenWoning p2026 woz (k + δ) = pct 28.133 * δ ∧
    (δ = 1 → saldoEigenWoning p2026 woz k - saldoEigenWoning p2026 woz (k + δ) = 0.28133) := by
  have h1 : saldoEigenWoning p2026 woz k - saldoEigenWoning p2026 woz (k + δ) = pct 28.133 * δ := by
    rw [saldo_hillen_zone woz k (by linarith), saldo_hillen_zone woz (k + δ) h]; ring
  refine ⟨h1, fun h2 => ?_⟩
  rw [h1, h2]; norm_num [pct]

/-! ### The whole assessment for an employee with an own home

The employee of `NlTax.Inkomstenbelasting` with wage `x` (as other box 1 income and as
arbeidsinkomen), one main home with WOZ value `woz` and deductible costs `k`, and nothing else.
The lemmas below reduce `Inkomstenbelasting.verschuldigd` for this person to the box 1 levy minus
the algemene heffingskorting and the arbeidskorting. -/

/-- For the employee with a home, the belastbaar inkomen uit werk en woning is the wage plus the
own-home balance (art. 3.1, 3.110, 3.123a; no persoonsgebonden aftrek, no losses). -/
theorem belastbaar_werknemer (j : Inkomstenbelasting.Jaar) (x woz k : Euro) :
    Inkomstenbelasting.belastbaarInkomenWerkEnWoning j
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } =
      x + saldoEigenWoning j.eigenWoning woz k := by
  simp [Inkomstenbelasting.belastbaarInkomenWerkEnWoning, Inkomstenbelasting.inkomenWerkEnWoning,
    Inkomstenbelasting.persoonsgebondenAftrekBox1, Inkomstenbelasting.saldoEigenWoning]

/-- What the employee with a home owes, in closed form: the box 1 levy (tax with the correction
of art. 2.10 lid 2 on the costs `k`, plus premium) minus the algemene heffingskorting on the
belastbaar inkomen and the arbeidskorting on the wage, never below nil (art. 2.7, 8.8). The
hypotheses hold for 2025 and 2026 and say that the credit split has no zero denominator and that
no box 3 income arises from zero wealth. -/
theorem verschuldigd_werknemer (j : Inkomstenbelasting.Jaar) (x woz k : Euro) (hk : 0 ≤ k)
    (hG : Heffingskortingen.gecombineerdHeffingspercentage j.kortingen ≠ 0)
    (hG' : Heffingskortingen.gecombineerdHeffingspercentage j.kortingen - j.kortingen.premieAow ≠ 0)
    (h3 : Box3.belastbaarInkomenSparenEnBeleggen (Box3.voordeelUitSparenEnBeleggen j.box3 ⟨0, 0, 0⟩)
      none 0 = 0) :
    Inkomstenbelasting.verschuldigd j
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } =
      max 0 (Box1.gecombineerdeHeffingBox1 j.box1 .onder false
          (x + saldoEigenWoning j.eigenWoning woz k) k -
        (Heffingskortingen.algemeneHeffingskorting j.kortingen
            (x + saldoEigenWoning j.eigenWoning woz k) +
          Heffingskortingen.arbeidskorting j.kortingen x)) := by
  have hpga : Inkomstenbelasting.persoonsgebondenAftrekBox1 j
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } = 0 := by
    simp [Inkomstenbelasting.persoonsgebondenAftrekBox1]
  have hy := belastbaar_werknemer j x woz k
  have hb3 : Inkomstenbelasting.belastbaarInkomenSparenEnBeleggen j
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } = 0 := by
    unfold Inkomstenbelasting.belastbaarInkomenSparenEnBeleggen
      Inkomstenbelasting.voordeelSparenEnBeleggen
    rw [hpga]; simpa using h3
  have hv : Inkomstenbelasting.verzamelinkomen j
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } =
      x + saldoEigenWoning j.eigenWoning woz k := by
    unfold Inkomstenbelasting.verzamelinkomen
    rw [hb3]
    simp [Inkomstenbelasting.inkomenWerkEnWoning, hpga, Inkomstenbelasting.saldoEigenWoning]
  have hg : Box1.somGrondslagverminderendePosten (Inkomstenbelasting.grondslagverminderendePosten j
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) }) = k := by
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

/-- `verschuldigd_werknemer` for 2026. -/
theorem verschuldigd_werknemer_2026 (x woz k : Euro) (hk : 0 ≤ k) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } =
      max 0 (Box1.gecombineerdeHeffingBox1 Box1.jaar2026 .onder false
          (x + saldoEigenWoning p2026 woz k) k -
        (Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026
            (x + saldoEigenWoning p2026 woz k) +
          Heffingskortingen.arbeidskorting Heffingskortingen.p2026 x)) :=
  verschuldigd_werknemer Inkomstenbelasting.jaar2026 x woz k hk (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- `belastbaar_werknemer` for 2026. -/
theorem belastbaar_werknemer_2026 (x woz k : Euro) :
    Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } =
      x + saldoEigenWoning p2026 woz k :=
  belastbaar_werknemer Inkomstenbelasting.jaar2026 x woz k

/-- The 2026 box 1 levy below the AOW age in the top row: 18.001 + 49,50% above 78.426, plus
11,94% of the costs (art. 2.10 lid 2, the whole costs count once the income is above 78.426),
plus the maximum premium of 27,65% × 38.883. -/
theorem heffing2026_top (y g : Euro) (hy : 78426 < y) (hg : 0 ≤ g) :
    Box1.gecombineerdeHeffingBox1 Box1.jaar2026 .onder false y g =
      18001 + pct 49.50 * (y - 78426) + pct 11.94 * g + pct 27.65 * 38883 := by
  simp only [Box1.gecombineerdeHeffingBox1, Box1.belastingBox1, Box1.belastingWerkEnWoning,
    Box1.tariefsaanpassing, Box1.premieVolksverzekeringen, Box1.premieInkomen,
    Box1.maximumPremieInkomen, Box1.premiepercentage, Box1.tabel, voorZoverMeerDan, max_def,
    min_def]
  norm_num [Box1.jaar2026, Box1.tarief2026, Box1.premies2026, pct]
  split_ifs <;> linarith

/-- The 2026 box 1 levy in the second row when income plus costs stay at or below 78.426, so
that art. 2.10 lid 2 adds nothing. -/
theorem heffing2026_middle (y g : Euro) (hy : 38883 < y) (hyg : y + g ≤ 78426) (hg : 0 ≤ g) :
    Box1.gecombineerdeHeffingBox1 Box1.jaar2026 .onder false y g =
      3149 + pct 37.56 * (y - 38883) + pct 27.65 * 38883 := by
  simp only [Box1.gecombineerdeHeffingBox1, Box1.belastingBox1, Box1.belastingWerkEnWoning,
    Box1.tariefsaanpassing, Box1.premieVolksverzekeringen, Box1.premieInkomen,
    Box1.maximumPremieInkomen, Box1.premiepercentage, Box1.tabel, voorZoverMeerDan, max_def,
    min_def]
  norm_num [Box1.jaar2026, Box1.tarief2026, Box1.premies2026, pct]
  split_ifs <;> linarith

/-- The 2026 box 1 levy in the second row when income plus costs reach 78.426: art. 2.10
lid 2 adds 11,94% of the excess (which is at most 11,94% of the costs). -/
theorem heffing2026_middle_capped (y g : Euro) (hy : 38883 < y) (hy2 : y ≤ 78426)
    (hyg : 78426 ≤ y + g) :
    Box1.gecombineerdeHeffingBox1 Box1.jaar2026 .onder false y g =
      3149 + pct 37.56 * (y - 38883) + pct 11.94 * (y + g - 78426) + pct 27.65 * 38883 := by
  simp only [Box1.gecombineerdeHeffingBox1, Box1.belastingBox1, Box1.belastingWerkEnWoning,
    Box1.tariefsaanpassing, Box1.premieVolksverzekeringen, Box1.premieInkomen,
    Box1.maximumPremieInkomen, Box1.premiepercentage, Box1.tabel, voorZoverMeerDan, max_def,
    min_def]
  norm_num [Box1.jaar2026, Box1.tarief2026, Box1.premies2026, pct]
  split_ifs <;> linarith

/-- The 2026 box 1 levy in the first row (8,10% tax plus 27,65% premium) when income plus costs
stay at or below 78.426. -/
theorem heffing2026_first (y g : Euro) (hy : 0 < y) (hy2 : y ≤ 38883) (hyg : y + g ≤ 78426)
    (hg : 0 ≤ g) :
    Box1.gecombineerdeHeffingBox1 Box1.jaar2026 .onder false y g = pct 8.10 * y + pct 27.65 * y := by
  simp only [Box1.gecombineerdeHeffingBox1, Box1.belastingBox1, Box1.belastingWerkEnWoning,
    Box1.tariefsaanpassing, Box1.premieVolksverzekeringen, Box1.premieInkomen,
    Box1.maximumPremieInkomen, Box1.premiepercentage, Box1.tabel, voorZoverMeerDan, max_def,
    min_def]
  norm_num [Box1.jaar2026, Box1.tarief2026, Box1.premies2026, pct]
  split_ifs <;> linarith

/-- The 2026 algemene heffingskorting is nil from a verzamelinkomen of 78.424 (art. 8.10; it
reaches nil at 78.423,09). -/
theorem ahk2026_zero (v : Euro) (h : 78424 ≤ v) :
    Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026 v = 0 := by
  have e : Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026 v =
      max 0 (3115 - pct 6.398 * max 0 (v - 29736)) := rfl
  rw [e, max_eq_right (by linarith : (0 : ℚ) ≤ v - 29736)]
  exact max_eq_left (by norm_num [pct]; linarith)

/-- Between 29.736 and 78.423 the 2026 algemene heffingskorting falls by 6,398% of the income
above 29.736 (art. 8.10). -/
theorem ahk2026_phaseout (v : Euro) (h1 : 29736 ≤ v) (h2 : v ≤ 78423) :
    Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026 v =
      3115 - pct 6.398 * (v - 29736) := by
  have e : Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026 v =
      max 0 (3115 - pct 6.398 * max 0 (v - 29736)) := rfl
  rw [e, max_eq_right (by linarith : (0 : ℚ) ≤ v - 29736)]
  exact max_eq_right (by norm_num [pct]; linarith)

/-- Up to 29.736 the 2026 algemene heffingskorting is the full € 3.115 (art. 8.10). -/
theorem ahk2026_full (v : Euro) (h : v ≤ 29736) :
    Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026 v = 3115 := by
  have e : Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026 v =
      max 0 (3115 - pct 6.398 * max 0 (v - 29736)) := rfl
  rw [e, max_eq_left (by linarith : v - 29736 ≤ (0 : ℚ))]
  norm_num

/-- The 2026 arbeidskorting lies between nil and € 5.685 (art. 8.11 lid 2). -/
theorem arbeidskorting2026_bounds (x : Euro) :
    0 ≤ Heffingskortingen.arbeidskorting Heffingskortingen.p2026 x ∧
    Heffingskortingen.arbeidskorting Heffingskortingen.p2026 x ≤ 5685 := by
  unfold Heffingskortingen.arbeidskorting verminderdTotNihil
  refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
  have h1 : Heffingskortingen.arbeidskortingABC Heffingskortingen.p2026 x ≤ 5685 := by
    unfold Heffingskortingen.arbeidskortingABC
    exact (min_le_right _ _).trans (by norm_num [Heffingskortingen.p2026])
  have h2 : 0 ≤ Heffingskortingen.p2026.akAfbouwpercentage *
      voorZoverMeerDan x Heffingskortingen.p2026.akAfbouwgrens :=
    mul_nonneg (by norm_num [Heffingskortingen.p2026, pct]) (le_max_left _ _)
  linarith

/-- In 2026, for an employee in the top bracket whose home costs stay at or below the forfait, an
extra euro of mortgage interest saves just under 2 cents of tax: € 0,01985835.

For every wage `x`, WOZ value and costs `0 ≤ k`, extra costs `δ ≥ 0` with
`k + δ ≤ eigenwoningforfait p2026 woz`, and belastbaar inkomen uit werk en woning above 78.426
after the extra costs:
`verschuldigd(k) − verschuldigd(k + δ) = 0,01985835 × δ`.
The euro lowers income by 0,28133 (art. 3.123a lid 2, 71,867%), which saves
49,50% × 0,28133 = 0,13925835 (art. 2.10 lid 1), but it is a grondslagverminderende post
(art. 2.10 lid 3 d) so art. 2.10 lid 2 adds back 11,94% of it. The algemene heffingskorting is
nil there and the arbeidskorting does not change (art. 8.10, 8.11). -/
theorem extra_interest_saving_hillen_top_bracket (x woz k δ : Euro) (hk : 0 ≤ k) (hδ : 0 ≤ δ)
    (hF : k + δ ≤ eigenwoningforfait p2026 woz)
    (hy : 78426 < Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) }) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } -
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } =
      0.01985835 * δ := by
  rw [belastbaar_werknemer_2026, saldo_hillen_zone woz (k + δ) hF] at hy
  rw [verschuldigd_werknemer_2026 x woz k hk, verschuldigd_werknemer_2026 x woz (k + δ) (by linarith),
    saldo_hillen_zone woz k (by linarith), saldo_hillen_zone woz (k + δ) hF]
  obtain ⟨hak0, hak1⟩ := arbeidskorting2026_bounds x
  have hy0 : 78426 < x + pct 28.133 * (eigenwoningforfait p2026 woz - k) := by
    norm_num [pct] at hy ⊢; linarith
  rw [heffing2026_top _ _ hy0 hk, heffing2026_top _ _ hy (by linarith),
    ahk2026_zero _ (by linarith), ahk2026_zero _ (by linarith)]
  rw [max_eq_right (by norm_num [pct] at hy hy0 ⊢; linarith),
    max_eq_right (by norm_num [pct] at hy hy0 ⊢; linarith)]
  norm_num [pct]; ring

/-- In 2026, for an employee in the second bracket whose home costs stay at or below the forfait and
whose income plus costs stay at or below 78.423, an extra euro of mortgage interest saves
€ 0,1236670414.

Hypotheses as in `extra_interest_saving_hillen_top_bracket`, with the belastbaar inkomen after
the extra costs above 38.883 and that income plus the costs `k + δ` at most 78.423. Then
`verschuldigd(k) − verschuldigd(k + δ) = 0,1236670414 × δ = 0,28133 × (37,56% + 6,398%) × δ`:
the income falls by 0,28133 per euro (art. 3.123a lid 2), taxed at 37,56% (art. 2.10 lid 1),
and the lower verzamelinkomen raises the algemene heffingskorting by 6,398% of the fall
(art. 8.10 lid 2). Art. 2.10 lid 2 adds nothing because income plus costs stay below 78.426. -/
theorem extra_interest_saving_hillen_second_bracket (x woz k δ : Euro) (hk : 0 ≤ k) (hδ : 0 ≤ δ)
    (hF : k + δ ≤ eigenwoningforfait p2026 woz)
    (hy : 38883 < Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) })
    (hcap : Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } +
        (k + δ) ≤ 78423) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } -
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } =
      0.1236670414 * δ := by
  rw [belastbaar_werknemer_2026, saldo_hillen_zone woz (k + δ) hF] at hy hcap
  rw [verschuldigd_werknemer_2026 x woz k hk, verschuldigd_werknemer_2026 x woz (k + δ) (by linarith),
    saldo_hillen_zone woz k (by linarith), saldo_hillen_zone woz (k + δ) hF]
  obtain ⟨hak0, hak1⟩ := arbeidskorting2026_bounds x
  have hy0 : 38883 < x + pct 28.133 * (eigenwoningforfait p2026 woz - k) := by
    norm_num [pct] at hy ⊢; linarith
  have hcap0 : x + pct 28.133 * (eigenwoningforfait p2026 woz - k) + k ≤ 78423 := by
    norm_num [pct] at hcap ⊢; linarith
  rw [heffing2026_middle _ _ hy0 (by linarith) hk,
    heffing2026_middle _ _ hy (by linarith) (by linarith),
    ahk2026_phaseout _ (by linarith) (by linarith), ahk2026_phaseout _ (by linarith) (by linarith)]
  rw [max_eq_right (by norm_num [pct] at hy hy0 ⊢; linarith),
    max_eq_right (by norm_num [pct] at hy hy0 ⊢; linarith)]
  norm_num [pct]; ring

/-- In 2026, in the second bracket where art. 2.10 lid 2 already applies to part of the home
costs, an extra euro of mortgage interest within the Hillen zone saves € 0,0378578434.

Hypotheses: costs `0 ≤ k`, `k + δ ≤ forfait`, belastbaar inkomen above 38.883 after the extra
costs, at most 78.423 before them, and income plus costs at least 78.426 before them. Then
`verschuldigd(k) − verschuldigd(k + δ) = 0,0378578434 × δ`. Per euro: income falls by 0,28133
(saving 37,56% of it, plus 6,398% of it in algemene heffingskorting), but income plus costs rise by
0,71867, and art. 2.10 lid 2 takes 11,94% of that rise (0,085809198). -/
theorem extra_interest_saving_hillen_second_bracket_capped (x woz k δ : Euro) (hk : 0 ≤ k)
    (hδ : 0 ≤ δ) (hF : k + δ ≤ eigenwoningforfait p2026 woz)
    (hy : 38883 < Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) })
    (hy0 : Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } ≤ 78423)
    (hcap : 78426 ≤ Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } + k) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } -
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } =
      0.0378578434 * δ := by
  rw [belastbaar_werknemer_2026, saldo_hillen_zone woz (k + δ) hF] at hy
  rw [belastbaar_werknemer_2026, saldo_hillen_zone woz k (by linarith)] at hy0 hcap
  rw [verschuldigd_werknemer_2026 x woz k hk, verschuldigd_werknemer_2026 x woz (k + δ) (by linarith),
    saldo_hillen_zone woz k (by linarith), saldo_hillen_zone woz (k + δ) hF]
  obtain ⟨hak0, hak1⟩ := arbeidskorting2026_bounds x
  have h1 : x + pct 28.133 * (eigenwoningforfait p2026 woz - (k + δ)) ≤
      x + pct 28.133 * (eigenwoningforfait p2026 woz - k) := by
    norm_num [pct]; linarith
  have h2 : x + pct 28.133 * (eigenwoningforfait p2026 woz - k) + k ≤
      x + pct 28.133 * (eigenwoningforfait p2026 woz - (k + δ)) + (k + δ) := by
    norm_num [pct]; linarith
  rw [heffing2026_middle_capped _ _ (by linarith) (by linarith) hcap,
    heffing2026_middle_capped _ _ hy (by linarith) (by linarith),
    ahk2026_phaseout _ (by linarith) hy0, ahk2026_phaseout _ (by linarith) (by linarith)]
  rw [max_eq_right (by norm_num [pct] at hy hy0 h1 hcap ⊢; linarith),
    max_eq_right (by norm_num [pct] at hy hy0 h1 h2 hcap ⊢; linarith)]
  norm_num [pct]; ring

/-- In 2026, in the first bracket within the phase-out of the algemene heffingskorting, an extra
euro of mortgage interest within the Hillen zone saves € 0,1185749684.

Hypotheses: costs `0 ≤ k`, `k + δ ≤ forfait`, belastbaar inkomen at least 29.736 after the extra
costs and at most 38.883 before them, and income plus costs at most 78.426 after them. Then
`verschuldigd(k) − verschuldigd(k + δ) = 0,1185749684 × δ = 0,28133 × (8,10% + 27,65% + 6,398%) × δ`
(art. 3.123a lid 2; art. 2.10 lid 1 first row; Wfsv art. 10 with 17,90 + 0,10 + 9,65%;
art. 8.10 lid 2). -/
theorem extra_interest_saving_hillen_first_bracket (x woz k δ : Euro) (hk : 0 ≤ k) (hδ : 0 ≤ δ)
    (hF : k + δ ≤ eigenwoningforfait p2026 woz)
    (hy : 29736 ≤ Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) })
    (hy0 : Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } ≤ 38883)
    (hcap : Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } +
        (k + δ) ≤ 78426) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } -
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } =
      0.1185749684 * δ := by
  rw [belastbaar_werknemer_2026, saldo_hillen_zone woz (k + δ) hF] at hy hcap
  rw [belastbaar_werknemer_2026, saldo_hillen_zone woz k (by linarith)] at hy0
  rw [verschuldigd_werknemer_2026 x woz k hk, verschuldigd_werknemer_2026 x woz (k + δ) (by linarith),
    saldo_hillen_zone woz k (by linarith), saldo_hillen_zone woz (k + δ) hF]
  obtain ⟨hak0, hak1⟩ := arbeidskorting2026_bounds x
  have h1 : x + pct 28.133 * (eigenwoningforfait p2026 woz - (k + δ)) ≤
      x + pct 28.133 * (eigenwoningforfait p2026 woz - k) := by
    norm_num [pct]; linarith
  have h2 : x + pct 28.133 * (eigenwoningforfait p2026 woz - k) + k ≤
      x + pct 28.133 * (eigenwoningforfait p2026 woz - (k + δ)) + (k + δ) := by
    norm_num [pct]; linarith
  rw [heffing2026_first _ _ (by linarith) hy0 (by linarith) hk,
    heffing2026_first _ _ (by linarith) (by linarith) hcap (by linarith),
    ahk2026_phaseout _ (by linarith) (by linarith), ahk2026_phaseout _ hy (by linarith)]
  rw [max_eq_right (by norm_num [pct] at hy h1 ⊢; linarith),
    max_eq_right (by norm_num [pct] at hy ⊢; linarith)]
  norm_num [pct]; ring

/-- In 2026, in the first bracket below the phase-out of the algemene heffingskorting, an extra
euro of mortgage interest within the Hillen zone saves € 0,100575475.

Hypotheses: costs `0 ≤ k`, `k + δ ≤ forfait`, belastbaar inkomen at least 24.700 after the extra
costs and at most 29.736 before them, income plus costs at most 78.426 after them. Then
`verschuldigd(k) − verschuldigd(k + δ) = 0,100575475 × δ = 0,28133 × (8,10% + 27,65%) × δ`.
The lower bound 24.700 is a simple sufficient condition, not a sharp one: it makes sure the levy
(35,75% of at least 24.700, so at least 8.830,25) exceeds the largest possible credits
(€ 3.115 + € 5.685 = € 8.800), so the cap of art. 8.8 on the credits does not bind. At low enough
incomes that cap makes what is due nil, and then the extra interest saves nothing. -/
theorem extra_interest_saving_hillen_first_bracket_low (x woz k δ : Euro) (hk : 0 ≤ k)
    (hδ : 0 ≤ δ) (hF : k + δ ≤ eigenwoningforfait p2026 woz)
    (hy : 24700 ≤ Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) })
    (hy0 : Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } ≤ 29736)
    (hcap : Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } +
        (k + δ) ≤ 78426) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } -
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } =
      0.100575475 * δ := by
  rw [belastbaar_werknemer_2026, saldo_hillen_zone woz (k + δ) hF] at hy hcap
  rw [belastbaar_werknemer_2026, saldo_hillen_zone woz k (by linarith)] at hy0
  rw [verschuldigd_werknemer_2026 x woz k hk, verschuldigd_werknemer_2026 x woz (k + δ) (by linarith),
    saldo_hillen_zone woz k (by linarith), saldo_hillen_zone woz (k + δ) hF]
  obtain ⟨hak0, hak1⟩ := arbeidskorting2026_bounds x
  have h1 : x + pct 28.133 * (eigenwoningforfait p2026 woz - (k + δ)) ≤
      x + pct 28.133 * (eigenwoningforfait p2026 woz - k) := by
    norm_num [pct]; linarith
  have h2 : x + pct 28.133 * (eigenwoningforfait p2026 woz - k) + k ≤
      x + pct 28.133 * (eigenwoningforfait p2026 woz - (k + δ)) + (k + δ) := by
    norm_num [pct]; linarith
  rw [heffing2026_first _ _ (by linarith) (by linarith) (by linarith) hk,
    heffing2026_first _ _ (by linarith) (by linarith) hcap (by linarith),
    ahk2026_full _ hy0, ahk2026_full _ (by linarith)]
  rw [max_eq_right (by norm_num [pct] at hy h1 ⊢; linarith),
    max_eq_right (by norm_num [pct] at hy ⊢; linarith)]
  norm_num [pct]; ring

/-- In 2026, extra mortgage interest in the Hillen zone that moves the belastbaar inkomen from
above € 78.426 to between € 78.424 and € 78.426 costs a fixed € 0,3508 more tax, minus the usual
€ 0,01985835 per euro; so a small amount of extra interest raises what is due.

Hypotheses: costs `0 ≤ k`, `k + δ ≤ forfait`; belastbaar inkomen above 78.426 before the extra
costs and between 78.424 and 78.426 after them (income plus costs then stay at or above 78.426,
so art. 2.10 lid 2 still applies). Then
`verschuldigd(k + δ) − verschuldigd(k) = 0,3508 − 0,01985835 × δ`, which is positive for every
`δ` below 17,66 (exactly: below 0,3508 / 0,01985835 = 17,665…). Cause: kolom III of art. 2.10
lid 1 prints € 18.001 for the third row, while the second row reaches
3.149 + 37,56% × 39.543 = € 18.001,3508 at 78.426, so the table drops by € 0,3508 just above
78.426 (see `NlTax.Box1`). In the Hillen zone one euro of interest moves income by only 0,28133
(art. 3.123a lid 2), so that drop outweighs the saving. Outside the Hillen zone the same drop
outweighs the saving only for `δ` below 0,3508 / 0,3756 = 0,93. -/
theorem extra_interest_crossing_78426_in_hillen_zone (x woz k δ : Euro) (hk : 0 ≤ k) (hδ : 0 ≤ δ)
    (hF : k + δ ≤ eigenwoningforfait p2026 woz)
    (hy0 : 78426 < Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) })
    (hy1 : 78424 ≤ Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) })
    (hy2 : Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } ≤
        78426) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } -
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } =
      0.3508 - 0.01985835 * δ := by
  rw [belastbaar_werknemer_2026, saldo_hillen_zone woz (k + δ) hF] at hy1 hy2
  rw [belastbaar_werknemer_2026, saldo_hillen_zone woz k (by linarith)] at hy0
  have hcap : 78426 ≤ x + pct 28.133 * (eigenwoningforfait p2026 woz - (k + δ)) + (k + δ) := by
    norm_num [pct] at hy0 ⊢; linarith
  rw [verschuldigd_werknemer_2026 x woz k hk, verschuldigd_werknemer_2026 x woz (k + δ) (by linarith),
    saldo_hillen_zone woz k (by linarith), saldo_hillen_zone woz (k + δ) hF]
  obtain ⟨hak0, hak1⟩ := arbeidskorting2026_bounds x
  rw [heffing2026_top _ _ hy0 hk, heffing2026_middle_capped _ _ (by linarith) hy2 hcap,
    ahk2026_zero _ hy1, ahk2026_zero _ (by linarith)]
  rw [max_eq_right (by norm_num [pct] at hy0 hy1 hcap ⊢; linarith),
    max_eq_right (by norm_num [pct] at hy0 hy1 hcap ⊢; linarith)]
  norm_num [pct]; ring

/-- Finding (refutes "in 2026 extra deductible interest never raises the tax"): an employee with a
wage of € 77.722,90 and a home with WOZ value € 1.000.000 (forfait € 3.500) who pays € 1.001
instead of € 1.000 of mortgage interest owes € 0,33094165 MORE.

Exact claim: `verschuldigd jaar2026` with interest 1.001 minus that with interest 1.000 is
0,33094165 (belastbaar inkomen 78.426,225 before, 78.425,94367 after), so the statement
"for every wage, WOZ value and `k ≥ 0`, `verschuldigd(k + 1) ≤ verschuldigd(k)`" is false. This
is the general case `extra_interest_crossing_78426_in_hillen_zone` with δ = 1 (art. 2.10 lid 1
kolom III, 2.10 lid 2, 3.123a lid 2). The research notes (eigen-woning.md section 10) say the
2025 effect is gone in 2026 under their stated assumption that income stays above 78.426 after
the extra euro; that holds (`extra_interest_saving_hillen_top_bracket`), but the unqualified
statement does not. The same happens, with a larger rise, at 38.883
(`extra_interest_crossing_38883_in_hillen_zone`, `extra_interest_can_raise_tax_2026_near_38883`). -/
theorem extra_interest_can_raise_tax_2026 :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := 77722.9, arbeidsinkomen := 77722.9,
          eigenWoning := some (1000000, 1001) } -
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := 77722.9, arbeidsinkomen := 77722.9,
          eigenWoning := some (1000000, 1000) } = 0.33094165 ∧
    ¬ (∀ x woz k : Euro, 0 ≤ k →
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + 1) } ≤
        Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) }) := by
  have h : Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := 77722.9, arbeidsinkomen := 77722.9,
          eigenWoning := some (1000000, 1001) } -
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := 77722.9, arbeidsinkomen := 77722.9,
          eigenWoning := some (1000000, 1000) } = 0.33094165 := by
    decide +kernel
  refine ⟨h, fun hall => ?_⟩
  have := hall 77722.9 1000000 1000 (by norm_num)
  norm_num at this
  linarith

/-- In 2026, extra mortgage interest in the Hillen zone that moves the belastbaar inkomen from
above € 38.883 to at most € 38.883 can raise the tax by nearly € 0,523: for every extra amount
below € 4,22 what is due goes up.

Hypotheses: costs `0 ≤ k`, `k + δ ≤ forfait`; belastbaar inkomen `y₀` above 38.883 before the
extra costs, and `y₁` between 29.736 and 38.883 after them, with `y₁ + k + δ ≤ 78.426` (so
art. 2.10 lid 2 adds nothing). Then
`verschuldigd(k + δ) − verschuldigd(k) = 0,523 − 37,56% × (y₀ − 38.883) − 35,75% × (38.883 − y₁)
− 0,0179994934 × δ`, and this is at least `0,523 − 0,1236670414 × δ`, so positive for every
`δ` below 0,523 / 0,1236670414 = 4,229…. Cause: kolom III of art. 2.10 lid 1 prints € 3.149 for
the second row, while the first row reaches 8,10% × 38.883 = € 3.149,523 at 38.883; the premium
(Wfsv art. 8 lid 3, 10) is continuous there. The other terms: income falls by 0,28133 × δ
(art. 3.123a lid 2), taxed at 37,56% above 38.883 and at 8,10% + 27,65% below it, and the
algemene heffingskorting rises by 6,398% of the fall (art. 8.10). -/
theorem extra_interest_crossing_38883_in_hillen_zone (x woz k δ : Euro) (hk : 0 ≤ k) (hδ : 0 ≤ δ)
    (hF : k + δ ≤ eigenwoningforfait p2026 woz)
    (hy0 : 38883 < Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) })
    (hy1 : 29736 ≤ Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) })
    (hy2 : Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } ≤
        38883)
    (hcap : Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } +
        (k + δ) ≤ 78426) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } -
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } =
      0.523 - 0.3756 * (Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } -
          38883) -
        0.3575 * (38883 - Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) }) -
        0.0179994934 * δ ∧
    0.523 - 0.1236670414 * δ ≤
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } -
        Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } := by
  simp only [belastbaar_werknemer_2026] at hy0 hy1 hy2 hcap ⊢
  rw [saldo_hillen_zone woz (k + δ) hF] at hy1 hy2 hcap ⊢
  rw [saldo_hillen_zone woz k (by linarith)] at hy0 ⊢
  rw [verschuldigd_werknemer_2026 x woz k hk, verschuldigd_werknemer_2026 x woz (k + δ) (by linarith),
    saldo_hillen_zone woz k (by linarith), saldo_hillen_zone woz (k + δ) hF]
  obtain ⟨hak0, hak1⟩ := arbeidskorting2026_bounds x
  have hcap0 : x + pct 28.133 * (eigenwoningforfait p2026 woz - k) + k ≤ 78426 := by
    norm_num [pct] at hcap ⊢; linarith
  have hy0' : x + pct 28.133 * (eigenwoningforfait p2026 woz - k) ≤ 78423 := by
    norm_num [pct] at hy1 hy2 hcap ⊢; linarith
  rw [heffing2026_middle _ _ hy0 hcap0 hk,
    heffing2026_first _ _ (by linarith) hy2 hcap (by linarith),
    ahk2026_phaseout _ (by linarith) hy0', ahk2026_phaseout _ hy1 (by linarith)]
  rw [max_eq_right (by norm_num [pct] at hy1 ⊢; linarith),
    max_eq_right (by norm_num [pct] at hy0 ⊢; linarith)]
  constructor
  · norm_num [pct]; ring
  · norm_num [pct] at hy0 hy2 ⊢; nlinarith

/-- Finding: an employee with a wage of € 38.179,90 and a home with WOZ value € 1.000.000
(forfait € 3.500) who pays € 1.001 instead of € 1.000 of mortgage interest owes € 0,4003525316
MORE in 2026.

Exact claim: `verschuldigd jaar2026` with interest 1.001 minus that with interest 1.000 is
0,4003525316 (belastbaar inkomen 38.883,225 before, 38.882,94367 after). This is
`extra_interest_crossing_38883_in_hillen_zone` with δ = 1 (art. 2.10 lid 1 kolom III,
3.123a lid 2, 8.10). -/
theorem extra_interest_can_raise_tax_2026_near_38883 :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := 38179.9, arbeidsinkomen := 38179.9,
          eigenWoning := some (1000000, 1001) } -
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := 38179.9, arbeidsinkomen := 38179.9,
          eigenWoning := some (1000000, 1000) } = 0.4003525316 := by
  decide +kernel

/-- For contrast: in 2026, in the top bracket, once the home costs are at or above the forfait
(no Hillen deduction), an extra euro of mortgage interest saves € 0,3756.

For costs `0 ≤ k` with `eigenwoningforfait p2026 woz ≤ k`, extra costs `δ ≥ 0` and belastbaar
inkomen above 78.426 after them: `verschuldigd(k) − verschuldigd(k + δ) = 0,3756 × δ`, that is
49,50% of the full euro minus the 11,94% of art. 2.10 lid 2 (art. 2.10 lid 1 to 3 d, 3.110).
Compare € 0,01985835 inside the Hillen zone (`extra_interest_saving_hillen_top_bracket`). -/
theorem extra_interest_saving_above_forfait_top_bracket (x woz k δ : Euro) (hk0 : 0 ≤ k)
    (hk : eigenwoningforfait p2026 woz ≤ k) (hδ : 0 ≤ δ)
    (hy : 78426 < Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) }) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } -
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } =
      0.3756 * δ := by
  rw [belastbaar_werknemer_2026, saldo_above_forfait woz (k + δ) (by linarith)] at hy
  rw [verschuldigd_werknemer_2026 x woz k hk0, verschuldigd_werknemer_2026 x woz (k + δ) (by linarith),
    saldo_above_forfait woz k hk, saldo_above_forfait woz (k + δ) (by linarith)]
  obtain ⟨hak0, hak1⟩ := arbeidskorting2026_bounds x
  have hy0 : 78426 < x + (eigenwoningforfait p2026 woz - k) := by linarith
  rw [heffing2026_top _ _ hy0 hk0, heffing2026_top _ _ hy (by linarith),
    ahk2026_zero _ (by linarith), ahk2026_zero _ (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  norm_num [pct]; ring

/-- The 2025 parameter sets of every module, bundled like `Inkomstenbelasting.jaar2026`. Used
only to compare 2025 with 2026; with no box 3 wealth the box 3 set plays no part. -/
@[modelkeuze "bundel van de parameters 2025 van alle modules, voor de vergelijking 2025-2026"]
def jaar2025 : Inkomstenbelasting.Jaar where
  box1 := Box1.jaar2025
  eigenWoning := p2025
  kortingen := Heffingskortingen.p2025
  box3 := Box3.p2025

/-- The 2025 box 1 levy below the AOW age in the top row (table of art. 2.10 as in force on
1 January 2025, correction 12,02%, premium 27,65% of at most 38.441). -/
theorem heffing2025_top (y g : Euro) (hy : 76817 < y) (hg : 0 ≤ g) :
    Box1.gecombineerdeHeffingBox1 Box1.jaar2025 .onder false y g =
      17523 + pct 49.50 * (y - 76817) + pct 12.02 * g + pct 27.65 * 38441 := by
  simp only [Box1.gecombineerdeHeffingBox1, Box1.belastingBox1, Box1.belastingWerkEnWoning,
    Box1.tariefsaanpassing, Box1.premieVolksverzekeringen, Box1.premieInkomen,
    Box1.maximumPremieInkomen, Box1.premiepercentage, Box1.tabel, voorZoverMeerDan, max_def,
    min_def]
  norm_num [Box1.jaar2025, Box1.tarief2025, Box1.premies2025, pct]
  split_ifs <;> linarith

/-- The 2025 algemene heffingskorting is nil from a verzamelinkomen of 76.821 (it reaches nil at
76.820,08, art. 8.10 as in force on 1 January 2025). -/
theorem ahk2025_zero (v : Euro) (h : 76821 ≤ v) :
    Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2025 v = 0 := by
  have e : Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2025 v =
      max 0 (3068 - pct 6.337 * max 0 (v - 28406)) := rfl
  rw [e, max_eq_right (by linarith : (0 : ℚ) ≤ v - 28406)]
  exact max_eq_left (by norm_num [pct]; linarith)

/-- The 2025 arbeidskorting lies between nil and € 5.599 (art. 8.11 lid 2, 2025). -/
theorem arbeidskorting2025_bounds (x : Euro) :
    0 ≤ Heffingskortingen.arbeidskorting Heffingskortingen.p2025 x ∧
    Heffingskortingen.arbeidskorting Heffingskortingen.p2025 x ≤ 5599 := by
  unfold Heffingskortingen.arbeidskorting verminderdTotNihil
  refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
  have h1 : Heffingskortingen.arbeidskortingABC Heffingskortingen.p2025 x ≤ 5599 := by
    unfold Heffingskortingen.arbeidskortingABC
    exact (min_le_right _ _).trans (by norm_num [Heffingskortingen.p2025])
  have h2 : 0 ≤ Heffingskortingen.p2025.akAfbouwpercentage *
      voorZoverMeerDan x Heffingskortingen.p2025.akAfbouwgrens :=
    mul_nonneg (by norm_num [Heffingskortingen.p2025, pct]) (le_max_left _ _)
  linarith

/-- Comparison (2025 versus 2026, confirms the research notes): with the 2025 rules, an extra
euro of mortgage interest in the Hillen zone raised the tax of a top-bracket employee by
€ 0,0047; in 2026 it lowers it by € 0,01985835 (`extra_interest_saving_hillen_top_bracket`).

With the 2025 parameter sets (`jaar2025`), for costs `0 ≤ k`, `k + δ ≤ eigenwoningforfait p2025
woz` and belastbaar inkomen at least 76.821 after the extra costs:
`verschuldigd(k) − verschuldigd(k + δ) = −0,0047 × δ`. The euro lowered income by
1 − 76 2/3% = 7/30, saving 49,50% × 7/30 = 0,1155, while art. 2.10 lid 2 (12,02% in 2025) added
0,1202 (art. 3.123a lid 2, 2.10 lid 1 to 3 as in force on 1 January 2025). The lower bound 76.821
(not 76.817) is where the 2025 algemene heffingskorting is nil. -/
theorem extra_interest_raised_tax_hillen_top_bracket_2025 (x woz k δ : Euro) (hk : 0 ≤ k)
    (hδ : 0 ≤ δ) (hF : k + δ ≤ eigenwoningforfait p2025 woz)
    (hy : 76821 ≤ Inkomstenbelasting.belastbaarInkomenWerkEnWoning jaar2025
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) }) :
    Inkomstenbelasting.verschuldigd jaar2025
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } -
      Inkomstenbelasting.verschuldigd jaar2025
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } =
      -0.0047 * δ := by
  have hb : ∀ c, Inkomstenbelasting.belastbaarInkomenWerkEnWoning jaar2025
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, c) } =
      x + saldoEigenWoning p2025 woz c := fun c => belastbaar_werknemer jaar2025 x woz c
  have hv : ∀ c, 0 ≤ c → Inkomstenbelasting.verschuldigd jaar2025
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, c) } =
      max 0 (Box1.gecombineerdeHeffingBox1 Box1.jaar2025 .onder false
          (x + saldoEigenWoning p2025 woz c) c -
        (Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2025
            (x + saldoEigenWoning p2025 woz c) +
          Heffingskortingen.arbeidskorting Heffingskortingen.p2025 x)) := fun c hc =>
    verschuldigd_werknemer jaar2025 x woz c hc (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  have hs : ∀ c, c ≤ eigenwoningforfait p2025 woz →
      saldoEigenWoning p2025 woz c = 7 / 30 * (eigenwoningforfait p2025 woz - c) := by
    intro c hc
    rw [saldo_hillen_zone_param p2025 woz c hc]
    norm_num [p2025, pct]
  rw [hb, hs (k + δ) hF] at hy
  rw [hv k hk, hv (k + δ) (by linarith), hs k (by linarith), hs (k + δ) hF]
  obtain ⟨hak0, hak1⟩ := arbeidskorting2025_bounds x
  have hy0 : 76821 ≤ x + 7 / 30 * (eigenwoningforfait p2025 woz - k) := by linarith
  rw [heffing2025_top _ _ (by linarith) hk, heffing2025_top _ _ (by linarith) (by linarith),
    ahk2025_zero _ hy0, ahk2025_zero _ hy]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  norm_num [pct]; ring

/-! ## 3. The repayment test (art. 3.119c lid 1) -/

/-- The maximum debt of the repayment test can be written with geometric sums, and this one
formula holds at every rate, including the zero rate the module fills in by choice.

For all `b0`, `i`, `n`, `x`:
`maximaleEigenwoningschuld b0 i n x = b0 × (1 − S_x(i) / S_n(i))` with
`S_m(i) = ∑_{j<m} (1 + i)^j`. For `i ≠ 0` this is the printed formula of art. 3.119c lid 1, since
`(1 + i)^m − 1 = i × S_m(i)`; at `i = 0` it gives `b0 × (1 − x/n)`, the module's linear schedule. -/
theorem maximaleEigenwoningschuld_eq_geom_sum (b0 i : ℚ) (n x : ℕ) :
    maximaleEigenwoningschuld b0 i n x =
      b0 * (1 - (∑ j ∈ Finset.range x, (1 + i) ^ j) / (∑ j ∈ Finset.range n, (1 + i) ^ j)) := by
  unfold maximaleEigenwoningschuld
  split_ifs with h
  · subst h; simp
  · rw [← geom_sum_mul (1 + i) x, ← geom_sum_mul (1 + i) n, add_sub_cancel_left,
      mul_div_mul_right _ _ h]

/-- For a rate above −100% and at least one month, the geometric sum `S_n` is positive. -/
theorem geom_sum_rate_pos (i : ℚ) (hi : -1 < i) (n : ℕ) (hn : n ≠ 0) :
    0 < ∑ j ∈ Finset.range n, (1 + i) ^ j :=
  Finset.sum_pos (fun j _ => pow_pos (by linarith) j) (Finset.nonempty_range_iff.mpr hn)

/-- No repayment is required at the start, and the debt must be gone at the end of the maximum
term, at every monthly rate above −100% (so also at zero and negative rates).

For `n ≥ 1` and `i > −1`: `maximaleEigenwoningschuld b0 i n 0 = b0` and
`maximaleEigenwoningschuld b0 i n n = 0` (art. 3.119c lid 1, B_0 and B_n; the module proves the
end value for `i ≥ 0`, this extends it to negative rates). -/
theorem maximaleEigenwoningschuld_start_and_end (b0 i : ℚ) (n : ℕ) (hi : -1 < i) (hn : n ≠ 0) :
    maximaleEigenwoningschuld b0 i n 0 = b0 ∧ maximaleEigenwoningschuld b0 i n n = 0 := by
  refine ⟨maximaleEigenwoningschuld_start b0 i n, ?_⟩
  rw [maximaleEigenwoningschuld_eq_geom_sum, div_self (geom_sum_rate_pos i hi n hn).ne']
  ring

/-- Every month that passes lowers the maximum debt: the curve falls strictly, at every rate above
−100%.

For `b0 > 0`, `n ≥ 1` and `i > −1`, `x ↦ maximaleEigenwoningschuld b0 i n x` is strictly
decreasing in the elapsed months `x` (art. 3.119c lid 1). In particular this holds for every
positive rate, and at the zero rate by the module's choice. -/
theorem maximaleEigenwoningschuld_strictAnti (b0 i : ℚ) (n : ℕ) (hb : 0 < b0) (hi : -1 < i)
    (hn : n ≠ 0) : StrictAnti (fun x : ℕ => maximaleEigenwoningschuld b0 i n x) := by
  intro x y hxy
  simp only [maximaleEigenwoningschuld_eq_geom_sum]
  have hS := geom_sum_rate_pos i hi n hn
  have hlt : ∑ j ∈ Finset.range x, (1 + i) ^ j < ∑ j ∈ Finset.range y, (1 + i) ^ j :=
    Finset.sum_lt_sum_of_subset (Finset.range_mono hxy.le) (Finset.mem_range.mpr hxy)
      (by simp) (pow_pos (by linarith) x) (fun j _ _ => (pow_pos (by linarith) j).le)
  have := div_lt_div_of_pos_right hlt hS
  exact mul_lt_mul_of_pos_left (by linarith) hb

/-- The maximum debt depends continuously on the monthly rate at every rate above −100%, the zero
rate included.

For `n ≥ 1` and `i > −1`, `r ↦ maximaleEigenwoningschuld b0 r n x` is continuous at `i`
(topology of ℚ). This follows from `maximaleEigenwoningschuld_eq_geom_sum`: a quotient of
polynomials in `r` whose denominator is positive there. -/
theorem maximaleEigenwoningschuld_continuousAt_rate (b0 : ℚ) (n x : ℕ) (hn : n ≠ 0) (i : ℚ)
    (hi : -1 < i) : ContinuousAt (fun r => maximaleEigenwoningschuld b0 r n x) i := by
  simp only [maximaleEigenwoningschuld_eq_geom_sum]
  exact continuousAt_const.mul (continuousAt_const.sub
    (ContinuousAt.div₀ (by fun_prop) (by fun_prop) (geom_sum_rate_pos i hi n hn).ne'))

/-- The module's choice for a zero interest rate (art. 3.119c lid 1 is 0/0 there) is the only
value that fits the printed formula: as the rate goes to zero, the printed formula tends to the
linear schedule `b0 × (1 − x/n)`, and to nothing else.

For `n ≥ 1`: along rates `r ≠ 0` (where the module uses the printed formula),
`maximaleEigenwoningschuld b0 r n x → b0 × (1 − x/n)`, and any limit `v` along those rates equals
`b0 × (1 − x/n)`. So the zero-rate value is the continuous extension. For `b0 ≠ 0` and
`0 < x < n` it differs from both `b0` (what Lean's `a / 0 = 0` gives for the printed form) and
`0` (what it gives for the rewritten form). The law itself is silent at a zero rate; this shows
the module's choice is the only one that keeps the formula continuous. -/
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

/-- A loan repaid in equal monthly instalments of principal (linear) over the full term passes the
repayment test at any moment strictly inside the term if and only if the interest rate is not
negative.

For `b0 > 0`, `i > −1` and `0 < x < n`: a debt of `b0 × (1 − x/n)` (the linear balance after `x`
of `n` months) satisfies `voldoetAanAflossingseis` exactly when `i ≥ 0`. At a positive rate the
annuity curve of art. 3.119c lid 1 lies on or above the straight line (as the MvT says, a linear
loan passes); at a negative rate it lies strictly below, so a linear loan fails. -/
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
  rw [maximaleEigenwoningschuld_eq_geom_sum, mul_le_mul_iff_of_pos_left hb, sub_le_sub_iff_left,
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

/-- Finding on the decree of 24 January 2025 (BWBR0050717): the decree treats a balance of
€ 305.227 as on the market-rate curve, but the exact curve value is € 305.226,41…, so a debt of
€ 305.227 is about 59 cents too high and fails the repayment test; € 305.226 passes.

Loan of € 320.000 entered into on 1 March 2020, tested on 30 November 2022 (the last day of the
month), so `verstrekenGeheleKalendermaanden 2020 3 1 2022 11 true = 33` elapsed months; market
rate 4,5% a year, so `maandelijkseRentevoet (4,5%)` = 0,375% a month; term 360 months
(art. 3.119c lid 1). Then `305.226,41 < B_33 < 305.226,42`, `¬ voldoetAanAflossingseis 305.227 …`
and `voldoetAanAflossingseis 305.226 …`. The decree rounds up; the statute has no rounding rule,
and «niet meer bedraagt dan» leaves no margin for cents.

This rests on two module readings of points the statute leaves open: the count of x, and the
monthly rate as annual rate / 12, which the module chose because it reproduces this decree's own
figures. With the effective monthly rate
(1,045^(1/12) − 1) the curve value would be about 305.001, so 305.227 fails under either reading,
but 305.226 passes only under annual / 12. The decree is an approval (goedkeuring) and may be more
generous than the statute, so this does not show that the decree is unlawful; it shows that its
rounded figure lies 0,59 above the statutory curve. -/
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

/-- Room-letting proceeds of at most € 6.633 a year pass the amount test of the room-letting
exemption; any amount above it, even one cent, fails it, with no tolerance and no partial
exemption.

`kamerverhuurvrijstelling p2026 r ↔ r ≤ 6.633` for every `r`; it holds at 6.633 and fails at
`6.633 + ε` for every `ε > 0` (in particular at € 6.634). Art. 3.114 lid 1: «niet meer bedragen
dan € 6.633 per jaar». This restates the module's definition with the 2026 figure filled in; it
checks that figure, nothing deeper. The module models only this amount test, not what follows
when it fails (by the statute the whole proceeds are then no longer exempt; the Belastingdienst
moves the let part of the home to box 3), so the cliff in income is not stated here. -/
theorem room_letting_exemption_cliff :
    (∀ r : Euro, kamerverhuurvrijstelling p2026 r ↔ r ≤ 6633) ∧
    kamerverhuurvrijstelling p2026 6633 ∧ ¬ kamerverhuurvrijstelling p2026 6634 ∧
    ∀ ε : Euro, 0 < ε → ¬ kamerverhuurvrijstelling p2026 (6633 + ε) := by
  refine ⟨fun r => by simp [kamerverhuurvrijstelling, p2026], by decide +kernel,
    by decide +kernel, fun ε hε h => ?_⟩
  simp only [kamerverhuurvrijstelling, p2026] at h
  linarith

end NlTax.Theorems.EigenWoning
