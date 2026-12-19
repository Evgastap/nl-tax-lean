import NlTax.Box1.Tarief
import NlTax.Inkomstenbelasting

/-!
# Theorems: box 1 tariff and premiums, 2026

Facts about `NlTax.Box1` (Wet IB 2001 art. 2.10, 2.10a; Wfsv art. 8, 10, 11; Regeling Wfsv
art. 2.6, 2.7) with the 2026 parameter sets `tarief2026`, `tarief2026Voor1946`, `premies2026` and
`jaar2026`. All amounts are exact; nothing is rounded except where the module rounds.

Unless a theorem says otherwise, amounts are the box 1 levy (tax, lid 2 correction, premium)
BEFORE tax credits. The credits depend on income and age, so the amount finally due can move
differently; two theorems check the cliffs of sections 4 and 5 on the whole assessment
(`NlTax.Inkomstenbelasting.verschuldigd`).

Sections
1. The two tables row by row (helper facts used below).
2. Kolom III makes the tax fall at 38.883 and 78.426: exact size and extent of each drop, and the
   bound 0,523 on how much more a lower income can pay. Whole-euro rounding hides the drop.
3. Marginal rates per bracket, tax plus premium, for every AOW position.
4. Born before 1946 (art. 2.10a) against born on 1 January 1946: the older table costs more on a
   band of about 2,65 euro above 38.883, and less above it.
5. The AOW month cliff: June against July, December 1959 against January 1960, before and after
   credits.
6. Art. 2.10 lid 2: what a deduction saves, and the 20,04% rate in bracket 1.
7. The premium is capped.

Findings (claims that are false, each proved false below)
* "The tax never falls when income rises": false at 38.883 and 78.426
  (`tax_table_2026_not_monotone`).
* "Someone born before 1946 (art. 2.10a table, premium cap 41.123) never pays more than someone
  born later": false for income in (38.883, 38.883 + 5230/1971) (`older_table_not_always_better`),
  also after credits (`older_rules_cost_more_after_credits`). The art. 2.10a table alone is
  higher on (38.883, 38.883 + 2615/1473) (`older_table_tax_only_higher_iff`).
* "With deductions g, income between 78.426 − g and 78.426 is taxed at 49,50%": false in
  bracket 1 (`claim_top_rate_below_threshold_false`).

Caveat found in review: the AOW-month cliffs of section 5 are premium-only. Born 31 December
1959 against 1 January 1960, the gap in the amount due is 2.650,245 at 38.883, not 583,245,
because only the older person gets the ouderenkorting (`aow_cliffs_after_credits`).
-/

namespace NlTax.Theorems.Tarief

open NlTax NlTax.Box1

/-! ## 1. The tables row by row -/

/-- In the model, no income or a loss gives no tax under the art. 2.10 table (the table itself
is silent on it).
`belastingWerkEnWoning tarief2026 x = 0` for `x ≤ 0` (art. 2.10 lid 1, model choice 1). -/
theorem tax_2026_of_nonpos {x : Euro} (hx : x ≤ 0) : belastingWerkEnWoning tarief2026 x = 0 := by
  simp [belastingWerkEnWoning, hx]

/-- Up to 38.883 the tax is 8,10% of income.
For `0 ≤ x ≤ 38.883`, `belastingWerkEnWoning tarief2026 x = 8,10% · x` (art. 2.10 lid 1, row 1;
the upper bound is inclusive, «niet meer dan»). -/
theorem tax_2026_first_bracket {x : Euro} (h0 : 0 ≤ x) (h1 : x ≤ 38883) :
    belastingWerkEnWoning tarief2026 x = pct 8.10 * x := by
  unfold belastingWerkEnWoning
  split_ifs with ha hb <;> norm_num [tarief2026, pct] at * <;> linarith

/-- Between 38.883 and 78.426 the tax is the printed 3.149 plus 37,56% of the part above 38.883.
For `38.883 < x ≤ 78.426`, `belastingWerkEnWoning tarief2026 x = 3.149 + 37,56% · (x − 38.883)`
(art. 2.10 lid 1, row 2). -/
theorem tax_2026_second_bracket {x : Euro} (h0 : 38883 < x) (h1 : x ≤ 78426) :
    belastingWerkEnWoning tarief2026 x = 3149 + pct 37.56 * (x - 38883) := by
  unfold belastingWerkEnWoning
  split_ifs with ha hb hc <;> norm_num [tarief2026, pct] at * <;> linarith

/-- Above 78.426 the tax is the printed 18.001 plus 49,50% of the part above 78.426.
For `x > 78.426`, `belastingWerkEnWoning tarief2026 x = 18.001 + 49,50% · (x − 78.426)`
(art. 2.10 lid 1, row 3). -/
theorem tax_2026_third_bracket {x : Euro} (h0 : 78426 < x) :
    belastingWerkEnWoning tarief2026 x = 18001 + pct 49.50 * (x - 78426) := by
  unfold belastingWerkEnWoning
  split_ifs with ha hb hc <;> norm_num [tarief2026, pct] at * <;> linarith

/-- Born before 1946: up to 41.123 the tax is 8,10% of income.
For `0 ≤ x ≤ 41.123`, `belastingWerkEnWoning tarief2026Voor1946 x = 8,10% · x` (art. 2.10a
lid 1, row 1). -/
theorem tax_2026_pre1946_first_bracket {x : Euro} (h0 : 0 ≤ x) (h1 : x ≤ 41123) :
    belastingWerkEnWoning tarief2026Voor1946 x = pct 8.10 * x := by
  unfold belastingWerkEnWoning
  split_ifs with ha hb <;> norm_num [tarief2026Voor1946, pct] at * <;> linarith

/-- Born before 1946: between 41.123 and 78.426 the tax is 3.330 plus 37,56% above 41.123.
For `41.123 < x ≤ 78.426`, `belastingWerkEnWoning tarief2026Voor1946 x = 3.330 + 37,56% ·
(x − 41.123)` (art. 2.10a lid 1, row 2). -/
theorem tax_2026_pre1946_second_bracket {x : Euro} (h0 : 41123 < x) (h1 : x ≤ 78426) :
    belastingWerkEnWoning tarief2026Voor1946 x = 3330 + pct 37.56 * (x - 41123) := by
  unfold belastingWerkEnWoning
  split_ifs with ha hb hc <;> norm_num [tarief2026Voor1946, pct] at * <;> linarith

/-- Born before 1946: above 78.426 the tax is 17.341 plus 49,50% above 78.426.
For `x > 78.426`, `belastingWerkEnWoning tarief2026Voor1946 x = 17.341 + 49,50% · (x − 78.426)`
(art. 2.10a lid 1, row 3). -/
theorem tax_2026_pre1946_third_bracket {x : Euro} (h0 : 78426 < x) :
    belastingWerkEnWoning tarief2026Voor1946 x = 17341 + pct 49.50 * (x - 78426) := by
  unfold belastingWerkEnWoning
  split_ifs with ha hb hc <;> norm_num [tarief2026Voor1946, pct] at * <;> linarith

/-- The correction of art. 2.10 lid 2 for 2026 is 11,94% of the smaller of the deductions and the
part of income-plus-deductions above 78.426.
`tariefsaanpassing tarief2026 x g = 11,94% · min (max 0 (x + g − 78.426)) g`. -/
theorem correction_2026_eq (x g : Euro) :
    tariefsaanpassing tarief2026 x g = pct 11.94 * min (max 0 (x + g - 78426)) g := by
  simp only [tariefsaanpassing, voorZoverMeerDan, tarief2026]
  rw [mul_min_of_nonneg _ _ (by norm_num [pct])]

/-- The art. 2.10a table has the same lid 2 correction as art. 2.10 (same 78.426, same 11,94%).
`tariefsaanpassing tarief2026Voor1946 x g = tariefsaanpassing tarief2026 x g`. -/
theorem correction_2026_pre1946_eq (x g : Euro) :
    tariefsaanpassing tarief2026Voor1946 x g = tariefsaanpassing tarief2026 x g := rfl

/-- Without deductions there is no correction.
`tariefsaanpassing tarief2026 x 0 = 0` for every `x` (art. 2.10 lid 2). -/
theorem correction_2026_zero (x : Euro) : tariefsaanpassing tarief2026 x 0 = 0 := by
  rw [correction_2026_eq]; simp

/-- The correction of art. 2.10 lid 2 never falls when income rises, for fixed deductions.
`x ≤ y → tariefsaanpassing tarief2026 x g ≤ tariefsaanpassing tarief2026 y g`. -/
theorem correction_2026_mono (g : Euro) {x y : Euro} (hxy : x ≤ y) :
    tariefsaanpassing tarief2026 x g ≤ tariefsaanpassing tarief2026 y g := by
  rw [correction_2026_eq, correction_2026_eq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num [pct])
  exact min_le_min_right _ (max_le_max le_rfl (by linarith))

/-- The 2026 premium is the premium percentage times income, floored at nil and capped at 38.883.
`premieVolksverzekeringen jaar2026 a false x = premiepercentage premies2026 a · min (max 0 x)
38.883` (Wfsv art. 8 lid 1 and 3, art. 10 lid 1; the floor at nil is model choice 2, the Wfsv
has none). -/
theorem premium_2026_eq (a : AowPositie) (x : Euro) :
    premieVolksverzekeringen jaar2026 a false x
      = premiepercentage premies2026 a * min (max 0 x) 38883 := rfl

/-- Born before 1946, the premium is capped at 41.123 instead.
`premieVolksverzekeringen jaar2026 a true x = premiepercentage premies2026 a · min (max 0 x)
41.123` (Wfsv art. 8 lid 3, second sentence). -/
theorem premium_2026_pre1946_eq (a : AowPositie) (x : Euro) :
    premieVolksverzekeringen jaar2026 a true x
      = premiepercentage premies2026 a * min (max 0 x) 41123 := rfl

/-- The premium percentage is never negative, whatever the AOW position.
`0 ≤ premiepercentage premies2026 a` for all `a` (Wfsv art. 10, 11; Regeling Wfsv art. 2.6). -/
theorem premiepercentage_2026_nonneg (a : AowPositie) : 0 ≤ premiepercentage premies2026 a := by
  cases a with
  | onder => decide +kernel
  | erboven => decide +kernel
  | bereiktInMaand m => revert m; decide +kernel


/-- Born before 1946, with no income or a loss, the art. 2.10a table gives no tax.
`belastingWerkEnWoning tarief2026Voor1946 x = 0` for `x ≤ 0` (art. 2.10a lid 1, model
choice 1). -/
theorem tax_2026_pre1946_of_nonpos {x : Euro} (hx : x ≤ 0) :
    belastingWerkEnWoning tarief2026Voor1946 x = 0 := by
  simp [belastingWerkEnWoning, hx]

/-- Below the AOW age all year, the premium percentage is 27,65%.
`premiepercentage premies2026 .onder = 27,65%` (17,90 + 0,10 + 9,65; Wfsv art. 10 lid 1,
art. 11). -/
theorem premiepercentage_2026_onder : premiepercentage premies2026 .onder = pct 27.65 := by
  decide +kernel

/-- Past the AOW age all year, the premium percentage is 9,75%.
`premiepercentage premies2026 .erboven = 9,75%` (0,10 + 9,65; Wfsv art. 10 lid 2, art. 11). -/
theorem premiepercentage_2026_erboven : premiepercentage premies2026 .erboven = pct 9.75 := by
  decide +kernel

/-- The premium never falls when income rises.
`premieVolksverzekeringen jaar2026 a b` is monotone in the income, for every AOW position `a`
and both birth groups `b` (Wfsv art. 8 lid 1 and 3, art. 10). -/
theorem premium_2026_monotone (a : AowPositie) (geborenVoor1946 : Bool) :
    Monotone (premieVolksverzekeringen jaar2026 a geborenVoor1946) := by
  intro x y hxy
  exact mul_le_mul_of_nonneg_left (min_le_min_right _ (max_le_max le_rfl hxy))
    (premiepercentage_2026_nonneg a)

/-- The 2026 premie-inkomen is income floored at nil and capped at 38.883.
`premieInkomen jaar2026 false x = min (max 0 x) 38.883` (Wfsv art. 8 lid 1 and 3; model
choice 2). -/
theorem premium_base_2026_eq (x : Euro) : premieInkomen jaar2026 false x = min (max 0 x) 38883 :=
  rfl

/-- The premium base is between nil and 38.883, and reaches 38.883 exactly when income does.
For every `x`: `0 ≤ premieInkomen jaar2026 false x ≤ 38.883`, and `premieInkomen jaar2026 false x
= 38.883 ↔ 38.883 ≤ x` (Wfsv art. 8 lid 3). -/
theorem premium_base_2026_bounds (x : Euro) :
    0 ≤ premieInkomen jaar2026 false x ∧ premieInkomen jaar2026 false x ≤ 38883
    ∧ (premieInkomen jaar2026 false x = 38883 ↔ 38883 ≤ x) := by
  rw [premium_base_2026_eq]
  refine ⟨le_min (le_max_left _ _) (by norm_num), min_le_right _ _, ?_⟩
  constructor
  · intro h
    by_contra hx
    have : min (max 0 x) (38883 : ℚ) ≤ max 0 x := min_le_left _ _
    have : max 0 x < (38883 : ℚ) := max_lt (by norm_num) (not_le.mp hx)
    linarith
  · intro h
    rw [max_eq_right (by linarith), min_eq_right h]

/-- For someone born on or after 1 January 1946, the box 1 levy is the table tax, the lid 2
correction and the premium on income capped at 38.883.
`gecombineerdeHeffingBox1 jaar2026 a false x g = belastingWerkEnWoning tarief2026 x +
tariefsaanpassing tarief2026 x g + premiepercentage premies2026 a · min (max 0 x) 38.883`
(art. 2.10, art. 8.1 lid 1 b; Wfsv art. 8, 10). -/
theorem combined_2026_eq (a : AowPositie) (x g : Euro) :
    gecombineerdeHeffingBox1 jaar2026 a false x g
      = belastingWerkEnWoning tarief2026 x + tariefsaanpassing tarief2026 x g
        + premiepercentage premies2026 a * min (max 0 x) 38883 := rfl

/-- For someone born before 1946, the box 1 levy is the art. 2.10a table tax, the same lid 2
correction and the premium on income capped at 41.123.
`gecombineerdeHeffingBox1 jaar2026 a true x g = belastingWerkEnWoning tarief2026Voor1946 x +
tariefsaanpassing tarief2026 x g + premiepercentage premies2026 a · min (max 0 x) 41.123`
(art. 2.10a, art. 8.1 lid 1 b; Wfsv art. 8 lid 3, art. 10). -/
theorem combined_2026_pre1946_eq (a : AowPositie) (x g : Euro) :
    gecombineerdeHeffingBox1 jaar2026 a true x g
      = belastingWerkEnWoning tarief2026Voor1946 x + tariefsaanpassing tarief2026 x g
        + premiepercentage premies2026 a * min (max 0 x) 41123 := rfl

/-! ## 2. Kolom III: the tax falls at 38.883 and 78.426

Kolom III of art. 2.10 lid 1 prints 3.149 and 18.001, whole euros below the exact tax at the
boundary (3.149,523 and 18.001,3508). Each row starts from its printed amount, so one euro of
extra income just past a boundary lowers the tax. -/

/-- At exactly 38.883 the tax is 3.149,523, more than the 3.149 printed for the next row.
`belastingWerkEnWoning tarief2026 38.883 = 3.149,523` (art. 2.10 lid 1, row 1). -/
theorem tax_2026_at_38883 : belastingWerkEnWoning tarief2026 38883 = 3149.523 := by
  decide +kernel

/-- At exactly 78.426 the tax is 18.001,3508, more than the 18.001 printed for the next row.
`belastingWerkEnWoning tarief2026 78.426 = 18.001,3508` (art. 2.10 lid 1, row 2). -/
theorem tax_2026_at_78426 : belastingWerkEnWoning tarief2026 78426 = 18001.3508 := by
  decide +kernel

/-- Earning ε more than 38.883 (up to the next boundary) costs 37,56% of ε but first takes 0,523
off the tax.
For `0 < ε ≤ 39.543`: `T(38.883 + ε) = T(38.883) − 0,523 + 37,56% · ε`, where `T` is
`belastingWerkEnWoning tarief2026` (art. 2.10 lid 1, rows 1 and 2; kolom III). -/
theorem tax_2026_just_above_38883 {ε : Euro} (h0 : 0 < ε) (h1 : ε ≤ 39543) :
    belastingWerkEnWoning tarief2026 (38883 + ε)
      = belastingWerkEnWoning tarief2026 38883 - 0.523 + pct 37.56 * ε := by
  rw [tax_2026_second_bracket (by linarith) (by linarith), tax_2026_at_38883]
  ring

/-- Someone who earns a little more than 38.883 pays less tax than someone at 38.883, exactly
when the extra is under 2615/1878 euro (about 1,39).
For every `ε > 0`: `T(38.883 + ε) < T(38.883) ↔ ε < 2615/1878`. So the claim "for all ε in
(0, δ], T(38.883 + ε) < T(38.883)" holds exactly for `δ < 2615/1878`; at `δ = 2615/1878` the two
are equal (`tax_2026_back_at_level_38883`). Art. 2.10 lid 1, kolom III. -/
theorem tax_2026_falls_above_38883_iff {ε : Euro} (h0 : 0 < ε) :
    belastingWerkEnWoning tarief2026 (38883 + ε) < belastingWerkEnWoning tarief2026 38883
      ↔ ε < 2615 / 1878 := by
  rw [tax_2026_at_38883]
  rcases le_or_gt ε 39543 with h | h
  · rw [tax_2026_second_bracket (by linarith) (by linarith)]
    norm_num [pct]
    constructor <;> intro h' <;> linarith
  · rw [tax_2026_third_bracket (by linarith)]
    norm_num [pct]
    constructor <;> intro h' <;> linarith

/-- At 38.883 + 2615/1878 euro the tax is back at its level of 38.883.
`T(38.883 + 2615/1878) = T(38.883)` (art. 2.10 lid 1). -/
theorem tax_2026_back_at_level_38883 :
    belastingWerkEnWoning tarief2026 (38883 + 2615 / 1878)
      = belastingWerkEnWoning tarief2026 38883 := by
  decide +kernel

/-- Earning ε more than 78.426 costs 49,50% of ε but first takes 0,3508 off the tax.
For every `ε > 0`: `T(78.426 + ε) = T(78.426) − 0,3508 + 49,50% · ε` (art. 2.10 lid 1, rows 2
and 3; kolom III). -/
theorem tax_2026_just_above_78426 {ε : Euro} (h0 : 0 < ε) :
    belastingWerkEnWoning tarief2026 (78426 + ε)
      = belastingWerkEnWoning tarief2026 78426 - 0.3508 + pct 49.50 * ε := by
  rw [tax_2026_third_bracket (by linarith), tax_2026_at_78426]
  ring

/-- Someone who earns a little more than 78.426 pays less tax than someone at 78.426, exactly
when the extra is under 1754/2475 euro (about 0,71).
For every `ε > 0`: `T(78.426 + ε) < T(78.426) ↔ ε < 1754/2475` (art. 2.10 lid 1, kolom III). -/
theorem tax_2026_falls_above_78426_iff {ε : Euro} (h0 : 0 < ε) :
    belastingWerkEnWoning tarief2026 (78426 + ε) < belastingWerkEnWoning tarief2026 78426
      ↔ ε < 1754 / 2475 := by
  rw [tax_2026_just_above_78426 h0]
  norm_num [pct]
  constructor <;> intro h' <;> linarith

/-- FINDING: the printed 2026 table is not monotone; 38.884 euro of income is taxed less than
38.883.
`¬ Monotone (belastingWerkEnWoning tarief2026)`; witness `T(38.884) = 3.149,3756 <
T(38.883) = 3.149,523` (art. 2.10 lid 1, kolom III as printed). -/
theorem tax_table_2026_not_monotone : ¬ Monotone (belastingWerkEnWoning tarief2026) := by
  intro h
  have := h (show (38883 : ℚ) ≤ 38884 by norm_num)
  revert this
  decide +kernel

/-- A higher income never pays 0,523 or more less tax than a lower one.
For all `x ≤ y`: `T(x) < T(y) + 0,523` (art. 2.10 lid 1). The bound is sharp:
`tax_2026_almost_monotone_sharp`. -/
theorem tax_2026_almost_monotone {x y : Euro} (hxy : x ≤ y) :
    belastingWerkEnWoning tarief2026 x < belastingWerkEnWoning tarief2026 y + 0.523 := by
  unfold belastingWerkEnWoning
  split_ifs <;> norm_num [tarief2026, pct] at * <;> linarith

/-- No smaller bound than 0,523 works: for any margin below it, some higher income pays that
much less.
For every `c < 0,523` there are `x ≤ y` with `T(y) + c < T(x)` (art. 2.10 lid 1). -/
theorem tax_2026_almost_monotone_sharp {c : Euro} (hc : c < 0.523) :
    ∃ x y : Euro, x ≤ y ∧
      belastingWerkEnWoning tarief2026 y + c < belastingWerkEnWoning tarief2026 x := by
  rcases lt_or_ge c 0 with h | h
  · exact ⟨0, 0, le_rfl, by linarith⟩
  · refine ⟨38883, 38883 + (0.523 - c) / 2, by linarith, ?_⟩
    rw [tax_2026_second_bracket (by linarith) (by linarith), tax_2026_at_38883]
    norm_num [pct]
    linarith

/-- Born before 1946, a higher income never pays 0,963 or more less tax than a lower one.
For all `x ≤ y`: `belastingWerkEnWoning tarief2026Voor1946 x < belastingWerkEnWoning
tarief2026Voor1946 y + 0,963` (art. 2.10a lid 1; the drops are 0,963 at 41.123 and 0,0068 at
78.426). -/
theorem tax_2026_pre1946_almost_monotone {x y : Euro} (hxy : x ≤ y) :
    belastingWerkEnWoning tarief2026Voor1946 x
      < belastingWerkEnWoning tarief2026Voor1946 y + 0.963 := by
  unfold belastingWerkEnWoning
  split_ifs <;> norm_num [tarief2026Voor1946, pct] at * <;> linarith

/-- With tax, the lid 2 correction and the premium together, a higher income still never pays
0,523 or more less, whatever the AOW position and the deductions.
For all `a`, `g` and `x ≤ y`: `gecombineerdeHeffingBox1 jaar2026 a false x g <
gecombineerdeHeffingBox1 jaar2026 a false y g + 0,523` (art. 2.10 lid 1-2; Wfsv art. 8, 10). -/
theorem combined_2026_almost_monotone (a : AowPositie) (g : Euro) {x y : Euro} (hxy : x ≤ y) :
    gecombineerdeHeffingBox1 jaar2026 a false x g
      < gecombineerdeHeffingBox1 jaar2026 a false y g + 0.523 := by
  have h1 := tax_2026_almost_monotone hxy
  have h2 := correction_2026_mono g hxy
  have h3 := premium_2026_monotone a false hxy
  rw [premium_2026_eq, premium_2026_eq] at h3
  rw [combined_2026_eq, combined_2026_eq]
  linarith

/-- Rounding the tax down to whole euros, which the Belastingdienst's forms allow («U mag afronden
in uw voordeel»), hides both drops: the rounded tax never falls when income rises.
For all `x ≤ y`: `heleEuroNaarBeneden (T x) ≤ heleEuroNaarBeneden (T y)`. The rounding is
practice, not law (no provision orders it); kolom III equals the rounded-down tax at each
boundary. -/
theorem whole_euro_tax_2026_monotone {x y : Euro} (hxy : x ≤ y) :
    heleEuroNaarBeneden (belastingWerkEnWoning tarief2026 x)
      ≤ heleEuroNaarBeneden (belastingWerkEnWoning tarief2026 y) := by
  unfold heleEuroNaarBeneden
  apply Int.cast_le.mpr
  have key : ∀ k : ℤ, belastingWerkEnWoning tarief2026 x < k + 1 →
      (k : ℚ) ≤ belastingWerkEnWoning tarief2026 y →
      ⌊belastingWerkEnWoning tarief2026 x⌋ ≤ ⌊belastingWerkEnWoning tarief2026 y⌋ := by
    intro k h1 h2
    have a : ⌊belastingWerkEnWoning tarief2026 x⌋ < k + 1 := by
      rw [Int.floor_lt]; push_cast; exact h1
    have b : k ≤ ⌊belastingWerkEnWoning tarief2026 y⌋ := Int.le_floor.mpr h2
    omega
  have hT : ∀ z, belastingWerkEnWoning tarief2026 z = (if z ≤ 0 then 0 else
      if z ≤ 38883 then pct 8.10 * z else if z ≤ 78426 then 3149 + pct 37.56 * (z - 38883)
      else 18001 + pct 49.50 * (z - 78426)) := fun z => rfl
  rcases le_or_gt x 38883 with hx | hx
  · rcases le_or_gt y 38883 with hy | hy
    · apply Int.floor_mono; rw [hT, hT]; split_ifs <;> norm_num [pct] at * <;> linarith
    · apply key 3149 <;> rw [hT] <;> split_ifs <;> norm_num [pct] at * <;> linarith
  · rcases le_or_gt x 78426 with hx' | hx'
    · rcases le_or_gt y 78426 with hy | hy
      · apply Int.floor_mono; rw [hT, hT]; split_ifs <;> norm_num [pct] at * <;> linarith
      · apply key 18001 <;> rw [hT] <;> split_ifs <;> norm_num [pct] at * <;> linarith
    · apply Int.floor_mono; rw [hT, hT]; split_ifs <;> norm_num [pct] at * <;> linarith

/-- Software that adds up the brackets (8,10% of the first 38.883, 37,56% of the next part, ...)
charges 0,523 too much in bracket 2 and 0,8738 too much in bracket 3.
For `38.883 < x ≤ 78.426`: `T x = 8,10% · 38.883 + 37,56% · (x − 38.883) − 0,523`; for
`x > 78.426`: `T x = 8,10% · 38.883 + 37,56% · 39.543 + 49,50% · (x − 78.426) − 0,8738`
(art. 2.10 lid 1, kolom III as printed). -/
theorem tax_2026_bracket_sum_minus_rounding (x : Euro) :
    (38883 < x → x ≤ 78426 →
      belastingWerkEnWoning tarief2026 x = pct 8.10 * 38883 + pct 37.56 * (x - 38883) - 0.523)
    ∧ (78426 < x →
      belastingWerkEnWoning tarief2026 x
        = pct 8.10 * 38883 + pct 37.56 * 39543 + pct 49.50 * (x - 78426) - 0.8738) := by
  refine ⟨fun h1 h2 => ?_, fun h => ?_⟩
  · rw [tax_2026_second_bracket h1 h2]; norm_num [pct]; ring
  · rw [tax_2026_third_bracket h]; norm_num [pct]; ring

/-! ## 3. Marginal rates per bracket, tax plus premium

Without deductions (`g = 0`) and before credits; the phase-out of the credits adds to these
rates (`NlTax.Theorems.MarginaleDruk`). The premium is on income up to 38.883 (41.123 born
before 1946), so above that point only the tax rate counts. -/

/-- Below 38.883 each extra euro costs 8,10% tax plus the premium percentage of the person's
AOW position.
For every `a` and `x, y ∈ [0, 38.883]`: `F(y) − F(x) = (8,10% + premiepercentage premies2026 a)
· (y − x)`, where `F = gecombineerdeHeffingBox1 jaar2026 a false · 0` (art. 2.10 lid 1 row 1;
Wfsv art. 8 lid 3, art. 10; Regeling Wfsv art. 2.6). -/
theorem combined_rate_2026_first_bracket (a : AowPositie) {x y : Euro}
    (hx0 : 0 ≤ x) (hx : x ≤ 38883) (hy0 : 0 ≤ y) (hy : y ≤ 38883) :
    gecombineerdeHeffingBox1 jaar2026 a false y 0 - gecombineerdeHeffingBox1 jaar2026 a false x 0
      = (pct 8.10 + premiepercentage premies2026 a) * (y - x) := by
  rw [combined_2026_eq, combined_2026_eq, correction_2026_zero, correction_2026_zero,
    tax_2026_first_bracket hx0 hx, tax_2026_first_bracket hy0 hy, max_eq_right hx0,
    max_eq_right hy0, min_eq_left hx, min_eq_left hy]
  ring

/-- Below the AOW age all year, each euro up to 38.883 costs 35,75%.
For `x, y ∈ [0, 38.883]`: `F(y) − F(x) = 35,75% · (y − x)` with `a = .onder` (8,10 + 27,65;
art. 2.10 lid 1; Wfsv art. 10 lid 1, art. 11). -/
theorem combined_rate_2026_first_bracket_below_aow_age {x y : Euro}
    (hx0 : 0 ≤ x) (hx : x ≤ 38883) (hy0 : 0 ≤ y) (hy : y ≤ 38883) :
    gecombineerdeHeffingBox1 jaar2026 .onder false y 0
      - gecombineerdeHeffingBox1 jaar2026 .onder false x 0 = pct 35.75 * (y - x) := by
  rw [combined_rate_2026_first_bracket _ hx0 hx hy0 hy, premiepercentage_2026_onder]
  norm_num [pct]

/-- Past the AOW age (since before 2026), each euro up to 38.883 costs 17,85%.
For `x, y ∈ [0, 38.883]`: `F(y) − F(x) = 17,85% · (y − x)` with `a = .erboven` (8,10 + 9,75;
art. 2.10 lid 1; Wfsv art. 10 lid 2, art. 11). -/
theorem combined_rate_2026_first_bracket_above_aow_age {x y : Euro}
    (hx0 : 0 ≤ x) (hx : x ≤ 38883) (hy0 : 0 ≤ y) (hy : y ≤ 38883) :
    gecombineerdeHeffingBox1 jaar2026 .erboven false y 0
      - gecombineerdeHeffingBox1 jaar2026 .erboven false x 0 = pct 17.85 * (y - x) := by
  rw [combined_rate_2026_first_bracket _ hx0 hx hy0 hy, premiepercentage_2026_erboven]
  norm_num [pct]

/-- Between 38.883 and 78.426 each extra euro costs 37,56%, at any age: the premium is capped.
For every `a` and `x, y ∈ (38.883, 78.426]`: `F(y) − F(x) = 37,56% · (y − x)` (art. 2.10 lid 1
row 2; Wfsv art. 8 lid 3). -/
theorem combined_rate_2026_second_bracket (a : AowPositie) {x y : Euro}
    (hx0 : 38883 < x) (hx : x ≤ 78426) (hy0 : 38883 < y) (hy : y ≤ 78426) :
    gecombineerdeHeffingBox1 jaar2026 a false y 0 - gecombineerdeHeffingBox1 jaar2026 a false x 0
      = pct 37.56 * (y - x) := by
  rw [combined_2026_eq, combined_2026_eq, correction_2026_zero, correction_2026_zero,
    tax_2026_second_bracket hx0 hx, tax_2026_second_bracket hy0 hy,
    max_eq_right (by linarith : (0:ℚ) ≤ x), max_eq_right (by linarith : (0:ℚ) ≤ y),
    min_eq_right hx0.le, min_eq_right hy0.le]
  ring

/-- Above 78.426 each extra euro costs 49,50%, at any age.
For every `a` and `x, y > 78.426`: `F(y) − F(x) = 49,50% · (y − x)` (art. 2.10 lid 1 row 3;
Wfsv art. 8 lid 3). -/
theorem combined_rate_2026_third_bracket (a : AowPositie) {x y : Euro}
    (hx0 : 78426 < x) (hy0 : 78426 < y) :
    gecombineerdeHeffingBox1 jaar2026 a false y 0 - gecombineerdeHeffingBox1 jaar2026 a false x 0
      = pct 49.50 * (y - x) := by
  rw [combined_2026_eq, combined_2026_eq, correction_2026_zero, correction_2026_zero,
    tax_2026_third_bracket hx0, tax_2026_third_bracket hy0,
    max_eq_right (by linarith : (0:ℚ) ≤ x), max_eq_right (by linarith : (0:ℚ) ≤ y),
    min_eq_right (by linarith : (38883:ℚ) ≤ x), min_eq_right (by linarith : (38883:ℚ) ≤ y)]
  ring

/-- Born before 1946 (so past the AOW age), each euro up to 41.123 costs 17,85%.
For `x, y ∈ [0, 41.123]`: `F₁₉₄₅(y) − F₁₉₄₅(x) = 17,85% · (y − x)`, where `F₁₉₄₅ =
gecombineerdeHeffingBox1 jaar2026 .erboven true · 0` (art. 2.10a lid 1 row 1; Wfsv art. 8 lid 3
second sentence, art. 10 lid 2). -/
theorem combined_rate_2026_pre1946_first_bracket {x y : Euro}
    (hx0 : 0 ≤ x) (hx : x ≤ 41123) (hy0 : 0 ≤ y) (hy : y ≤ 41123) :
    gecombineerdeHeffingBox1 jaar2026 .erboven true y 0
      - gecombineerdeHeffingBox1 jaar2026 .erboven true x 0 = pct 17.85 * (y - x) := by
  rw [combined_2026_pre1946_eq, combined_2026_pre1946_eq, correction_2026_zero,
    correction_2026_zero, tax_2026_pre1946_first_bracket hx0 hx,
    tax_2026_pre1946_first_bracket hy0 hy, max_eq_right hx0,
    max_eq_right hy0, min_eq_left hx, min_eq_left hy, premiepercentage_2026_erboven]
  norm_num [pct]; ring

/-- Born before 1946, between 41.123 and 78.426 each extra euro costs 37,56%.
For every `a` and `x, y ∈ (41.123, 78.426]`: `F₁₉₄₅(y) − F₁₉₄₅(x) = 37,56% · (y − x)`
(art. 2.10a lid 1 row 2; Wfsv art. 8 lid 3). -/
theorem combined_rate_2026_pre1946_second_bracket (a : AowPositie) {x y : Euro}
    (hx0 : 41123 < x) (hx : x ≤ 78426) (hy0 : 41123 < y) (hy : y ≤ 78426) :
    gecombineerdeHeffingBox1 jaar2026 a true y 0 - gecombineerdeHeffingBox1 jaar2026 a true x 0
      = pct 37.56 * (y - x) := by
  rw [combined_2026_pre1946_eq, combined_2026_pre1946_eq, correction_2026_zero,
    correction_2026_zero, tax_2026_pre1946_second_bracket hx0 hx,
    tax_2026_pre1946_second_bracket hy0 hy,
    max_eq_right (by linarith : (0:ℚ) ≤ x), max_eq_right (by linarith : (0:ℚ) ≤ y),
    min_eq_right hx0.le, min_eq_right hy0.le]
  ring

/-- Born before 1946, above 78.426 each extra euro costs 49,50%.
For every `a` and `x, y > 78.426`: `F₁₉₄₅(y) − F₁₉₄₅(x) = 49,50% · (y − x)` (art. 2.10a lid 1
row 3). -/
theorem combined_rate_2026_pre1946_third_bracket (a : AowPositie) {x y : Euro}
    (hx0 : 78426 < x) (hy0 : 78426 < y) :
    gecombineerdeHeffingBox1 jaar2026 a true y 0 - gecombineerdeHeffingBox1 jaar2026 a true x 0
      = pct 49.50 * (y - x) := by
  rw [combined_2026_pre1946_eq, combined_2026_pre1946_eq, correction_2026_zero,
    correction_2026_zero, tax_2026_pre1946_third_bracket hx0, tax_2026_pre1946_third_bracket hy0,
    max_eq_right (by linarith : (0:ℚ) ≤ x), max_eq_right (by linarith : (0:ℚ) ≤ y),
    min_eq_right (by linarith : (41123:ℚ) ≤ x), min_eq_right (by linarith : (41123:ℚ) ≤ y)]
  ring

/-! ## 4. Born before 1946 against born on 1 January 1946

Both are past the AOW age in 2026 (`.erboven`). Art. 2.10a gives the older person a longer first
bracket (41.123) and Wfsv art. 8 lid 3 a higher premium cap (41.123). The lid 2 correction is the
same for both (`correction_2026_pre1946_eq`), so the results hold for every amount of
deductions `g`. `F₁₉₄₅` and `F₁₉₄₆` below are the box 1 levy before credits; the credits do not
depend on the year of birth (`Heffingskortingen.Persoon` has no such field), so where the credits
stay below the levy the difference carries over to the amount due
(`older_rules_cost_more_after_credits`). -/

/-- The exact difference in box 1 levy (before credits) between someone born before 1946 and
someone born on 1 January 1946 with the same income and deductions: nil up to 38.883, then 0,523
more for the older person falling by 19,71% per euro, then 441,944 less up to 78.426 and 441,60
less above it.
For every `x` and `g`: `F₁₉₄₅(x, g) − F₁₉₄₆(x, g)` equals `0` if `x ≤ 38.883`;
`0,523 − 19,71% · (x − 38.883)` if `38.883 < x ≤ 41.123`; `−441,944` if `41.123 < x ≤ 78.426`;
`−441,60` if `x > 78.426`. Here `F₁₉₄₅ = gecombineerdeHeffingBox1 jaar2026 .erboven true` and
`F₁₉₄₆ = gecombineerdeHeffingBox1 jaar2026 .erboven false` (art. 2.10 and 2.10a lid 1-2; Wfsv
art. 8 lid 3, art. 10 lid 2). -/
theorem older_table_difference (x g : Euro) :
    gecombineerdeHeffingBox1 jaar2026 .erboven true x g
      - gecombineerdeHeffingBox1 jaar2026 .erboven false x g
      = if x ≤ 38883 then 0
        else if x ≤ 41123 then 0.523 - pct 19.71 * (x - 38883)
        else if x ≤ 78426 then -441.944
        else -441.60 := by
  rw [combined_2026_pre1946_eq, combined_2026_eq, premiepercentage_2026_erboven]
  rcases le_or_gt x 0 with h0 | h0
  · rw [tax_2026_of_nonpos h0, tax_2026_pre1946_of_nonpos h0, max_eq_left h0]
    split_ifs <;> first | (exfalso; linarith) | norm_num
  rcases le_or_gt x 38883 with h1 | h1
  · rw [tax_2026_first_bracket h0.le h1, tax_2026_pre1946_first_bracket h0.le (by linarith),
      max_eq_right h0.le, min_eq_left h1, min_eq_left (by linarith)]
    split_ifs <;> first | (exfalso; linarith) | ring
  rcases le_or_gt x 41123 with h2 | h2
  · rw [tax_2026_second_bracket h1 (by linarith), tax_2026_pre1946_first_bracket h0.le h2,
      max_eq_right h0.le, min_eq_right h1.le, min_eq_left h2]
    split_ifs <;> first | (exfalso; linarith) | (norm_num [pct]; ring)
  rcases le_or_gt x 78426 with h3 | h3
  · rw [tax_2026_second_bracket h1 h3, tax_2026_pre1946_second_bracket h2 h3,
      max_eq_right h0.le, min_eq_right h1.le, min_eq_right h2.le]
    split_ifs <;> first | (exfalso; linarith) | (norm_num [pct]; ring)
  · rw [tax_2026_third_bracket h3, tax_2026_pre1946_third_bracket h3,
      max_eq_right h0.le, min_eq_right h1.le, min_eq_right h2.le]
    split_ifs <;> first | (exfalso; linarith) | (norm_num [pct]; ring)

/-- Before credits, the person born before 1946 pays more exactly when income lies in a band of
5230/1971 euro (about 2,65) just above 38.883.
For every `x` and `g`: `F₁₉₄₆(x, g) < F₁₉₄₅(x, g) ↔ 38.883 < x < 38.883 + 5230/1971`
(art. 2.10 and 2.10a lid 1; Wfsv art. 8 lid 3). -/
theorem older_table_costs_more_iff (x g : Euro) :
    gecombineerdeHeffingBox1 jaar2026 .erboven false x g
      < gecombineerdeHeffingBox1 jaar2026 .erboven true x g
      ↔ 38883 < x ∧ x < 38883 + 5230 / 1971 := by
  rw [← sub_pos, older_table_difference]
  split_ifs with c1 c2 c3
  · exact ⟨fun h => absurd h (lt_irrefl _), fun h => by linarith [h.1]⟩
  · simp only [pct]
    constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · intro h; linarith [h.2]
  · constructor
    · intro h; norm_num at h
    · intro h; linarith [h.2]
  · constructor
    · intro h; norm_num at h
    · intro h; linarith [h.2]

/-- Before credits, above 38.883 + 5230/1971 euro the person born before 1946 always pays less,
and below that never less.
For every `x` and `g`: `F₁₉₄₅(x, g) < F₁₉₄₆(x, g) ↔ 38.883 + 5230/1971 < x` (art. 2.10 and
2.10a lid 1; Wfsv art. 8 lid 3). -/
theorem older_table_costs_less_iff (x g : Euro) :
    gecombineerdeHeffingBox1 jaar2026 .erboven true x g
      < gecombineerdeHeffingBox1 jaar2026 .erboven false x g
      ↔ 38883 + 5230 / 1971 < x := by
  rw [← sub_neg, older_table_difference]
  split_ifs with c1 c2 c3
  · exact ⟨fun h => absurd h (lt_irrefl _), fun h => by linarith⟩
  · simp only [pct]
    constructor <;> intro h <;> linarith
  · exact ⟨fun _ => by linarith, fun _ => by norm_num⟩
  · exact ⟨fun _ => by linarith, fun _ => by norm_num⟩

/-- The extra box 1 levy for someone born before 1946 is always less than 0,523.
For every `x` and `g`: `F₁₉₄₅(x, g) < F₁₉₄₆(x, g) + 0,523` (art. 2.10 and 2.10a lid 1; Wfsv
art. 8 lid 3). -/
theorem older_table_extra_cost_lt (x g : Euro) :
    gecombineerdeHeffingBox1 jaar2026 .erboven true x g
      < gecombineerdeHeffingBox1 jaar2026 .erboven false x g + 0.523 := by
  rw [← sub_lt_iff_lt_add', older_table_difference]
  split_ifs with c1 c2 c3
  · norm_num
  · simp only [pct]; linarith
  · norm_num
  · norm_num

/-- FINDING: "someone born before 1946 never pays more than someone born later" is false; with
38.884 euro of income the person born before 1946 has a box 1 levy of 6.940,794 and the person
born on 1 January 1946 one of 6.940,4681.
`¬ ∀ x g, F₁₉₄₅(x, g) ≤ F₁₉₄₆(x, g)`, witness `x = 38.884`, `g = 0`. `F₁₉₄₅` uses both rules for
people born before 1946, the art. 2.10a table and the 41.123 premium cap (art. 2.10 and 2.10a
lid 1; Wfsv art. 8 lid 3). -/
theorem older_table_not_always_better :
    ¬ ∀ x g : Euro, gecombineerdeHeffingBox1 jaar2026 .erboven true x g
      ≤ gecombineerdeHeffingBox1 jaar2026 .erboven false x g := by
  intro h
  have := h 38884 0
  revert this
  decide +kernel

/-- The witness amounts: at 38.884 euro the person born before 1946 pays 6.940,794 and the person
born on 1 January 1946 pays 6.940,4681, so 0,3259 more for the older person.
`F₁₉₄₅(38.884, 0) = 6.940,794` and `F₁₉₄₆(38.884, 0) = 6.940,4681`. -/
theorem older_table_witness_38884 :
    gecombineerdeHeffingBox1 jaar2026 .erboven true 38884 0 = 6940.794
    ∧ gecombineerdeHeffingBox1 jaar2026 .erboven false 38884 0 = 6940.4681 := by
  decide +kernel

/-- The art. 2.10a table on its own (tax, no premium) is also higher than the art. 2.10 table, on
a shorter band of 2615/1473 euro (about 1,78) just above 38.883.
For every `x`: `belastingWerkEnWoning tarief2026 x < belastingWerkEnWoning tarief2026Voor1946 x
↔ 38.883 < x < 38.883 + 2615/1473` (2615/1473 = 0,523 / 29,46%, where 29,46% = 37,56% − 8,10%;
art. 2.10 and 2.10a lid 1). -/
theorem older_table_tax_only_higher_iff (x : Euro) :
    belastingWerkEnWoning tarief2026 x < belastingWerkEnWoning tarief2026Voor1946 x
      ↔ 38883 < x ∧ x < 38883 + 2615 / 1473 := by
  rcases le_or_gt x 0 with h0 | h0
  · rw [tax_2026_of_nonpos h0, tax_2026_pre1946_of_nonpos h0]
    exact ⟨fun h => absurd h (lt_irrefl _), fun h => by linarith [h.1]⟩
  rcases le_or_gt x 38883 with h1 | h1
  · rw [tax_2026_first_bracket h0.le h1, tax_2026_pre1946_first_bracket h0.le (by linarith)]
    exact ⟨fun h => absurd h (lt_irrefl _), fun h => by linarith [h.1]⟩
  rcases le_or_gt x 41123 with h2 | h2
  · rw [tax_2026_second_bracket h1 (by linarith), tax_2026_pre1946_first_bracket h0.le h2]
    simp only [pct]
    constructor
    · intro h; exact ⟨h1, by linarith⟩
    · intro h; linarith [h.2]
  rcases le_or_gt x 78426 with h3 | h3
  · rw [tax_2026_second_bracket h1 h3, tax_2026_pre1946_second_bracket h2 h3]
    simp only [pct]
    constructor
    · intro h; linarith
    · intro h; linarith [h.2]
  · rw [tax_2026_third_bracket h3, tax_2026_pre1946_third_bracket h3]
    simp only [pct]
    constructor
    · intro h; linarith
    · intro h; linarith [h.2]

/-- The finding holds for the amount finally due, after credits: a pensioner born before 1946
with 38.884 euro of pension pays 0,3259 more than one born on 1 January 1946.
`verschuldigd jaar2026 ⟨born before 1946, AOW age reached before 2026, overig inkomen 38.884,
arbeidsinkomen 0⟩ − verschuldigd jaar2026 ⟨same, born on or after 1 January 1946⟩ = 0,3259`
(`NlTax.Inkomstenbelasting.verschuldigd`: art. 2.7, 2.10, 2.10a, 8.8; Wfsv art. 8 lid 3, 10).
The credits are the same for both and smaller than the levy, so the 0,3259 of
`older_table_witness_38884` carries over unchanged. -/
theorem older_rules_cost_more_after_credits :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { geborenVoor1946 := true, aow := .bereiktVoorHetJaar,
          overigInkomenWerkEnWoning := 38884, arbeidsinkomen := 0 }
      - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { geborenVoor1946 := false, aow := .bereiktVoorHetJaar,
          overigInkomenWerkEnWoning := 38884, arbeidsinkomen := 0 } = 0.3259 := by
  decide +kernel

/-! ## 5. The AOW month cliff

Wfsv art. 10 lid 2 stops the AOW premium on the first day of the month in which the AOW age is
reached; Regeling Wfsv art. 2.6 blends the percentages over the year and rounds down to
hundredths of a percent. `bereiktInMaand m` is month `m + 1` (`5` = June, `6` = July). The tax
is the same for both people; only the premium differs.

Everything here is the box 1 levy BEFORE credits. The credits also depend on the AOW date: the
AOW part of the credits is cut by the days without AOW premieplicht (Regeling Wfsv art. 2.6a), and
the ouderenkorting (art. 8.17) goes to everyone who reaches the AOW age by 31 December. So the
amount due jumps by a different amount (`aow_cliffs_after_credits`). -/

/-- Reaching the AOW age one month later adds 1,49 percentage points to the premium percentage,
except from June to July, which adds 1,50.
For every `m : Fin 11`: `premiepercentage premies2026 (.bereiktInMaand (m + 1)) −
premiepercentage premies2026 (.bereiktInMaand m) = if m = 5 then 1,50% else 1,49%` (Wfsv
art. 10 lid 2; Regeling Wfsv art. 2.6, 2.7). -/
theorem aow_month_steps (m : Fin 11) :
    premiepercentage premies2026 (.bereiktInMaand m.succ)
      - premiepercentage premies2026 (.bereiktInMaand m.castSucc)
      = if m = 5 then pct 1.50 else pct 1.49 := by
  revert m; decide +kernel

/-- From December to "after the year" is also a 1,50-point step, and January is the same as
having passed the AOW age before the year.
`premiepercentage .onder − premiepercentage (.bereiktInMaand 11) = 1,50%` and
`premiepercentage (.bereiktInMaand 0) = premiepercentage .erboven` (Wfsv art. 10 lid 2;
Regeling Wfsv art. 2.6). -/
theorem aow_edges :
    premiepercentage premies2026 .onder - premiepercentage premies2026 (.bereiktInMaand 11)
      = pct 1.50
    ∧ premiepercentage premies2026 (.bereiktInMaand 0) = premiepercentage premies2026 .erboven := by
  decide +kernel

/-- Two people with the same income who reach the AOW age in consecutive months have box 1 levies
(before credits) that differ only in premium: 1,49% or 1,50% of their premium base.
For every `m : Fin 11`, `x` and `g`: `G(m + 1, x, g) − G(m, x, g) = (if m = 5 then 1,50% else
1,49%) · min (max 0 x) 38.883`, with `G(m, x, g) = gecombineerdeHeffingBox1 jaar2026
(.bereiktInMaand m) false x g` (Wfsv art. 8, 10 lid 2; Regeling Wfsv art. 2.6). -/
theorem aow_consecutive_months (m : Fin 11) (x g : Euro) :
    gecombineerdeHeffingBox1 jaar2026 (.bereiktInMaand m.succ) false x g
      - gecombineerdeHeffingBox1 jaar2026 (.bereiktInMaand m.castSucc) false x g
      = (if m = 5 then pct 1.50 else pct 1.49) * min (max 0 x) 38883 := by
  rw [combined_2026_eq, combined_2026_eq, ← aow_month_steps]
  ring

/-- Before credits, reaching the AOW age one month later never costs more than 583,245, and
costs exactly that only for June against July with income of at least 38.883.
For every `m : Fin 11`, `x`, `g`: `G(m + 1, x, g) − G(m, x, g) ≤ 583,245`, with equality iff
`m = 5 ∧ 38.883 ≤ x` (583,245 = 1,50% · 38.883; Wfsv art. 8 lid 3, art. 10 lid 2; Regeling Wfsv
art. 2.6). -/
theorem aow_consecutive_months_max (m : Fin 11) (x g : Euro) :
    gecombineerdeHeffingBox1 jaar2026 (.bereiktInMaand m.succ) false x g
      - gecombineerdeHeffingBox1 jaar2026 (.bereiktInMaand m.castSucc) false x g ≤ 583.245
    ∧ (gecombineerdeHeffingBox1 jaar2026 (.bereiktInMaand m.succ) false x g
      - gecombineerdeHeffingBox1 jaar2026 (.bereiktInMaand m.castSucc) false x g = 583.245
      ↔ m = 5 ∧ 38883 ≤ x) := by
  rw [aow_consecutive_months]
  obtain ⟨b0, b1, b2⟩ := premium_base_2026_bounds x
  rw [premium_base_2026_eq] at b0 b1 b2
  generalize min (max 0 x) (38883 : ℚ) = B at b0 b1 b2 ⊢
  rw [← b2]
  split_ifs with hm
  · simp only [hm, true_and, pct]
    refine ⟨by linarith, fun h => by linarith, fun h => by rw [h]; norm_num⟩
  · simp only [hm, false_and, iff_false, pct]
    refine ⟨by linarith, fun h => by norm_num at h; linarith⟩

/-- Before credits, someone who reaches the AOW age in July pays 1,50% of their premium base more
than someone with the same income who reaches it in June: at most 583,245, reached exactly from
38.883. After credits the gap is a little smaller (`aow_cliffs_after_credits`).
For every `x`, `g`: `G(6, x, g) − G(5, x, g) = 1,50% · min (max 0 x) 38.883`, this is at most
583,245, and it equals 583,245 iff `38.883 ≤ x` (Wfsv art. 8 lid 3, art. 10 lid 2; Regeling Wfsv
art. 2.6). -/
theorem aow_june_vs_july (x g : Euro) :
    gecombineerdeHeffingBox1 jaar2026 (.bereiktInMaand 6) false x g
      - gecombineerdeHeffingBox1 jaar2026 (.bereiktInMaand 5) false x g
      = pct 1.50 * min (max 0 x) 38883
    ∧ gecombineerdeHeffingBox1 jaar2026 (.bereiktInMaand 6) false x g
      - gecombineerdeHeffingBox1 jaar2026 (.bereiktInMaand 5) false x g ≤ 583.245
    ∧ (gecombineerdeHeffingBox1 jaar2026 (.bereiktInMaand 6) false x g
      - gecombineerdeHeffingBox1 jaar2026 (.bereiktInMaand 5) false x g = 583.245
      ↔ 38883 ≤ x) := by
  have e := aow_consecutive_months 5 x g
  have m := aow_consecutive_months_max 5 x g
  simp only [ite_true] at e m
  exact ⟨e, m.1, by simpa using m.2⟩

/-- Born on 31 December 1959 (AOW age 67 reached on 31 December 2026, so `.bereiktInMaand 11`)
against born on 1 January 1960 (reached on 1 January 2027, so `.onder` for 2026): before
credits, the younger person's box 1 levy is 1,50% of the premium base higher, at most 583,245,
reached exactly from 38.883. This is NOT the gap in the amount due: only the older person gets
the ouderenkorting, so after credits the gap is 2.650,245 at 38.883 (`aow_cliffs_after_credits`).
For every `x`, `g`: `gecombineerdeHeffingBox1 jaar2026 .onder false x g −
gecombineerdeHeffingBox1 jaar2026 (.bereiktInMaand 11) false x g = 1,50% · min (max 0 x)
38.883`, and it equals 583,245 iff `38.883 ≤ x`. The birth-date-to-position step is outside the
model (AOW art. 7a; AOW age 67 in 2026, Stcrt. 2020, 65110); the rest rests on Wfsv art. 10
lid 2 and Regeling Wfsv art. 2.6. -/
theorem born_dec1959_vs_jan1960 (x g : Euro) :
    gecombineerdeHeffingBox1 jaar2026 .onder false x g
      - gecombineerdeHeffingBox1 jaar2026 (.bereiktInMaand 11) false x g
      = pct 1.50 * min (max 0 x) 38883
    ∧ (gecombineerdeHeffingBox1 jaar2026 .onder false x g
      - gecombineerdeHeffingBox1 jaar2026 (.bereiktInMaand 11) false x g = 583.245
      ↔ 38883 ≤ x) := by
  have e : gecombineerdeHeffingBox1 jaar2026 .onder false x g
      - gecombineerdeHeffingBox1 jaar2026 (.bereiktInMaand 11) false x g
      = pct 1.50 * min (max 0 x) 38883 := by
    rw [combined_2026_eq, combined_2026_eq, ← aow_edges.1]; ring
  refine ⟨e, ?_⟩
  rw [e]
  obtain ⟨b0, b1, b2⟩ := premium_base_2026_bounds x
  rw [premium_base_2026_eq] at b0 b1 b2
  generalize min (max 0 x) (38883 : ℚ) = B at b0 b1 b2 ⊢
  rw [← b2]
  simp only [pct]
  exact ⟨fun h => by linarith, fun h => by rw [h]; norm_num⟩

/-- After credits the AOW-date cliffs are different: with 38.883 euro of pension (no wage), being
born on 1 January 1960 instead of 31 December 1959 costs 2.650,245 (the 583,245 premium step plus
the 2.067 ouderenkorting), and being born on 1 July 1959 instead of 30 June 1959 costs
339140008117/585000000 (about 579,73) instead of 583,245.
With `d s = verschuldigd jaar2026 ⟨AOW status s, overig inkomen 38.883, arbeidsinkomen 0⟩`:
`d nietBereikt − d (bereiktIn 12 31) = 2.650,245` and `d (bereiktIn 7 1) − d (bereiktIn 6 30) =
339140008117/585000000` (`NlTax.Inkomstenbelasting.verschuldigd`: art. 2.7, 8.8, 8.10, 8.17;
Wfsv art. 10 lid 2; Regeling Wfsv art. 2.6, 2.6a). Both numbers use the credit module's day
count for the AOW part of the credits (`Heffingskortingen.premieplichtAowFractie`, reading (a),
which gives 31 December a full year). Under the month reading (b) the person born on
31 December 1959 would get 11/12 of that part and the first gap would be smaller; the 2.067 of
ouderenkorting in it does not depend on the reading. -/
theorem aow_cliffs_after_credits :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { aow := .nietBereikt, overigInkomenWerkEnWoning := 38883, arbeidsinkomen := 0 }
      - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { aow := .bereiktIn 12 31, overigInkomenWerkEnWoning := 38883, arbeidsinkomen := 0 }
      = 2650.245
    ∧ Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { aow := .bereiktIn 7 1, overigInkomenWerkEnWoning := 38883, arbeidsinkomen := 0 }
      - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { aow := .bereiktIn 6 30, overigInkomenWerkEnWoning := 38883, arbeidsinkomen := 0 }
      = 339140008117 / 585000000 := by
  decide +kernel

/-! ## 6. Art. 2.10 lid 2: what a deduction saves

`g` is the sum of the grondslagverminderende posten deducted (art. 2.10 lid 3), `x` the
belastbaar inkomen after deducting them, so `x + g` is the income before. -/

/-- For income above 38.883, a deduction listed in art. 2.10 lid 3 (own-home costs,
persoonsgebonden aftrek, ondernemersaftrek, ...) of `g` saves exactly 37,56% of `g` in tax, less
0,3508 when the deduction takes income from above 78.426 to at most 78.426; so a positive
deduction never saves the 49,50% top rate.
For `x > 38.883` and `g ≥ 0`: `belastingBox1 tarief2026 (x + g) 0 − belastingBox1 tarief2026 x
g = 37,56% · g − (if x ≤ 78.426 < x + g then 0,3508 else 0)` (art. 2.10 lid 1-3). Deductions not
in lid 3 (for example lijfrente premiums) get no correction and are not covered here. -/
theorem deduction_saving_2026 {x g : Euro} (hx : 38883 < x) (hg : 0 ≤ g) :
    belastingBox1 tarief2026 (x + g) 0 - belastingBox1 tarief2026 x g
      = pct 37.56 * g - if x ≤ 78426 ∧ 78426 < x + g then 0.3508 else 0 := by
  unfold belastingBox1
  rw [correction_2026_zero, correction_2026_eq]
  rcases le_or_gt (x + g) 78426 with h1 | h1
  · rw [tax_2026_second_bracket (by linarith) h1, tax_2026_second_bracket hx (by linarith),
      max_eq_left (by linarith), min_eq_left hg, ite_eq_right (by intro h; linarith [h.2])]
    ring
  rcases le_or_gt x 78426 with h2 | h2
  · rw [tax_2026_third_bracket h1, tax_2026_second_bracket hx h2,
      max_eq_right (by linarith), min_eq_left (by linarith), ite_eq_left ⟨h2, h1⟩]
    norm_num [pct]; ring
  · rw [tax_2026_third_bracket h1, tax_2026_third_bracket h2,
      max_eq_right (by linarith), min_eq_right (by linarith),
      ite_eq_right (by intro h; linarith [h.1])]
    norm_num [pct]; ring

/-- For income above the top-bracket threshold, an art. 2.10 lid 3 deduction of `g` saves
exactly 37,56% of `g`, not the 49,50% top rate.
For `x > 78.426` and `g ≥ 0`: `belastingBox1 tarief2026 (x + g) 0 − belastingBox1 tarief2026 x
g = 37,56% · g` (art. 2.10 lid 1-3; 11,94% = 49,50% − 37,56% by art. 10.2a). -/
theorem deduction_saving_2026_top {x g : Euro} (hx : 78426 < x) (hg : 0 ≤ g) :
    belastingBox1 tarief2026 (x + g) 0 - belastingBox1 tarief2026 x g = pct 37.56 * g := by
  rw [deduction_saving_2026 (by linarith) hg, ite_eq_right (by intro h; linarith [h.1])]
  ring

/-- A positive deduction in the top bracket saves strictly less than 49,50% of it.
For `x > 78.426` and `g > 0`: `belastingBox1 tarief2026 (x + g) 0 − belastingBox1 tarief2026 x g
< 49,50% · g` (art. 2.10 lid 2). -/
theorem deduction_saving_2026_not_top_rate {x g : Euro} (hx : 78426 < x) (hg : 0 < g) :
    belastingBox1 tarief2026 (x + g) 0 - belastingBox1 tarief2026 x g < pct 49.50 * g := by
  rw [deduction_saving_2026_top hx hg.le]
  norm_num [pct]
  linarith

/-- The premium does not change this: tax plus premium falls by the same amount, at any age.
For every `a`, `x > 38.883`, `g ≥ 0`: `gecombineerdeHeffingBox1 jaar2026 a false (x + g) 0 −
gecombineerdeHeffingBox1 jaar2026 a false x g = 37,56% · g − (if x ≤ 78.426 < x + g then 0,3508
else 0)` (art. 2.10 lid 1-3; Wfsv art. 8 lid 3: the premium is capped below `x`). -/
theorem deduction_saving_2026_combined (a : AowPositie) {x g : Euro} (hx : 38883 < x)
    (hg : 0 ≤ g) :
    gecombineerdeHeffingBox1 jaar2026 a false (x + g) 0
      - gecombineerdeHeffingBox1 jaar2026 a false x g
      = pct 37.56 * g - if x ≤ 78426 ∧ 78426 < x + g then 0.3508 else 0 := by
  rw [← deduction_saving_2026 hx hg, combined_2026_eq, combined_2026_eq,
    max_eq_right (by linarith : (0:ℚ) ≤ x + g), max_eq_right (by linarith : (0:ℚ) ≤ x),
    min_eq_right (by linarith : (38883:ℚ) ≤ x + g), min_eq_right hx.le]
  unfold belastingBox1
  ring

/-- With deductions so large that income plus deductions passes 78.426 while income itself is in
bracket 1, each extra euro of income costs 20,04% tax (8,10% + 11,94%), not 8,10%.
For `x, y ∈ [0, 38.883]` with `x + g ≥ 78.426` and `y + g ≥ 78.426`:
`belastingBox1 tarief2026 y g − belastingBox1 tarief2026 x g = 20,04% · (y − x)` (art. 2.10
lid 1-2). -/
theorem marginal_rate_2026_first_bracket_large_deduction {g x y : Euro}
    (hx0 : 0 ≤ x) (hx : x ≤ 38883) (hy0 : 0 ≤ y) (hy : y ≤ 38883)
    (hxg : 78426 ≤ x + g) (hyg : 78426 ≤ y + g) :
    belastingBox1 tarief2026 y g - belastingBox1 tarief2026 x g = pct 20.04 * (y - x) := by
  unfold belastingBox1
  rw [correction_2026_eq, correction_2026_eq, tax_2026_first_bracket hx0 hx,
    tax_2026_first_bracket hy0 hy, max_eq_right (by linarith), max_eq_right (by linarith),
    min_eq_left (by linarith), min_eq_left (by linarith)]
  norm_num [pct]; ring

/-- In that case the premium comes on top: each euro costs 20,04% plus the premium percentage.
For every `a`, `x, y ∈ [0, 38.883]` with `x + g, y + g ≥ 78.426`: `gecombineerdeHeffingBox1
jaar2026 a false y g − gecombineerdeHeffingBox1 jaar2026 a false x g = (20,04% +
premiepercentage premies2026 a) · (y − x)` (art. 2.10 lid 1-2; Wfsv art. 8, 10). -/
theorem combined_marginal_rate_2026_first_bracket_large_deduction (a : AowPositie) {g x y : Euro}
    (hx0 : 0 ≤ x) (hx : x ≤ 38883) (hy0 : 0 ≤ y) (hy : y ≤ 38883)
    (hxg : 78426 ≤ x + g) (hyg : 78426 ≤ y + g) :
    gecombineerdeHeffingBox1 jaar2026 a false y g - gecombineerdeHeffingBox1 jaar2026 a false x g
      = (pct 20.04 + premiepercentage premies2026 a) * (y - x) := by
  have h := marginal_rate_2026_first_bracket_large_deduction hx0 hx hy0 hy hxg hyg
  unfold belastingBox1 at h
  rw [combined_2026_eq, combined_2026_eq, max_eq_right hx0, max_eq_right hy0, min_eq_left hx,
    min_eq_left hy]
  linear_combination h

/-- Below the AOW age that is 47,69% per euro.
For `x, y ∈ [0, 38.883]` with `x + g, y + g ≥ 78.426`: the difference with `a = .onder` is
`47,69% · (y − x)` (20,04 + 27,65; art. 2.10 lid 1-2; Wfsv art. 10, 11). -/
theorem combined_marginal_rate_2026_first_bracket_large_deduction_below_aow_age {g x y : Euro}
    (hx0 : 0 ≤ x) (hx : x ≤ 38883) (hy0 : 0 ≤ y) (hy : y ≤ 38883)
    (hxg : 78426 ≤ x + g) (hyg : 78426 ≤ y + g) :
    gecombineerdeHeffingBox1 jaar2026 .onder false y g
      - gecombineerdeHeffingBox1 jaar2026 .onder false x g = pct 47.69 * (y - x) := by
  rw [combined_marginal_rate_2026_first_bracket_large_deduction _ hx0 hx hy0 hy hxg hyg,
    premiepercentage_2026_onder]
  norm_num [pct]

/-- In bracket 2, with deductions that take income plus deductions past 78.426, each extra euro
costs 49,50% (37,56% + 11,94%), at any age.
For every `a`, `x, y ∈ (38.883, 78.426]` with `x + g, y + g ≥ 78.426`:
`gecombineerdeHeffingBox1 jaar2026 a false y g − gecombineerdeHeffingBox1 jaar2026 a false x g
= 49,50% · (y − x)` (art. 2.10 lid 1-2; Wfsv art. 8 lid 3). -/
theorem marginal_rate_2026_second_bracket_with_deduction (a : AowPositie) {g x y : Euro}
    (hx0 : 38883 < x) (hx : x ≤ 78426) (hy0 : 38883 < y) (hy : y ≤ 78426)
    (hxg : 78426 ≤ x + g) (hyg : 78426 ≤ y + g) :
    gecombineerdeHeffingBox1 jaar2026 a false y g - gecombineerdeHeffingBox1 jaar2026 a false x g
      = pct 49.50 * (y - x) := by
  rw [combined_2026_eq, combined_2026_eq, correction_2026_eq, correction_2026_eq,
    tax_2026_second_bracket hx0 hx, tax_2026_second_bracket hy0 hy,
    max_eq_right (by linarith : (0:ℚ) ≤ x + g - 78426),
    max_eq_right (by linarith : (0:ℚ) ≤ y + g - 78426),
    min_eq_left (by linarith : x + g - 78426 ≤ g), min_eq_left (by linarith : y + g - 78426 ≤ g),
    max_eq_right (by linarith : (0:ℚ) ≤ x), max_eq_right (by linarith : (0:ℚ) ≤ y),
    min_eq_right hx0.le, min_eq_right hy0.le]
  norm_num [pct]; ring

/-- FINDING (the research notes' first version): "with deductions g, income between 78.426 − g
and 78.426 is taxed at 49,50% per euro" is false; at 30.000 euro with 50.000 of deductions the
next euro costs 0,2004.
`¬ ∀ g x y, 0 < g → 78.426 − g < x < y < 78.426 → belastingBox1 tarief2026 y g −
belastingBox1 tarief2026 x g = 49,50% · (y − x)`; witness `g = 50.000`, `x = 30.000`,
`y = 30.001` (art. 2.10 lid 1-2). -/
theorem claim_top_rate_below_threshold_false :
    ¬ ∀ g x y : Euro, 0 < g → 78426 - g < x → x < y → y < 78426 →
      belastingBox1 tarief2026 y g - belastingBox1 tarief2026 x g = pct 49.50 * (y - x) := by
  intro h
  have := h 50000 30000 30001 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  revert this
  decide +kernel

/-- The witness in numbers: at 30.000 euro of income with 50.000 of deductions, one more euro of
income costs 0,2004 in tax.
`belastingBox1 tarief2026 30.001 50.000 − belastingBox1 tarief2026 30.000 50.000 = 0,2004`
(art. 2.10 lid 1-2). -/
theorem marginal_rate_2026_large_deduction_witness :
    belastingBox1 tarief2026 30001 50000 - belastingBox1 tarief2026 30000 50000 = 0.2004 := by
  decide +kernel

/-! ## 7. The premium is capped -/

/-- Above 38.883 the premium no longer grows: it is the premium percentage times 38.883.
For every `a` and `x ≥ 38.883`: `premieVolksverzekeringen jaar2026 a false x =
premiepercentage premies2026 a · 38.883` (Wfsv art. 8 lid 3, art. 10 lid 1). -/
theorem premium_2026_constant_above_cap (a : AowPositie) {x : Euro} (hx : 38883 ≤ x) :
    premieVolksverzekeringen jaar2026 a false x = premiepercentage premies2026 a * 38883 := by
  rw [premium_2026_eq, max_eq_right (by linarith), min_eq_right hx]

/-- Born before 1946, the premium stops growing at 41.123.
For every `a` and `x ≥ 41.123`: `premieVolksverzekeringen jaar2026 a true x =
premiepercentage premies2026 a · 41.123` (Wfsv art. 8 lid 3 second sentence). -/
theorem premium_2026_pre1946_constant_above_cap (a : AowPositie) {x : Euro} (hx : 41123 ≤ x) :
    premieVolksverzekeringen jaar2026 a true x = premiepercentage premies2026 a * 41123 := by
  rw [premium_2026_pre1946_eq, max_eq_right (by linarith), min_eq_right hx]

/-- The most a person insured all year pays in premium in 2026, by group: 10.751,1495 below the
AOW age, 3.791,0925 past it, 4.009,4925 born before 1946.
For every `x`: `premieVolksverzekeringen jaar2026 .onder false x ≤ 10.751,1495`,
`premieVolksverzekeringen jaar2026 .erboven false x ≤ 3.791,0925`, `premieVolksverzekeringen
jaar2026 .erboven true x ≤ 4.009,4925`; each is reached from the cap on
(`premium_2026_constant_above_cap`, `premium_2026_pre1946_constant_above_cap`; Wfsv art. 8
lid 3, art. 10, 11). -/
theorem premium_2026_maximum (x : Euro) :
    premieVolksverzekeringen jaar2026 .onder false x ≤ 10751.1495
    ∧ premieVolksverzekeringen jaar2026 .erboven false x ≤ 3791.0925
    ∧ premieVolksverzekeringen jaar2026 .erboven true x ≤ 4009.4925 := by
  have h1 : min (max 0 x) 38883 ≤ (38883 : ℚ) := min_le_right _ _
  have h2 : min (max 0 x) 41123 ≤ (41123 : ℚ) := min_le_right _ _
  rw [premium_2026_eq, premium_2026_eq, premium_2026_pre1946_eq, premiepercentage_2026_onder,
    premiepercentage_2026_erboven]
  norm_num [pct]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- No one insured all year pays more than 10.751,1495 of premium in 2026, whatever their age
position, provided the age facts fit together (born before 1946 means past the AOW age).
For every `a`, `b`, `x` with `leeftijdsgegevensGeldig b a`: `premieVolksverzekeringen jaar2026 a
b x ≤ 10.751,1495` (Wfsv art. 8 lid 3, art. 10, 11; Regeling Wfsv art. 2.6). Without the age
condition the bound fails: 27,65% of the 41.123 cap is 11.370,5095, a combination no real person
has. -/
theorem premium_2026_le_max (a : AowPositie) (b : Bool) (x : Euro)
    (h : leeftijdsgegevensGeldig b a) :
    premieVolksverzekeringen jaar2026 a b x ≤ 10751.1495 := by
  have hp : premiepercentage premies2026 a ≤ pct 27.65 := by
    cases a with
    | onder => decide +kernel
    | erboven => decide +kernel
    | bereiktInMaand m => clear h; revert m; decide +kernel
  cases b with
  | false =>
    rw [premium_2026_eq]
    have h1 : min (max 0 x) 38883 ≤ (38883 : ℚ) := min_le_right _ _
    have h0 : (0 : ℚ) ≤ min (max 0 x) 38883 := le_min (le_max_left _ _) (by norm_num)
    calc premiepercentage premies2026 a * min (max 0 x) 38883 ≤ pct 27.65 * 38883 :=
          mul_le_mul hp h1 h0 (by norm_num [pct])
      _ = 10751.1495 := by norm_num [pct]
  | true =>
    have ha : a = .erboven := h rfl
    subst ha
    rw [premium_2026_pre1946_eq, premiepercentage_2026_erboven]
    have h1 : min (max 0 x) 41123 ≤ (41123 : ℚ) := min_le_right _ _
    norm_num [pct]
    linarith

end NlTax.Theorems.Tarief
