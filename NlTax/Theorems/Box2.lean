import NlTax.Box2.AanmerkelijkBelang
import NlTax.Box3.Forfaitair
import NlTax.Box3.Tegenbewijs
import Mathlib.Topology.Instances.Rat

/-!
# Theorems: box 2 in 2026

What the box 2 rules of `NlTax.Box2` mean for someone with an aanmerkelijk belang, with the table of
2026: 24,5% up to € 68.843, and above it € 16.866 plus 31% of the rest. In a docstring `T x` is the
box 2 tax on a belastbaar inkomen of `x`.

In this file
1. The tax table: just above € 68.843 the tax drops by € 0,535, and what follows from that.
2. Partners: what a split of the income saves, and the cheapest split.
3. The 5% line between box 2 and box 3: one share across it, the dividend at which box 2 costs more,
   and growth from before the line was crossed.
4. Losses: when they expire, in which order they are used, and what the belastingkorting is worth.

Three numbers come back in the statements
* 107/200 is € 0,535, the drop. 24,5% of € 68.843 is € 16.866,535, but the table prints € 16.866.
* 107/62, about € 1,73, is 0,535 / 31%: with that much more income the drop is made up for.
* 107/13, about € 8,23, is 0,535 / 6,5%: with that much more income the tax is back at 24,5% of the
  whole income (31% minus 24,5% is 6,5%).

Left out
* Credits, the persoonsgebonden aftrek and the verzamelinkomen: every income here is the belastbaar
  inkomen of art. 2.12, and the tax is before credits.
* Box 3 comes up only in section 3, as the deemed return on overige bezittingen, without savings and
  debts. Only `vijftigste_aandeel` also looks at the actual return.
* Dividend tax and emigration.
* The table of 2027 (`NlTax.Box2.p2027`): 23,5% up to € 68.843, and above it € 16.178 plus 29% of
  the rest. The tax still drops just above the limit, but by € 0,105.

Open questions, answered as in `NlTax.Box2`
* Nil tax on an income of nil or less (`belastingAanmerkelijkBelang`).
* Losses of 2018 and earlier keep nine years (`termijnVoorwaarts`).
  `verlies_2018_overleeft_verlies_2019` and `volgorde_bepaalt_wat_vervalt` depend on it.
* The belastingkorting uses the percentage of the year of conversion (`belastingkortingVerlies`).
* Partners may choose any share, not only whole euros (art. 2.17 lid 2). The return form asks for
  whole euros; see `goedkoopste_verdeling_hele_euro`.
-/

namespace NlTax.Theorems.Box2

open NlTax NlTax.Box2 Topology Filter

/-! ## Helpers: closed forms of the 2026 table -/

/-- No tax on an income of nil or less. -/
lemma belasting_nihil {x : Euro} (h : x ≤ 0) : belastingAanmerkelijkBelang p2026 x = 0 := by
  simp [belastingAanmerkelijkBelang, h]

/-- 24,5% up to and including € 68.843. -/
lemma belasting_eerste_schijf {x : Euro} (h0 : 0 ≤ x) (h1 : x ≤ 68843) :
    belastingAanmerkelijkBelang p2026 x = pct 24.5 * x := by
  unfold belastingAanmerkelijkBelang
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- € 16.866 plus 31% above € 68.843. -/
lemma belasting_tweede_schijf {x : Euro} (h : 68843 < x) :
    belastingAanmerkelijkBelang p2026 x = 16866 + pct 31 * (x - 68843) := by
  unfold belastingAanmerkelijkBelang
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- The table in one line: 24,5% of the whole income, plus, above € 68.843, 6,5% of the excess minus
€ 0,535. -/
lemma belasting_lineair {x : Euro} (h0 : 0 ≤ x) :
    belastingAanmerkelijkBelang p2026 x =
      pct 24.5 * x + if 68843 < x then pct 6.5 * (x - 68843) - 107 / 200 else 0 := by
  split_ifs with h
  · rw [belasting_tweede_schijf h]; norm_num [pct]; ring
  · rw [belasting_eerste_schijf h0 (not_lt.mp h)]; ring

/-- The box 2 tax of two partners together, when one takes the share `a` of their joint income `J`
and the other the rest (art. 2.17 lid 2). Both are without aftrek and losses. -/
@[modelkeuze "hulpfunctie: box 2-belasting van beide partners samen, zonder aftrek en verliezen"]
def belastingPartners (a J : Euro) : Euro :=
  belastingAanmerkelijkBelang p2026 (toegerekendInkomen a J)
    + belastingAanmerkelijkBelang p2026 (toegerekendInkomen (1 - a) J)

/-- The partners' tax with the share written as an amount: `a · J` and `J − a · J`. -/
lemma belastingPartners_eq (a J : Euro) :
    belastingPartners a J = belastingAanmerkelijkBelang p2026 (a * J)
      + belastingAanmerkelijkBelang p2026 (J - a * J) := by
  unfold belastingPartners toegerekendInkomen
  rw [show (1 - a) * J = J - a * J by ring]

/-- The share `x / J` gives one partner exactly `x` and the other `J − x`. -/
lemma belastingPartners_deel (x J : Euro) (hJ : J ≠ 0) :
    belastingPartners (x / J) J = belastingAanmerkelijkBelang p2026 x
      + belastingAanmerkelijkBelang p2026 (J - x) := by
  rw [belastingPartners_eq, div_mul_cancel₀ x hJ]

/-- With the equal split the couple pays twice the tax on half. -/
lemma belastingPartners_gelijk (J : Euro) :
    belastingPartners aandeelZonderKeuze J = 2 * belastingAanmerkelijkBelang p2026 (J / 2) := by
  unfold belastingPartners toegerekendInkomen aandeelZonderKeuze
  rw [show (1 - 1 / 2 : ℚ) * J = J / 2 by ring, show (1 / 2 : ℚ) * J = J / 2 by ring]
  ring

/-- The box 3 forfait when all box 3 wealth `W` is overige bezittingen of at least the
heffingvrij vermogen: 6% of the part above € 59.357 (art. 5.2, 5.3 lid 3 f, 5.5). -/
lemma voordeel_alleen_overig {W : Euro} (hW : 59357 ≤ W) :
    Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst ⟨0, W, 0⟩ = pct 6 * (W - 59357) := by
  have hW0 : (0 : ℚ) < W := by linarith
  have hWne : W ≠ 0 := hW0.ne'
  simp only [Box3.voordeelUitSparenEnBeleggen, Box3.effectiefRendementspercentage,
    Box3.grondslagSparenEnBeleggen, Box3.rendement, Box3.rendementsgrondslag,
    Box3.schuldenInAanmerking, Box3.schuldendrempelVan, Box3.heffingvrijVermogenVan,
    voorZoverMeerDan, Box3.p2026Wettekst]
  rw [max_eq_left (by norm_num : (0 : ℚ) - 3800 ≤ 0)]
  rw [max_eq_right (by unfold pct; linarith), max_eq_right (by linarith)]
  simp only [mul_zero, sub_zero, zero_add]
  rw [mul_div_assoc, div_self hWne, mul_one]

/-- Losses whose term has passed are not used: nothing is set off and the list stays as it was. -/
lemma verrekenMetVerliezen_verlopen (jaar : ℕ) :
    ∀ (l : List Verlies) (ruimte : Euro), (∀ v ∈ l, v.jaar + termijnVoorwaarts v.jaar < jaar) →
      verrekenMetVerliezen jaar ruimte l = ([], l)
  | [], _, _ => rfl
  | v :: rest, ruimte, h => by
    have hc : ¬ jaar ≤ v.jaar + termijnVoorwaarts v.jaar := by have := h v (by simp); omega
    simp only [verrekenMetVerliezen, hc, ↓reduceIte]
    rw [verrekenMetVerliezen_verlopen jaar rest ruimte (fun w hw => h w (by simp [hw]))]

/-! ## 1. The tax table -/

/-- In the first bracket every extra euro of box 2 income costs exactly 24,5 cents.
For `0 ≤ x ≤ y ≤ 68.843`: `T y − T x = 24,5% · (y − x)` (art. 2.12, first row). -/
theorem marginaal_tarief_eerste_schijf {x y : Euro} (h0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 68843) :
    belastingAanmerkelijkBelang p2026 y - belastingAanmerkelijkBelang p2026 x =
      pct 24.5 * (y - x) := by
  rw [belasting_eerste_schijf (h0.trans hxy) hy, belasting_eerste_schijf h0 (hxy.trans hy)]
  ring

/-- Above € 68.843 every extra euro of box 2 income costs exactly 31 cents.
For `68.843 < x ≤ y`: `T y − T x = 31% · (y − x)` (art. 2.12, second row). -/
theorem marginaal_tarief_tweede_schijf {x y : Euro} (hx : 68843 < x) (hxy : x ≤ y) :
    belastingAanmerkelijkBelang p2026 y - belastingAanmerkelijkBelang p2026 x =
      pct 31 * (y - x) := by
  rw [belasting_tweede_schijf (hx.trans_le hxy), belasting_tweede_schijf hx]
  ring

/-- Just above € 68.843 the tax first drops by € 0,535 and then rises by 31 cents per euro.
For every `ε > 0`: `T(68.843 + ε) = T(68.843) − 0,535 + 31% · ε`. The table prints € 16.866 where
24,5% of € 68.843 is € 16.866,535 (art. 2.12). -/
theorem belasting_sprong_bij_grens {ε : Euro} (h : 0 < ε) :
    belastingAanmerkelijkBelang p2026 (68843 + ε) =
      belastingAanmerkelijkBelang p2026 68843 - 107 / 200 + pct 31 * ε := by
  rw [belasting_tweede_schijf (by linarith), belasting_eerste_schijf (by norm_num) le_rfl]
  norm_num [pct]

/-- More box 2 income does not always mean more tax: € 68.844 is taxed € 16.866,31, less than the
€ 16.866,535 on € 68.843 (art. 2.12). -/
theorem belasting_niet_monotoon : ¬ Monotone (belastingAanmerkelijkBelang p2026) := by
  intro h
  have := h (show (68843 : ℚ) ≤ 68844 by norm_num)
  revert this
  decide +kernel

/-- Within each bracket more box 2 income always costs more tax; only the step across € 68.843 is an
exception. `T` is strictly increasing from nil to € 68.843 and again above € 68.843, and it never
falls up to € 68.843 (art. 2.12). -/
theorem belasting_monotoon_per_schijf :
    MonotoneOn (belastingAanmerkelijkBelang p2026) (Set.Iic 68843) ∧
      StrictMonoOn (belastingAanmerkelijkBelang p2026) (Set.Icc 0 68843) ∧
      StrictMonoOn (belastingAanmerkelijkBelang p2026) (Set.Ioi 68843) := by
  refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩ <;>
    simp only [Set.mem_Iic, Set.mem_Icc, Set.mem_Ioi] at hx hy <;>
    simp only [belastingAanmerkelijkBelang, p2026, pct] <;> grind

/-- In whole euros the drop disappears: rounded down, as the return form allows, the box 2 tax never
falls when income rises. The € 16.866 of the table is 24,5% of € 68.843 rounded down. The rounding
is practice («U mag afronden in uw voordeel», toelichting C-biljet 2025), not law. -/
theorem belasting_hele_euro_monotoon :
    Monotone (fun x => heleEuroOmlaag (belastingAanmerkelijkBelang p2026 x)) := by
  intro x y hxy
  simp only [heleEuroOmlaag]
  rcases le_or_gt y 68843 with hy | hy
  · exact Int.floor_mono ((belasting_monotoon_per_schijf.1) (hxy.trans hy) hy hxy)
  · rcases le_or_gt x 68843 with hx | hx
    · have a : ⌊belastingAanmerkelijkBelang p2026 x⌋ < 16866 + 1 := by
        rw [Int.floor_lt]
        rcases le_or_gt x 0 with h0 | h0
        · rw [belasting_nihil h0]; norm_num
        · rw [belasting_eerste_schijf h0.le hx]; norm_num [pct]; linarith
      have b : (16866 : ℤ) ≤ ⌊belastingAanmerkelijkBelang p2026 y⌋ := by
        rw [Int.le_floor, belasting_tweede_schijf hy]; norm_num [pct]; linarith
      omega
    · exact Int.floor_mono ((belasting_monotoon_per_schijf.2.2).monotoneOn hx hy hxy)

/-! ### The drop in detail -/

/-- Up to about € 1,73 above € 68.843 the tax is lower than at € 68.843 itself.
For `ε > 0`: `T(68.843 + ε) < T(68.843)` exactly when `ε < 107/62`, which is 0,535 / 31%
(art. 2.12). -/
lemma belasting_lager_boven_grens_iff {ε : Euro} (h : 0 < ε) :
    belastingAanmerkelijkBelang p2026 (68843 + ε) < belastingAanmerkelijkBelang p2026 68843 ↔
      ε < 107 / 62 := by
  rw [belasting_sprong_bij_grens h]
  unfold pct
  constructor <;> intro <;> linarith

/-- Up to about € 8,23 above € 68.843 the tax is less than 24,5% of the whole income.
For `0 ≤ x`: `T x < 24,5% · x` exactly when `68.843 < x < 68.843 + 107/13`, and 107/13 is
0,535 / 6,5% (art. 2.12). -/
lemma belasting_onder_eerste_tarief_iff {x : Euro} (h0 : 0 ≤ x) :
    belastingAanmerkelijkBelang p2026 x < pct 24.5 * x ↔ 68843 < x ∧ x < 68843 + 107 / 13 := by
  rw [belasting_lineair h0]
  unfold pct
  grind

/-- A higher income can pay almost € 0,535 less than a lower one, and never more than that less.
For every `c < 0,535` there are `x ≤ y` with `T y + c < T x`; that `T x ≤ T y + 0,535` for all
`x ≤ y` is `NlTax.Box2.belasting_bijna_monotoon` (art. 2.12). -/
lemma belasting_bijna_monotoon_scherp {c : Euro} (hc : c < 107 / 200) :
    ∃ x y : Euro, x ≤ y ∧
      belastingAanmerkelijkBelang p2026 y + c < belastingAanmerkelijkBelang p2026 x := by
  rcases lt_or_ge c 0 with h | h
  · exact ⟨0, 0, le_rfl, by linarith⟩
  · refine ⟨68843, 68843 + (107 / 200 - c) / 2, by linarith, ?_⟩
    rw [belasting_sprong_bij_grens (by linarith)]
    norm_num [pct]
    linarith

/-- The tax jumps at € 68.843 and nowhere else: `T` is continuous at every other income (art.
2.12). -/
lemma belasting_continu_iff (x : Euro) :
    ContinuousAt (belastingAanmerkelijkBelang p2026) x ↔ x ≠ 68843 := by
  constructor
  · rintro hc rfl
    have h1 : Tendsto (belastingAanmerkelijkBelang p2026) (𝓝[>] (68843 : ℚ))
        (𝓝 (belastingAanmerkelijkBelang p2026 68843)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    have hL : Continuous (fun y : ℚ => 16866 + pct 31 * (y - 68843)) := by fun_prop
    have h2 : Tendsto (belastingAanmerkelijkBelang p2026) (𝓝[>] (68843 : ℚ))
        (𝓝 (16866 + pct 31 * (68843 - 68843))) := by
      refine (hL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [belasting_tweede_schijf hy]
    have := tendsto_nhds_unique h1 h2
    rw [belasting_eerste_schijf (by norm_num) le_rfl] at this
    norm_num [pct] at this
  · intro hx
    rcases lt_or_gt_of_ne hx with h | h
    · have hL : Continuous (fun y : ℚ => max 0 (pct 24.5 * y)) := by fun_prop
      refine hL.continuousAt.congr ?_
      filter_upwards [eventually_lt_nhds h] with y hy
      rcases le_or_gt y 0 with h0 | h0
      · rw [belasting_nihil h0]; unfold pct; exact max_eq_left (by linarith)
      · rw [belasting_eerste_schijf h0.le hy.le]; unfold pct; exact max_eq_right (by linarith)
    · have hL : Continuous (fun y : ℚ => 16866 + pct 31 * (y - 68843)) := by fun_prop
      refine hL.continuousAt.congr ?_
      filter_upwards [eventually_gt_nhds h] with y hy
      rw [belasting_tweede_schijf hy]

/-- The tax on a positive income lies between 24,5% of it minus € 0,535 and 31% of it.
For `0 < x`: `24,5% · x − 0,535 ≤ T x < 31% · x` (art. 2.12). -/
lemma belasting_tussen {x : Euro} (h : 0 < x) :
    pct 24.5 * x - 107 / 200 ≤ belastingAanmerkelijkBelang p2026 x ∧
      belastingAanmerkelijkBelang p2026 x < pct 31 * x := by
  rw [belasting_lineair h.le]
  split_ifs with h1 <;> constructor <;> norm_num [pct] <;> linarith

/-! ## 2. Partners (art. 2.17) -/

/-- What a couple saves by splitting their box 2 income equally, compared with one partner taking
all of it: nothing up to € 68.843, then a growing amount, and € 4.475,33 above € 137.686. Just above
€ 68.843 the equal split costs up to almost € 0,535 more. For `J ≥ 0`: `T J − 2 · T(J/2)` is 0 for
`J ≤ 68.843`, `6,5% · (J − 68.843) − 0,535` up to `2 · 68.843`, and `4.475,33 = 6,5% · 68.843 +
0,535` above (art. 2.12, 2.17 lid 2, 3, 5 b). -/
theorem besparing_gelijke_verdeling {J : Euro} (hJ : 0 ≤ J) :
    belastingAanmerkelijkBelang p2026 J - belastingPartners aandeelZonderKeuze J =
      if J ≤ 68843 then 0
      else if J ≤ 2 * 68843 then pct 6.5 * (J - 68843) - 107 / 200
      else 447533 / 100 := by
  rw [belastingPartners_gelijk, belasting_lineair hJ, belasting_lineair (by linarith)]
  split_ifs <;> norm_num [pct] at * <;> linarith

/-- With the equal split a couple's tax drops by € 1,07 when their joint income passes € 137.686,
because both halves pass € 68.843 at once.
For `ε > 0`: `2 · T(68.843 + ε/2) = 2 · T(68.843) − 1,07 + 31% · ε` (art. 2.12, 2.17 lid 3). -/
theorem gelijke_verdeling_sprong {ε : Euro} (h : 0 < ε) :
    belastingPartners aandeelZonderKeuze (2 * 68843 + ε) =
      belastingPartners aandeelZonderKeuze (2 * 68843) - 107 / 100 + pct 31 * ε := by
  rw [belastingPartners_gelijk, belastingPartners_gelijk,
    belasting_tweede_schijf (by linarith), belasting_eerste_schijf (by norm_num) (by norm_num)]
  norm_num [pct]
  ring

/-- Splitting the joint box 2 income never saves a couple more than € 4.475,33, compared with one
partner taking all of it.
For `0 ≤ a ≤ 1` and `J ≥ 0`: `T J − (T(a · J) + T((1 − a) · J)) ≤ 4.475,33`
(art. 2.12, 2.17 lid 2). -/
theorem partnerbesparing_hoogstens {a J : Euro} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hJ : 0 ≤ J) :
    belastingAanmerkelijkBelang p2026 J - belastingPartners a J ≤ 447533 / 100 := by
  rw [belastingPartners_eq]
  have hx0 : 0 ≤ a * J := mul_nonneg ha0 hJ
  have hxJ : a * J ≤ J := by nlinarith
  generalize a * J = x at *
  rw [belasting_lineair hJ, belasting_lineair hx0, belasting_lineair (by linarith)]
  split_ifs <;> norm_num [pct] at * <;> linarith

/-- With a joint income above € 137.686 the cheapest splits are those that give each partner more
than € 68.843. They save € 4.475,33, compared with one partner taking all. For `J > 137.686` and `0
≤ a ≤ 1`: `T J − 4.475,33 ≤ T(a · J) + T((1 − a) · J)`, with equality exactly when both parts exceed
€ 68.843 (art. 2.12, 2.17 lid 2). -/
theorem goedkoopste_verdeling_boven_dubbele_grens {a J : Euro} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hJ : 2 * 68843 < J) :
    belastingAanmerkelijkBelang p2026 J - 447533 / 100 ≤ belastingPartners a J ∧
      (belastingPartners a J = belastingAanmerkelijkBelang p2026 J - 447533 / 100 ↔
        68843 < toegerekendInkomen a J ∧ 68843 < toegerekendInkomen (1 - a) J) := by
  unfold toegerekendInkomen
  rw [show (1 - a) * J = J - a * J by ring, belastingPartners_eq]
  have hx0 : 0 ≤ a * J := mul_nonneg ha0 (by linarith)
  have hxJ : a * J ≤ J := by nlinarith
  generalize a * J = x at *
  rw [belasting_lineair (by linarith), belasting_lineair hx0, belasting_lineair (by linarith)]
  unfold pct
  grind

/-- For a joint income above € 68.843 and up to € 137.686, every split costs more than 24,5% of it
minus € 0,535, but some split comes as close to that as you like.
For `68.843 < J ≤ 137.686`: `24,5% · J − 0,535 < T(a · J) + T((1 − a) · J)` for every
`0 ≤ a ≤ 1`, and for every `ε > 0` some `a` costs less than `24,5% · J − 0,535 + ε`
(art. 2.12, 2.17 lid 2). -/
lemma verdeling_infimum {J : Euro} (h1 : 68843 < J) (h2 : J ≤ 2 * 68843) :
    (∀ a, 0 ≤ a → a ≤ 1 → pct 24.5 * J - 107 / 200 < belastingPartners a J) ∧
      ∀ ε > 0, ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ belastingPartners a J < pct 24.5 * J - 107 / 200 + ε := by
  have hJ0 : (0 : ℚ) < J := by linarith
  constructor
  · intro a ha0 ha1
    rw [belastingPartners_eq]
    have hx0 : 0 ≤ a * J := mul_nonneg ha0 hJ0.le
    have hxJ : a * J ≤ J := by nlinarith
    generalize a * J = x at *
    rw [belasting_lineair hx0, belasting_lineair (by linarith)]
    split_ifs <;> norm_num [pct] at * <;> linarith
  · intro ε hε
    have hd0 : 0 < min (J - 68843) (ε / 2) := lt_min (by linarith) (by linarith)
    have hd1 := min_le_left (J - 68843) (ε / 2)
    have hd2 := min_le_right (J - 68843) (ε / 2)
    generalize min (J - 68843) (ε / 2) = d at *
    refine ⟨(68843 + d) / J, div_nonneg (by linarith) hJ0.le, (div_le_one hJ0).mpr (by linarith),
      ?_⟩
    rw [belastingPartners_deel _ _ hJ0.ne', belasting_tweede_schijf (by linarith),
      belasting_eerste_schijf (by linarith) (by linarith)]
    unfold pct
    linarith

/-- With a joint income above € 68.843 and up to € 137.686, partners have no cheapest split: for
every split there is another one that costs less. The tax comes as close as you like to 24,5% of the
joint income minus € 0,535, but never reaches it. This is for exact shares, which the law allows
(«onderlinge verhouding»); in whole euros a cheapest split exists
(`goedkoopste_verdeling_hele_euro`) (art. 2.12, 2.17 lid 2). -/
theorem geen_goedkoopste_verdeling {J : Euro} (h1 : 68843 < J) (h2 : J ≤ 2 * 68843) :
    ¬ ∃ a, 0 ≤ a ∧ a ≤ 1 ∧
      ∀ b, 0 ≤ b → b ≤ 1 → belastingPartners a J ≤ belastingPartners b J := by
  rintro ⟨a, ha0, ha1, ha⟩
  obtain ⟨hlo, happ⟩ := verdeling_infimum h1 h2
  obtain ⟨b, hb0, hb1, hb⟩ :=
    happ (belastingPartners a J - (pct 24.5 * J - 107 / 200)) (by linarith [hlo a ha0 ha1])
  linarith [ha b hb0 hb1]

/-- In whole euros, as the return form asks, the cheapest split of a joint income from € 68.844 to
€ 137.686 is to give one partner exactly € 68.844, one euro above the bracket limit, and the other
the rest. That costs 24,5% of the joint income minus € 0,47.
For whole euros `68.844 ≤ J ≤ 137.686` and `0 ≤ x ≤ J`: `T 68.844 + T(J − 68.844) =
24,5% · J − 0,47 ≤ T x + T(J − x)` (art. 2.12, 2.17 lid 2; the tax itself exact). -/
theorem goedkoopste_verdeling_hele_euro {J x : ℤ} (hJ1 : 68844 ≤ J) (hJ2 : J ≤ 2 * 68843)
    (hx0 : 0 ≤ x) (hxJ : x ≤ J) :
    belastingAanmerkelijkBelang p2026 68844
          + belastingAanmerkelijkBelang p2026 ((J : ℚ) - 68844) =
        pct 24.5 * J - 47 / 100 ∧
      belastingAanmerkelijkBelang p2026 68844
          + belastingAanmerkelijkBelang p2026 ((J : ℚ) - 68844) ≤
        belastingAanmerkelijkBelang p2026 x + belastingAanmerkelijkBelang p2026 ((J : ℚ) - x) := by
  have hJ1' : (68844 : ℚ) ≤ J := by exact_mod_cast hJ1
  have hJ2' : (J : ℚ) ≤ 2 * 68843 := by exact_mod_cast hJ2
  have hx0' : (0 : ℚ) ≤ x := by exact_mod_cast hx0
  have hxJ' : (x : ℚ) ≤ J := by exact_mod_cast hxJ
  -- whole euros: a share is at or below the limit, or at least one euro above it
  have hx : (x : ℚ) ≤ 68843 ∨ 68844 ≤ (x : ℚ) := by
    exact_mod_cast (by omega : x ≤ 68843 ∨ 68844 ≤ x)
  have hy : (J : ℚ) - x ≤ 68843 ∨ 68844 ≤ (J : ℚ) - x := by
    exact_mod_cast (by omega : J - x ≤ 68843 ∨ 68844 ≤ J - x)
  rw [belasting_tweede_schijf (by norm_num),
    belasting_eerste_schijf (x := (J : ℚ) - 68844) (by linarith) (by linarith)]
  refine ⟨by norm_num [pct]; ring, ?_⟩
  rw [belasting_lineair hx0', belasting_lineair (x := (J : ℚ) - x) (by linarith)]
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    split_ifs <;> norm_num [pct] at * <;> linarith

/-- Partners never need to pay more box 2 tax than two singles: each can take his own income.
For `u, v ≥ 0` there is `0 ≤ a ≤ 1` with `T(a · (u + v)) + T((1 − a) · (u + v)) = T u + T v`
(art. 2.17 lid 2: «in de onderlinge verhouding die zij daarvoor ieder jaar [...] kiezen»). -/
theorem partners_als_alleenstaanden {u v : Euro} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ belastingPartners a (u + v) =
      belastingAanmerkelijkBelang p2026 u + belastingAanmerkelijkBelang p2026 v := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h | h
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    subst hu0 hv0
    exact ⟨0, le_rfl, zero_le_one, by simp [belastingPartners, toegerekendInkomen]⟩
  · refine ⟨u / (u + v), div_nonneg hu h.le, (div_le_one h).mpr (by linarith), ?_⟩
    rw [belastingPartners_deel _ _ h.ne']
    simp

/-- A couple can pay less box 2 tax than two singles exactly when their joint income is above
€ 68.843 and at least one of them has € 68.843 or less. When both have € 68.843 or less, the saving
is less than € 0,535 and comes only from the drop in the table.
For `u, v ≥ 0`: some split `0 ≤ a ≤ 1` has `T(a · (u + v)) + T((1 − a) · (u + v)) < T u + T v`
exactly when `68.843 < u + v` and (`u ≤ 68.843` or `v ≤ 68.843`) (art. 2.12, 2.17 lid 2). -/
theorem partners_goedkoper_iff {u v : Euro} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∃ a, 0 ≤ a ∧ a ≤ 1 ∧ belastingPartners a (u + v) <
        belastingAanmerkelijkBelang p2026 u + belastingAanmerkelijkBelang p2026 v) ↔
      68843 < u + v ∧ (u ≤ 68843 ∨ v ≤ 68843) := by
  constructor
  · rintro ⟨a, ha0, ha1, h⟩
    rw [belastingPartners_eq] at h
    have hx0 : 0 ≤ a * (u + v) := mul_nonneg ha0 (by linarith)
    have hxJ : a * (u + v) ≤ u + v := by nlinarith
    generalize a * (u + v) = x at *
    rw [belasting_lineair hx0, belasting_lineair (by linarith), belasting_lineair hu,
      belasting_lineair hv] at h
    unfold pct at h
    grind
  · rintro ⟨hJ, h⟩
    have hJ0 : (0 : ℚ) < u + v := by linarith
    have key : ∀ x, 0 ≤ x → x ≤ u + v →
        belastingAanmerkelijkBelang p2026 x + belastingAanmerkelijkBelang p2026 (u + v - x) <
          belastingAanmerkelijkBelang p2026 u + belastingAanmerkelijkBelang p2026 v →
        ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ belastingPartners a (u + v) <
          belastingAanmerkelijkBelang p2026 u + belastingAanmerkelijkBelang p2026 v :=
      fun x hx0 hx1 hlt => ⟨x / (u + v), div_nonneg hx0 hJ0.le, (div_le_one hJ0).mpr hx1,
        by rw [belastingPartners_deel _ _ hJ0.ne']; exact hlt⟩
    rcases le_or_gt u 68843 with hu' | hu' <;> rcases le_or_gt v 68843 with hv' | hv'
    · -- both at or below the limit: give one partner just over € 68.843
      have hd0 : 0 < min (u + v - 68843) 1 := lt_min (by linarith) one_pos
      have hd1 := min_le_left (u + v - 68843) 1
      have hd2 := min_le_right (u + v - 68843) 1
      generalize min (u + v - 68843) 1 = d at *
      refine key (68843 + d) (by linarith) (by linarith) ?_
      rw [belasting_tweede_schijf (by linarith), belasting_eerste_schijf (by linarith)
        (by linarith), belasting_eerste_schijf hu hu', belasting_eerste_schijf hv hv']
      unfold pct
      linarith
    · -- `v` above: move half of `v`'s excess to `u`
      refine key (u + (v - 68843) / 2) (by linarith) (by linarith) ?_
      rw [belasting_lineair (by linarith), belasting_lineair (by linarith), belasting_lineair hu,
        belasting_lineair hv]
      split_ifs <;> norm_num [pct] at * <;> linarith
    · -- `u` above: move half of `u`'s excess to `v`
      refine key ((u + 68843) / 2) (by linarith) (by linarith) ?_
      rw [belasting_lineair (by linarith), belasting_lineair (by linarith), belasting_lineair hu,
        belasting_lineair hv]
      split_ifs <;> norm_num [pct] at * <;> linarith
    · exfalso
      rcases h with h | h <;> linarith

/-- The equal split, which applies when partners choose none, can cost a couple a little more than
two singles pay, by less than € 0,535. With incomes of € 68.844 and nil it is € 0,47.
For `0 ≤ v ≤ u`: `T u + T v < 2 · T((u + v)/2)` exactly when `68.843 < u < 68.843 + 107/13` and
`u + v ≤ 137.686`; 107/13 is 0,535 / 6,5%, about 8,23 (art. 2.12, 2.17 lid 3). -/
theorem gelijke_verdeling_duurder_iff {u v : Euro} (hv : 0 ≤ v) (hvu : v ≤ u) :
    belastingAanmerkelijkBelang p2026 u + belastingAanmerkelijkBelang p2026 v <
        belastingPartners aandeelZonderKeuze (u + v) ↔
      68843 < u ∧ u < 68843 + 107 / 13 ∧ u + v ≤ 2 * 68843 := by
  rw [belastingPartners_gelijk, belasting_lineair (hv.trans hvu), belasting_lineair hv,
    belasting_lineair (by linarith)]
  unfold pct
  grind

/-- Two people with box 2 incomes of € 68.844 and nil pay € 16.866,31 together as singles, and
€ 16.866,78 as partners with the equal split (art. 2.12, 2.17 lid 3). -/
theorem gelijke_verdeling_duurder_voorbeeld :
    belastingAanmerkelijkBelang p2026 68844 + belastingAanmerkelijkBelang p2026 0 = 16866.31 ∧
      belastingPartners aandeelZonderKeuze (68844 + 0) = 16866.78 := by
  decide +kernel

/-! ## 3. The 5% line between box 2 and box 3 -/

/-- One share more can move the whole holding from box 3 to box 2, and cost € 390,31 more tax in the
year. The example: a company has 1.000 shares, each worth € 2.000 on 1 January 2026 and paying € 100
dividend in 2026, with no change in value. The holder has nothing else, and no partner or relative
with an aanmerkelijk belang in it. With 49 shares (4,9%) the holding is box 3 and costs € 834,6888:
36% of the deemed return of € 2.318,58, because the actual return of € 4.900 is higher. With 50
shares (5%) it is box 2, and the € 5.000 dividend costs € 1.225.
Art. 4.6 a, 2.14 lid 2, 2.12, 5.2, 5.25, 2.13; box 3 with `Box3.p2026Wettekst` (only the 6%,
€ 59.357 and 36% matter here). -/
theorem vijftigste_aandeel :
    behoortTotAanmerkelijkBelang [{ aandelen := 50, geplaatst := 1000 }] false false ∧
      ¬ behoortTotAanmerkelijkBelang [{ aandelen := 49, geplaatst := 1000 }] false false ∧
      Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst ⟨0, 49 * 2000, 0⟩ = 2318.58 ∧
      Box3.belastingBox3 Box3.p2026Wettekst
          (Box3.belastbaarInkomenSparenEnBeleggen
            (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst ⟨0, 49 * 2000, 0⟩)
            (some (49 * 100)) 0) = 834.6888 ∧
      belastingAanmerkelijkBelang p2026 (50 * 100) = 1225 ∧
      belastingAanmerkelijkBelang p2026 (50 * 100) -
          Box3.belastingBox3 Box3.p2026Wettekst
            (Box3.belastbaarInkomenSparenEnBeleggen
              (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst ⟨0, 49 * 2000, 0⟩)
              (some (49 * 100)) 0) = 390.3112 := by
  refine ⟨(vijf_procent_grens 50 1000 0 (by norm_num)).mpr (by norm_num [pct]),
    fun h => absurd ((vijf_procent_grens 49 1000 0 (by norm_num)).mp h) (by norm_num [pct]), ?_⟩
  decide +kernel

/-- Above the heffingvrij vermogen every extra euro of investments in box 3 costs 2,16 cents of tax
a year, whatever it earns. Only the tegenbewijsregeling can lower that, when the actual return on
all box 3 wealth is below the deemed one. For `O ≥ 59.357` and `S ≥ 0` (no bank balances, no debts):
box 3 tax on `O + S` minus box 3 tax on `O` is `2,16% · S` = 36% · 6% · S (art. 2.13, 5.2, 5.5; the
tegenbewijsregeling of art. 5.25 is not applied). -/
theorem box3_kost_van_beleggingen {O S : Euro} (hO : 59357 ≤ O) (hS : 0 ≤ S) :
    Box3.belastingBox3 Box3.p2026Wettekst
        (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst ⟨0, O + S, 0⟩) -
      Box3.belastingBox3 Box3.p2026Wettekst
        (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst ⟨0, O, 0⟩) = pct 2.16 * S := by
  rw [voordeel_alleen_overig (by linarith), voordeel_alleen_overig hO]
  simp only [Box3.belastingBox3, Box3.p2026Wettekst, pct]
  ring

/-- A holding that pays a dividend of more than about 8,82% of its value costs more tax that year in
box 2 than on the deemed return of box 3. Below that box 2 is cheaper; it taxes growth in value only
at a sale.
For a holding worth `S ≥ 0` paying dividend `0 ≤ D ≤ 68.843`, held by someone whose other box 3
wealth is overige bezittingen `O ≥ 59.357` and who has no other box 2 income:
`T D + box3(O) − box3(O + S) = 24,5% · D − 2,16% · S`, so box 2 costs more exactly when
`D > 108/1225 · S` (art. 2.12, 2.13, 2.14 lid 2, 5.2; the box 3 forfait without art. 5.25). -/
theorem box2_of_box3_dividendgrens {D S O : Euro} (hD0 : 0 ≤ D) (hD : D ≤ 68843) (hS : 0 ≤ S)
    (hO : 59357 ≤ O) :
    belastingAanmerkelijkBelang p2026 D +
          Box3.belastingBox3 Box3.p2026Wettekst
            (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst ⟨0, O, 0⟩) -
        Box3.belastingBox3 Box3.p2026Wettekst
          (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst ⟨0, O + S, 0⟩) =
        pct 24.5 * D - pct 2.16 * S ∧
      (Box3.belastingBox3 Box3.p2026Wettekst
          (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst ⟨0, O + S, 0⟩) <
        belastingAanmerkelijkBelang p2026 D +
          Box3.belastingBox3 Box3.p2026Wettekst
            (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst ⟨0, O, 0⟩) ↔
        108 / 1225 * S < D) := by
  have h3 := box3_kost_van_beleggingen hO hS
  rw [belasting_eerste_schijf hD0 hD]
  constructor
  · linarith
  · unfold pct at h3 ⊢
    constructor <;> intro h <;> linarith

/-- Growth from before a holding reached 5% is not taxed in box 2: the shares enter box 2 at their
market value on that day.
For a lot `k` of shares that becomes box 2 when worth `waarde` and is later sold for
`verkoopprijs` (no costs): the gain is `verkoopprijs − waarde`, whatever was paid for it
(art. 4.23, 4.19 lid 1, 4.21 lid 2). -/
theorem groei_voor_aanmerkelijk_belang_onbelast (k : Pakket) (waarde verkoopprijs : Euro)
    (h : k.aantal ≠ 0) :
    vervreemdingsvoordeel verkoopprijs
        ((k.naarAanmerkelijkBelang waarde).verkrijgingsprijsVan k.aantal) =
      verkoopprijs - waarde := by
  simp [vervreemdingsvoordeel, Pakket.verkrijgingsprijsVan, Pakket.naarAanmerkelijkBelang, h]

/-! ## 4. Losses (afdeling 4.10) -/

/-- A loss whose term has passed no longer lowers the income of any year.
If every loss `v` held has `v.jaar + termijnVoorwaarts v.jaar` before the year, then for income
`≥ 0` nothing is set off and the belastbaar inkomen is the whole income (art. 4.49 lid 1, 4.1).
The losses stay on the list, where only the belastingkorting of art. 4.53 can still use them. -/
theorem verlopen_verlies_vervalt (s : Verliesstand) {inkomen : Euro} (h0 : 0 ≤ inkomen)
    (h : ∀ v ∈ s.verliezen, v.jaar + termijnVoorwaarts v.jaar < s.jaar + 1) :
    (verrekenJaar s inkomen).verrekend = 0 ∧
      (verrekenJaar s inkomen).stand.verliezen = s.verliezen ∧
      belastbaarInkomen inkomen (verrekenJaar s inkomen).verrekend = inkomen := by
  have := verrekenMetVerliezen_verlopen (s.jaar + 1) s.verliezen inkomen h
  simp [verrekenJaar, h0, this, Jaarverrekening.verrekend, som, belastbaarInkomen]

/-- A box 2 loss of 2019 can no longer lower the income of 2026; one of 2020 still can.
With 2026 income of € 10.000 and an unused loss of € 10.000: from 2019 (term ended 2025) the
2026 tax is € 2.450, from 2020 (term ends 2026) it is nil (art. 4.49 lid 1, 4.1, 2.12). -/
theorem verlies_2019_vervallen_2020_niet :
    belastingAanmerkelijkBelang p2026
        (belastbaarInkomen 10000 (verrekenJaar ⟨2025, 0, [⟨2019, 10000⟩]⟩ 10000).verrekend) =
      2450 ∧
    belastingAanmerkelijkBelang p2026
        (belastbaarInkomen 10000 (verrekenJaar ⟨2025, 0, [⟨2020, 10000⟩]⟩ 10000).verrekend) =
      0 := by
  decide +kernel

/-- An older loss can outlive a younger one: a loss of 2018 can be used until 2027, one of 2019 only
until 2025. In 2027 a loss of 2018 still takes € 10.000 off the income; in 2026 one of 2019 takes
off nothing. Losses of 2018 and earlier keep nine years, later ones six. The nine years rest on the
memorie van toelichting (Kamerstuk 35 026, nr. 3), a model choice explained at `termijnVoorwaarts`
(art. 4.49 lid 1). -/
theorem verlies_2018_overleeft_verlies_2019 :
    2018 + termijnVoorwaarts 2018 = 2027 ∧ 2019 + termijnVoorwaarts 2019 = 2025 ∧
      (verrekenJaar ⟨2026, 0, [⟨2018, 10000⟩]⟩ 10000).verrekend = 10000 ∧
      (verrekenJaar ⟨2025, 0, [⟨2019, 10000⟩]⟩ 10000).verrekend = 0 := by
  decide +kernel

/-- The order in which losses are used decides whether one expires. Take losses of € 10.000 from
2017 and from 2019, and an income of € 10.000 in 2025 and in 2026. The law uses the loss of 2019
first (Belastingplan 2019 art. XXXVI), and then both are used. Oldest first, the loss of 2019 would
expire after 2025 and 2026 would cost € 2.450 (art. 4.49 lid 1 and 3, 2.12). The loss of 2017
reaches 2026 only with the nine years of `termijnVoorwaarts`, a model choice. -/
theorem volgorde_bepaalt_wat_vervalt :
    voegVerliesToe ⟨2019, 10000⟩ [⟨2017, 10000⟩] = [⟨2019, 10000⟩, ⟨2017, 10000⟩] ∧
      (verrekenJaren ⟨2024, 0, [⟨2019, 10000⟩, ⟨2017, 10000⟩]⟩ [10000, 10000]).map
          Jaarverrekening.verrekend = [10000, 10000] ∧
      (verrekenJaren ⟨2024, 0, [⟨2017, 10000⟩, ⟨2019, 10000⟩]⟩ [10000, 10000]).map
          Jaarverrekening.verrekend = [10000, 0] ∧
      belastingAanmerkelijkBelang p2026 (belastbaarInkomen 10000
          (verrekenJaar (verrekenJaar ⟨2024, 0, [⟨2017, 10000⟩, ⟨2019, 10000⟩]⟩ 10000).stand
            10000).verrekend) = 2450 := by
  decide +kernel

/-- A loss goes back one year only: it can lower the income of the year just before, as far as that
is not yet used up, and no income of earlier years. For income `x₁ ≥ 0` in one year and a loss `x₂ <
0` the next: the carry-back is `min (−x₂) (x₁ − losses set off in that year)` (art. 4.49 lid 1,
4.1). -/
theorem verlies_een_jaar_terug (s : Verliesstand) {x₁ x₂ : Euro} (h1 : 0 ≤ x₁) (h2 : x₂ < 0) :
    (verrekenJaar (verrekenJaar s x₁).stand x₂).achterwaarts =
      min (-x₂) (belastbaarInkomen x₁ (verrekenJaar s x₁).verrekend) := by
  simp [verrekenJaar, h1, not_le.mpr h2, belastbaarInkomen, Jaarverrekening.verrekend]

/-- A loss in the year after another loss year cannot go back at all.
For `x₁ < 0` and `x₂ < 0` in two consecutive years: the carry-back of the second is nil
(art. 4.49 lid 1). -/
theorem tweede_verliesjaar_niet_terug (s : Verliesstand) {x₁ x₂ : Euro} (h1 : x₁ < 0)
    (h2 : x₂ < 0) :
    (verrekenJaar (verrekenJaar s x₁).stand x₂).achterwaarts = 0 := by
  simp only [verrekenJaar, not_le.mpr h1, not_le.mpr h2, ↓reduceIte]
  exact min_eq_right (by linarith)

/-- Someone who converts a leftover loss into the belastingkorting more than nine years after the
loss gets nothing for it. The last year of use is at most loss year + 9, and it falls before the
year of conversion exactly when the conversion is later than loss year + 9 (art. 4.53 lid 4). -/
theorem belastingkorting_termijn (omzettingsjaar verliesjaar : ℕ) :
    laatsteJaarBelastingkorting omzettingsjaar verliesjaar ≤ verliesjaar + 9 ∧
      (laatsteJaarBelastingkorting omzettingsjaar verliesjaar < omzettingsjaar ↔
        verliesjaar + 9 < omzettingsjaar) := by
  unfold laatsteJaarBelastingkorting
  omega

/-- A loss is worth more against a high box 2 income than as a belastingkorting: it saves 31% of the
loss when the income stays above € 68.843, and the belastingkorting of 2026 is 24,5% of it, the same
as against income up to € 68.843.
For a loss `L ≥ 0` and income `x` with `x − L > 68.843`: `T x − T(x − L) = 31% · L`, and the
belastingkorting is `24,5% · L` (art. 2.12, 4.49, 4.53 lid 2; first bracket:
`marginaal_tarief_eerste_schijf`). The korting reduces only box 1 tax (art. 2.11a), so it is worth
less when that tax is too small in the years of art. 4.53 lid 4. -/
theorem verrekening_tegenover_belastingkorting {x L : Euro} (hL : 0 ≤ L) (h : 68843 < x - L) :
    belastingAanmerkelijkBelang p2026 x - belastingAanmerkelijkBelang p2026 (x - L) =
        pct 31 * L ∧
      belastingkortingVerlies p2026 L = pct 24.5 * L := by
  refine ⟨?_, rfl⟩
  rw [marginaal_tarief_tweede_schijf h (by linarith)]
  ring

end NlTax.Theorems.Box2
