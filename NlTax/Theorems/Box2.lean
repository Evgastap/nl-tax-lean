import NlTax.Box2.AanmerkelijkBelang
import NlTax.Box3.Forfaitair
import NlTax.Box3.Tegenbewijs
import Mathlib.Topology.Instances.Rat

/-!
# Theorems: box 2 in 2026

Results about `NlTax.Box2` (Wet IB 2001 art. 2.12, 2.14, 2.17, 4.6, 4.23, 4.49, 4.53) with the
2026 table (`p2026`: 24,5% up to € 68.843, then € 16.866 plus 31% of the excess). `T x` in a
docstring is the box 2 tax `belastingAanmerkelijkBelang p2026 x`.

In this file
1. The tariff: the marginal rate per bracket, where the tax is continuous and monotone, the drop
   of € 0,535 at € 68.843 and how far it reaches, the average rate.
2. Partners: what the equal split saves, the best split, when a couple pays less than two
   singles. That the equal split keeps income up to € 137.686 at 24,5% is
   `NlTax.Box2.gelijke_verdeling_dubbele_eerste_schijf`.
3. The 5% line between box 2 and box 3: one share across it, the dividend yield at which box 2
   costs more, and the step-up of art. 4.23.
4. Losses: a loss past its term is gone, the order of art. XXXVI, one year back, the window of
   the belastingkorting, and what a loss is worth set off against income or as a credit.

Left out
* Credits, the verzamelinkomen and the persoonsgebonden aftrek: every partner and box 2 amount
  here is the belastbaar inkomen of art. 2.12 (no aftrek, no other losses), and the tax is before
  credits.
* Box 3 appears only in section 3, as the forfait of art. 5.2 on overige bezittingen (no bank
  balances, no debts), so the bank and debt percentages, the only unsettled 2026 box 3 figures,
  play no role. Only `vijftigste_aandeel` also checks the tegenbewijsregeling (art. 5.25).
* Dividend tax (a voorheffing), the 2027 table (not yet in the Staatsblad), emigration.

Open legal questions (choices of `NlTax.Box2`, used here as they are)
* Nil tax on a belastbaar inkomen of nil or less (`belastingAanmerkelijkBelang`).
* Loss set-off stops at nil; losses of 2018 and earlier keep nine years (`termijnVoorwaarts`).
  `verlies_2018_overleeft_verlies_2019` and `volgorde_bepaalt_wat_vervalt` depend on the nine years.
* The percentage of the belastingkorting is that of the year of conversion.
* Partner shares are exact amounts (any ratio, art. 2.17 lid 2). The return form asks for whole
  euros; `goedkoopste_verdeling_hele_euro` gives the cheapest split then.

Findings (claims that are false, each proved false below)
* "More box 2 income always means more tax": false just above € 68.843
  (`belasting_niet_monotoon`).
* "Box 2 tax is continuous": false exactly at € 68.843, where it drops by € 0,535
  (`belasting_continu_iff`).
* "Box 2 tax is never below 24,5% of the income": false for income in
  (68.843, 68.843 + 107/13), about € 8,23 wide (`belasting_onder_eerste_tarief_iff`).
* "Partners always have a cheapest split": false for a joint income in (68.843, 137.686] when
  shares are exact amounts, as the law allows (`geen_goedkoopste_verdeling`). With whole-euro
  shares one partner at € 68.844 is cheapest (`goedkoopste_verdeling_hele_euro`).
* "The equal split never costs a couple more than one partner taking all, or more than two
  singles": false; just above € 68.843 it costs up to almost € 0,535 more
  (`besparing_gelijke_verdeling`, `gelijke_verdeling_duurder_iff`).
* "Partners pay less than two singles only if one is above and one below € 68.843": false; two
  partners both at or below it with a joint income above it can save up to almost € 0,535
  (`partners_goedkoper_iff`).
* "An older loss expires before a younger one": false; a 2018 loss lasts until 2027, a 2019 loss
  only until 2025 (`verlies_2018_overleeft_verlies_2019`; rests on the nine-year choice).
-/

namespace NlTax.Theorems.Box2

open NlTax NlTax.Box2 Topology Filter

/-! ## Helpers: closed forms of the 2026 table -/

/-- Nil or less: no tax (model choice of `belastingAanmerkelijkBelang`). -/
lemma belasting_nihil {x : Euro} (h : x ≤ 0) : belastingAanmerkelijkBelang p2026 x = 0 := by
  simp [belastingAanmerkelijkBelang, h]

/-- First row of art. 2.12: 24,5% up to and including € 68.843. -/
lemma belasting_eerste_schijf {x : Euro} (h0 : 0 ≤ x) (h1 : x ≤ 68843) :
    belastingAanmerkelijkBelang p2026 x = pct 24.5 * x := by
  unfold belastingAanmerkelijkBelang
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- Second row of art. 2.12: € 16.866 plus 31% above € 68.843. -/
lemma belasting_tweede_schijf {x : Euro} (h : 68843 < x) :
    belastingAanmerkelijkBelang p2026 x = 16866 + pct 31 * (x - 68843) := by
  unfold belastingAanmerkelijkBelang
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- For income of nil or more: 24,5% of all of it, plus, above € 68.843, 6,5% of the excess
minus the € 0,535 by which kolom III is below 24,5% of € 68.843. -/
lemma belasting_lineair {x : Euro} (h0 : 0 ≤ x) :
    belastingAanmerkelijkBelang p2026 x =
      pct 24.5 * x + if 68843 < x then pct 6.5 * (x - 68843) - 107 / 200 else 0 := by
  split_ifs with h
  · rw [belasting_tweede_schijf h]; norm_num [pct]; ring
  · rw [belasting_eerste_schijf h0 (not_lt.mp h)]; ring

/-- The box 2 tax of two full-year partners together for a split of their joint box 2 income.

Art. 2.17 lid 2: «Gemeenschappelijke inkomensbestanddelen [...] worden geacht bij hen op te komen,
[...] in de onderlinge verhouding die zij daarvoor ieder jaar bij het doen van aangifte kiezen.»
One partner takes the share `a` of the joint income `J` (`toegerekendInkomen`), the other the rest,
each on the 2026 table. Model choice: no aftrek and no losses, so each part is that partner's
belastbaar inkomen. -/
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

/-- The equal split of art. 2.17 lid 3: twice the tax on half. -/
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

/-! ## The tariff -/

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

/-- Crossing € 68.843 the tax first drops by € 0,535 and then rises by 31%.
For every `ε > 0`: `T(68.843 + ε) = T(68.843) − 0,535 + 31% · ε` (art. 2.12, kolom III printed
as € 16.866 where 24,5% of € 68.843 is € 16.866,535). -/
theorem belasting_sprong_bij_grens {ε : Euro} (h : 0 < ε) :
    belastingAanmerkelijkBelang p2026 (68843 + ε) =
      belastingAanmerkelijkBelang p2026 68843 - 107 / 200 + pct 31 * ε := by
  rw [belasting_tweede_schijf (by linarith), belasting_eerste_schijf (by norm_num) le_rfl]
  norm_num [pct]

/-- Box 2 income just above € 68.843 pays less tax than € 68.843 itself, up to about € 1,73 above
it.
For `ε > 0`: `T(68.843 + ε) < T(68.843)` exactly when `ε < 107/62` (≈ 1,7258) (art. 2.12). -/
theorem belasting_lager_boven_grens_iff {ε : Euro} (h : 0 < ε) :
    belastingAanmerkelijkBelang p2026 (68843 + ε) < belastingAanmerkelijkBelang p2026 68843 ↔
      ε < 107 / 62 := by
  rw [belasting_sprong_bij_grens h]
  unfold pct
  constructor <;> intro <;> linarith

/-- FINDING: more box 2 income does not always mean more tax.
`¬ Monotone T`; witness `T(68.844) = 16.866,31 < T(68.843) = 16.866,535` (art. 2.12). -/
theorem belasting_niet_monotoon : ¬ Monotone (belastingAanmerkelijkBelang p2026) := by
  intro h
  have := h (show (68843 : ℚ) ≤ 68844 by norm_num)
  revert this
  decide +kernel

/-- No margin below € 0,535 bounds how much less a higher box 2 income can pay.
For every `c < 0,535` there are `x ≤ y` with `T y + c < T x`; `belasting_bijna_monotoon` gives
`T x ≤ T y + 0,535` for all `x ≤ y` (art. 2.12). -/
theorem belasting_bijna_monotoon_scherp {c : Euro} (hc : c < 107 / 200) :
    ∃ x y : Euro, x ≤ y ∧
      belastingAanmerkelijkBelang p2026 y + c < belastingAanmerkelijkBelang p2026 x := by
  rcases lt_or_ge c 0 with h | h
  · exact ⟨0, 0, le_rfl, by linarith⟩
  · refine ⟨68843, 68843 + (107 / 200 - c) / 2, by linarith, ?_⟩
    rw [belasting_sprong_bij_grens (by linarith)]
    norm_num [pct]
    linarith

/-- Within each bracket, from an income of nil up, more income always costs more tax.
`T` is monotone up to € 68.843, strictly increasing from nil to € 68.843 and strictly increasing
above € 68.843 (art. 2.12). -/
theorem belasting_monotoon_per_schijf :
    MonotoneOn (belastingAanmerkelijkBelang p2026) (Set.Iic 68843) ∧
      StrictMonoOn (belastingAanmerkelijkBelang p2026) (Set.Icc 0 68843) ∧
      StrictMonoOn (belastingAanmerkelijkBelang p2026) (Set.Ioi 68843) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Set.mem_Iic] at hx hy
    rcases le_or_gt x 0 with h0 | h0
    · rw [belasting_nihil h0]
      rcases le_or_gt y 0 with h1 | h1
      · rw [belasting_nihil h1]
      · rw [belasting_eerste_schijf h1.le hy]; unfold pct; linarith
    · have := marginaal_tarief_eerste_schijf h0.le hxy hy
      unfold pct at this; linarith
  · intro x hx y hy hxy
    simp only [Set.mem_Icc] at hx hy
    have := marginaal_tarief_eerste_schijf hx.1 hxy.le hy.2
    unfold pct at this; linarith
  · intro x hx y _ hxy
    have := marginaal_tarief_tweede_schijf hx hxy.le
    unfold pct at this; linarith

/-- FINDING: box 2 tax is continuous at every income except exactly € 68.843.
`ContinuousAt T x ↔ x ≠ 68.843`. Just above € 68.843 the tax tends to € 16.866, while at
€ 68.843 it is € 16.866,535 (art. 2.12). -/
theorem belasting_continu_iff (x : Euro) :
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

/-- Rounded down to whole euros, as the return form allows, box 2 tax never falls when income
rises.
`Monotone (heleEuroOmlaag ∘ T)`: kolom III (€ 16.866) is 24,5% of € 68.843 rounded down. The
rounding is practice («U mag afronden in uw voordeel», toelichting C-biljet 2025), not law. -/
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

/-- For any positive income, box 2 tax lies between 24,5% of it minus € 0,535 and 31% of it.
For `0 < x`: `24,5% · x − 0,535 ≤ T x < 31% · x` (art. 2.12). -/
theorem belasting_tussen {x : Euro} (h : 0 < x) :
    pct 24.5 * x - 107 / 200 ≤ belastingAanmerkelijkBelang p2026 x ∧
      belastingAanmerkelijkBelang p2026 x < pct 31 * x := by
  rw [belasting_lineair h.le]
  split_ifs with h1 <;> constructor <;> norm_num [pct] <;> linarith

/-- FINDING: just above € 68.843 box 2 tax is less than 24,5% of the income.
For `0 ≤ x`: `T x < 24,5% · x` exactly when `68.843 < x < 68.843 + 107/13` (≈ 68.851,23)
(art. 2.12). -/
theorem belasting_onder_eerste_tarief_iff {x : Euro} (h0 : 0 ≤ x) :
    belastingAanmerkelijkBelang p2026 x < pct 24.5 * x ↔ 68843 < x ∧ x < 68843 + 107 / 13 := by
  rw [belasting_lineair h0]
  split_ifs with h1
  · norm_num [pct]
    constructor
    · intro h; exact ⟨h1, by linarith⟩
    · intro h; linarith [h.2]
  · simp only [add_zero, lt_irrefl, false_iff, not_and, not_lt]
    intro h; exact absurd h h1

/-! ## Partners (art. 2.17) -/

/-- Against one partner taking all, the equal split saves a couple nothing up to € 68.843, costs
up to almost € 0,535 more just above it, then saves a growing amount, and above € 137.686 a fixed
€ 4.475,33.
For `J ≥ 0`: `T J − 2 · T(J/2)` is 0 for `J ≤ 68.843`, `6,5% · (J − 68.843) − 0,535` up to
`2 · 68.843`, and `4.475,33 = 6,5% · 68.843 + 0,535` above (art. 2.12, 2.17 lid 2, 3, 5 b). -/
theorem besparing_gelijke_verdeling {J : Euro} (hJ : 0 ≤ J) :
    belastingAanmerkelijkBelang p2026 J - belastingPartners aandeelZonderKeuze J =
      if J ≤ 68843 then 0
      else if J ≤ 2 * 68843 then pct 6.5 * (J - 68843) - 107 / 200
      else 447533 / 100 := by
  rw [belastingPartners_gelijk, belasting_lineair hJ, belasting_lineair (by linarith)]
  split_ifs <;> norm_num [pct] at * <;> linarith

/-- With the equal split the couple's tax drops by € 1,07 when the joint income passes
€ 137.686: both halves cross the bracket limit at once.
For `ε > 0`: `2 · T(68.843 + ε/2) = 2 · T(68.843) − 1,07 + 31% · ε` (art. 2.12, 2.17 lid 3). -/
theorem gelijke_verdeling_sprong {ε : Euro} (h : 0 < ε) :
    belastingPartners aandeelZonderKeuze (2 * 68843 + ε) =
      belastingPartners aandeelZonderKeuze (2 * 68843) - 107 / 100 + pct 31 * ε := by
  rw [belastingPartners_gelijk, belastingPartners_gelijk,
    belasting_tweede_schijf (by linarith), belasting_eerste_schijf (by norm_num) (by norm_num)]
  norm_num [pct]
  ring

/-- No split of the joint box 2 income saves a couple more than € 4.475,33 against one partner
taking all of it.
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

/-- Above € 137.686 the cheapest splits are exactly those that leave each partner more than
€ 68.843; they save € 4.475,33 against one partner taking all.
For `J > 137.686` and `0 ≤ a ≤ 1`: `T J − 4.475,33 ≤ T(a · J) + T((1 − a) · J)`, with equality
exactly when both parts exceed € 68.843 (art. 2.12, 2.17 lid 2). -/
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
  rw [belasting_tweede_schijf (by linarith : (68843 : ℚ) < J)]
  rcases le_or_gt x 68843 with hx | hx
  · rw [belasting_eerste_schijf hx0 hx, belasting_tweede_schijf (by linarith : 68843 < J - x)]
    unfold pct
    exact ⟨by linarith, fun h => by exfalso; linarith, fun h => by exfalso; linarith [h.1]⟩
  · rcases le_or_gt (J - x) 68843 with hy | hy
    · rw [belasting_tweede_schijf hx, belasting_eerste_schijf (by linarith) hy]
      unfold pct
      exact ⟨by linarith, fun h => by exfalso; linarith, fun h => by exfalso; linarith [h.2]⟩
    · rw [belasting_tweede_schijf hx, belasting_tweede_schijf hy]
      unfold pct
      exact ⟨by linarith, fun _ => ⟨hx, hy⟩, fun _ => by linarith⟩

/-- For a joint income between € 68.843 and € 137.686 every split costs more than 24,5% of it
minus € 0,535, and some split comes within any margin of that.
For `68.843 < J ≤ 137.686`: `24,5% · J − 0,535 < T(a · J) + T((1 − a) · J)` for every
`0 ≤ a ≤ 1`, and for every `ε > 0` some `a` costs less than `24,5% · J − 0,535 + ε`
(art. 2.12, 2.17 lid 2). -/
theorem verdeling_infimum {J : Euro} (h1 : 68843 < J) (h2 : J ≤ 2 * 68843) :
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

/-- FINDING: for a joint income between € 68.843 and € 137.686 there is no cheapest split.
Every split is beaten by another one; the infimum `24,5% · J − 0,535` is never reached
(`verdeling_infimum`; art. 2.12, 2.17 lid 2). This needs exact shares, which «onderlinge
verhouding» allows; with whole-euro shares a cheapest split exists
(`goedkoopste_verdeling_hele_euro`). -/
theorem geen_goedkoopste_verdeling {J : Euro} (h1 : 68843 < J) (h2 : J ≤ 2 * 68843) :
    ¬ ∃ a, 0 ≤ a ∧ a ≤ 1 ∧
      ∀ b, 0 ≤ b → b ≤ 1 → belastingPartners a J ≤ belastingPartners b J := by
  rintro ⟨a, ha0, ha1, ha⟩
  obtain ⟨hlo, happ⟩ := verdeling_infimum h1 h2
  obtain ⟨b, hb0, hb1, hb⟩ :=
    happ (belastingPartners a J - (pct 24.5 * J - 107 / 200)) (by linarith [hlo a ha0 ha1])
  linarith [ha b hb0 hb1]

/-- With shares in whole euros, as the return form asks, a cheapest split does exist for a joint
income between € 68.844 and € 137.686: one partner takes exactly € 68.844, one euro above the
bracket limit, and the other the rest. It costs 24,5% of the joint income minus € 0,47.
For whole euros `68.844 ≤ J ≤ 137.686` and `0 ≤ x ≤ J`: `T 68.844 + T(J − 68.844) =
24,5% · J − 0,47 ≤ T x + T(J − x)` (art. 2.12, 2.17 lid 2; the tax itself exact). -/
theorem goedkoopste_verdeling_hele_euro {J x : ℤ} (hJ1 : 68844 ≤ J) (hJ2 : J ≤ 2 * 68843)
    (hx0 : 0 ≤ x) (hxJ : x ≤ J) :
    belastingAanmerkelijkBelang p2026 68844 + belastingAanmerkelijkBelang p2026 ((J : ℚ) - 68844) =
        pct 24.5 * J - 47 / 100 ∧
      belastingAanmerkelijkBelang p2026 68844 + belastingAanmerkelijkBelang p2026 ((J : ℚ) - 68844) ≤
        belastingAanmerkelijkBelang p2026 x + belastingAanmerkelijkBelang p2026 ((J : ℚ) - x) := by
  have hJ1' : (68844 : ℚ) ≤ J := by exact_mod_cast hJ1
  have hJ2' : (J : ℚ) ≤ 2 * 68843 := by exact_mod_cast hJ2
  have hx0' : (0 : ℚ) ≤ x := by exact_mod_cast hx0
  have hxJ' : (x : ℚ) ≤ J := by exact_mod_cast hxJ
  -- whole euros: a share is at or below the limit, or at least one euro above it
  have hx : (x : ℚ) ≤ 68843 ∨ 68844 ≤ (x : ℚ) := by
    rcases le_or_gt x 68843 with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast (show (68844 : ℤ) ≤ x by omega)
  have hy : (J : ℚ) - x ≤ 68843 ∨ 68844 ≤ (J : ℚ) - x := by
    rcases le_or_gt (J - x) 68843 with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast (show (68844 : ℤ) ≤ J - x by omega)
  rw [belasting_tweede_schijf (by norm_num),
    belasting_eerste_schijf (x := (J : ℚ) - 68844) (by linarith) (by linarith)]
  refine ⟨by norm_num [pct]; ring, ?_⟩
  rw [belasting_lineair hx0', belasting_lineair (x := (J : ℚ) - x) (by linarith)]
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    split_ifs <;> norm_num [pct] at * <;> linarith

/-- Partners can always pay exactly what they would pay as two singles: each takes their own
income.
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

/-- FINDING: a couple can pay less box 2 tax than two singles exactly when their joint income is
above € 68.843 and at least one of them is at or below it. When both are at or below it, the
saving is less than € 0,535 (`verdeling_infimum`) and comes only from kolom III.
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
    by_contra hc
    rcases not_and_or.mp hc with hc | hc
    · split_ifs at h <;> norm_num [pct] at h <;> linarith
    · rw [not_or, not_le, not_le] at hc
      obtain ⟨hc1, hc2⟩ := hc
      split_ifs at h <;> norm_num [pct] at h <;> linarith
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

/-- FINDING: the equal split, which applies when partners choose none, can cost a couple more than
two singles, by less than € 0,535; e.g. € 68.844 and nil pay € 0,47 more.
For `0 ≤ v ≤ u`: `T u + T v < 2 · T((u + v)/2)` exactly when `68.843 < u < 68.843 + 107/13` and
`u + v ≤ 137.686` (art. 2.12, 2.17 lid 3). -/
theorem gelijke_verdeling_duurder_iff {u v : Euro} (hv : 0 ≤ v) (hvu : v ≤ u) :
    belastingAanmerkelijkBelang p2026 u + belastingAanmerkelijkBelang p2026 v <
        belastingPartners aandeelZonderKeuze (u + v) ↔
      68843 < u ∧ u < 68843 + 107 / 13 ∧ u + v ≤ 2 * 68843 := by
  rw [belastingPartners_gelijk]
  rcases le_or_gt u 68843 with hu | hu
  · rw [belasting_eerste_schijf (by linarith) hu, belasting_eerste_schijf hv (by linarith),
      belasting_eerste_schijf (by linarith) (by linarith)]
    unfold pct
    exact ⟨fun h => by exfalso; linarith, fun h => by exfalso; linarith [h.1]⟩
  · rw [belasting_tweede_schijf hu]
    rcases le_or_gt v 68843 with hv' | hv'
    · rw [belasting_eerste_schijf hv hv']
      rcases le_or_gt (u + v) (2 * 68843) with hJ | hJ
      · rw [belasting_eerste_schijf (by linarith) (by linarith)]
        unfold pct
        exact ⟨fun h => ⟨hu, by linarith, hJ⟩, fun h => by linarith [h.2.1]⟩
      · rw [belasting_tweede_schijf (by linarith)]
        unfold pct
        exact ⟨fun h => by exfalso; linarith, fun h => by exfalso; linarith [h.2.2]⟩
    · rw [belasting_tweede_schijf hv', belasting_tweede_schijf (by linarith)]
      unfold pct
      exact ⟨fun h => by exfalso; linarith, fun h => by exfalso; linarith [h.2.2]⟩

/-- The example behind `gelijke_verdeling_duurder_iff`: € 68.844 and nil pay € 16.866,31 as
singles and € 16.866,78 with the equal split (art. 2.12, 2.17 lid 3). -/
theorem gelijke_verdeling_duurder_voorbeeld :
    belastingAanmerkelijkBelang p2026 68844 + belastingAanmerkelijkBelang p2026 0 = 16866.31 ∧
      belastingPartners aandeelZonderKeuze (68844 + 0) = 16866.78 := by
  decide +kernel

/-! ## The 5% line between box 2 and box 3 -/

/-- One share more moves the whole holding from box 3 to box 2. A company has 1.000 shares, each
worth € 2.000 on 1 January 2026, paying € 100 dividend in 2026 and not changing in value; the
holder has nothing else, and no partner or relative has an aanmerkelijk belang in it. With 49
shares (4,9%) the holding is box 3 and costs € 834,6888: 36% of the forfait of € 2.318,58, because
the actual return of € 4.900 is higher. With 50 shares (5%) it is box 2 and the € 5.000 dividend
costs € 1.225, so € 390,3112 more.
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

/-- On the box 3 forfait, every extra euro of overige bezittingen above the heffingvrij vermogen
costs 2,16 cents a year, whatever it earns; only the tegenbewijsregeling can lower that, when the
actual return on all box 3 wealth is below the forfait.
For `O ≥ 59.357` and `S ≥ 0` (no bank balances, no debts): box 3 tax on `O + S` minus box 3 tax
on `O` is `2,16% · S` = 36% · 6% · S (art. 2.13, 5.2, 5.5; the tegenbewijsregeling of art. 5.25
is not applied). -/
theorem box3_kost_van_beleggingen {O S : Euro} (hO : 59357 ≤ O) (hS : 0 ≤ S) :
    Box3.belastingBox3 Box3.p2026Wettekst
        (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst ⟨0, O + S, 0⟩) -
      Box3.belastingBox3 Box3.p2026Wettekst
        (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst ⟨0, O, 0⟩) = pct 2.16 * S := by
  rw [voordeel_alleen_overig (by linarith), voordeel_alleen_overig hO]
  simp only [Box3.belastingBox3, Box3.p2026Wettekst, pct]
  ring

/-- Against the box 3 forfait, a holding that pays a dividend of more than about 8,82% of its value
costs more tax that year in box 2; below that, box 2 is cheaper (it taxes value growth only at a
real or deemed sale).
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

/-- Growth from before a holding became a substantial interest (e.g. reached 5%) is not taxed in
box 2: the holding enters box 2 at its market value then.
For a lot `k` of shares that becomes box 2 when worth `waarde` and is later sold for
`verkoopprijs` (no costs): the gain is `verkoopprijs − waarde`, whatever was paid for it
(art. 4.23, 4.19 lid 1, 4.21 lid 2). -/
theorem groei_voor_aanmerkelijk_belang_onbelast (k : Pakket) (waarde verkoopprijs : Euro)
    (h : k.aantal ≠ 0) :
    vervreemdingsvoordeel verkoopprijs
        ((k.naarAanmerkelijkBelang waarde).verkrijgingsprijsVan k.aantal) =
      verkoopprijs - waarde := by
  simp [vervreemdingsvoordeel, Pakket.verkrijgingsprijsVan, Pakket.naarAanmerkelijkBelang, h]

/-! ## Losses (afdeling 4.10) -/

/-- A loss whose term has passed is lost for set-off: it reduces nothing.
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

/-- A 2019 loss can no longer reduce 2026 income, a 2020 loss can.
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

/-- FINDING: a 2018 loss outlives a 2019 loss by two years.
Losses of 2018 and earlier keep nine years (to 2027), later ones six (a 2019 loss to 2025): in
2027 a 2018 loss still sets off € 10.000, in 2026 a 2019 loss sets off nothing (art. 4.49 lid 1;
the nine years rest on the MvT, Kamerstuk 35 026, nr. 3, model choice `termijnVoorwaarts`). -/
theorem verlies_2018_overleeft_verlies_2019 :
    2018 + termijnVoorwaarts 2018 = 2027 ∧ 2019 + termijnVoorwaarts 2019 = 2025 ∧
      (verrekenJaar ⟨2026, 0, [⟨2018, 10000⟩]⟩ 10000).verrekend = 10000 ∧
      (verrekenJaar ⟨2025, 0, [⟨2019, 10000⟩]⟩ 10000).verrekend = 0 := by
  decide +kernel

/-- The order of set-off decides whether a loss expires. Losses of € 10.000 from 2017 and 2019,
income of € 10.000 in 2025 and in 2026: in the order of Belastingplan 2019 art. XXXVI (2019
first) both are used; oldest first, the 2019 loss would expire after 2025 and 2026 would pay
€ 2.450 (art. 4.49 lid 1 and 3, art. XXXVI, 2.12). The 2017 loss reaches 2026 only with the nine
years of `termijnVoorwaarts` (model choice, MvT). -/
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

/-- A loss goes back one year only: what it takes back is at most the belastbaar inkomen of the
year just before, whatever earlier years earned.
For income `x₁ ≥ 0` in one year and a loss `x₂ < 0` the next: the carry-back is
`min (−x₂) (x₁ − losses set off in that year)` (art. 4.49 lid 1, 4.1). -/
theorem verlies_een_jaar_terug (s : Verliesstand) {x₁ x₂ : Euro} (h1 : 0 ≤ x₁) (h2 : x₂ < 0) :
    (verrekenJaar (verrekenJaar s x₁).stand x₂).achterwaarts =
      min (-x₂) (belastbaarInkomen x₁ (verrekenJaar s x₁).verrekend) := by
  simp [verrekenJaar, h1, not_le.mpr h2, belastbaarInkomen, Jaarverrekening.verrekend]

/-- A loss right after another loss year cannot go back at all.
For `x₁ < 0` and `x₂ < 0` in two consecutive years: the carry-back of the second is nil
(art. 4.49 lid 1). -/
theorem tweede_verliesjaar_niet_terug (s : Verliesstand) {x₁ x₂ : Euro} (h1 : x₁ < 0)
    (h2 : x₂ < 0) :
    (verrekenJaar (verrekenJaar s x₁).stand x₂).achterwaarts = 0 := by
  simp only [verrekenJaar, not_le.mpr h1, not_le.mpr h2, ↓reduceIte]
  exact min_eq_right (by linarith)

/-- The belastingkorting for a leftover loss is gone if the conversion comes more than nine years
after the loss.
The last year of use is at most loss year + 9, and it falls before the year of conversion
exactly when the conversion is later than loss year + 9 (art. 4.53 lid 4). -/
theorem belastingkorting_termijn (omzettingsjaar verliesjaar : ℕ) :
    laatsteJaarBelastingkorting omzettingsjaar verliesjaar ≤ verliesjaar + 9 ∧
      (laatsteJaarBelastingkorting omzettingsjaar verliesjaar < omzettingsjaar ↔
        verliesjaar + 9 < omzettingsjaar) := by
  unfold laatsteJaarBelastingkorting
  omega

/-- A loss set off against box 2 income above € 68.843 saves 31%; turned into the belastingkorting
in 2026 it is at most 24,5% of the loss, the same as set off against income up to € 68.843.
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
