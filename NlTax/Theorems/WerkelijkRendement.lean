import NlTax.Box3.WerkelijkRendement
import NlTax.Box3.Forfaitair
import NlTax.Box3.Tegenbewijs
import Mathlib.Topology.Instances.Rat

/-!
# Theorems: the future box 3 (Wet werkelijk rendement box 3), adopted parameters

**Not law in force.** The Wet werkelijk rendement box 3 (Kamerstuk 36 748), its novelle (37 053)
and the rate table of Belastingplan 2027 art. LXIA (37 022) were adopted by the Eerste Kamer on
15 December 2026 and are not in the Staatsblad; the intended start is 1 January 2029. Article
numbers are those of the Wet IB 2001 as these texts renumber it.

Facts about `NlTax.WerkelijkRendement` with the adopted parameters `pAangenomen`: heffingsvrij
resultaat € 1.800 (art. 5.40, 5.2 lid 1), loss threshold € 500 (art. 5.65), and the table of
art. 2.13: 35,5% up to € 60.000 and 38,5% above. Losses go forward only (art. 5.67 lid 1). The
multi-year functions `overJaren` and `belastingOverJaren` use the same figures every year (the
module's simplification: the € 1.800 and € 500 are indexed from the year after the start year,
with amounts not yet known). Every year here is for a single person without persoonsgebonden
aftrek. The tax uses the module's two readings where the text is silent: no tax on a negative
taxable income (`belasting`, reading 2 of art. 2.13) and set-off of carried losses up to the
positive income (`verrekendVerlies`).

Sections
0. Helpers: the table of art. 2.13 as one formula, one year in closed form, years in sequence.
1. The bracket at € 60.000: the tax is continuous and monotone in taxable income, rises by at
   most 38,5 cents per euro, and by exactly 38,5 cents per euro above € 60.000 (35,5 below); a
   year's tax is continuous and monotone in the year's result.
2. No carry-back: later years never lower the tax already due; a gain then an equal loss pays
   the table on the gain above € 1.800, the reverse order pays nil. This rests on the nil
   floor of `belasting`: read literally without it, a gain of € 1.800 to € 61.800 followed by an
   equal loss would come out at −€ 639 (`no_carry_back_needs_nil_floor`).
3. The € 500 threshold: a loss year of at most € 500 changes nothing in box 3 tax or carried
   losses; n loss years followed by one gain that offsets them pay tax on n · min(L, 500) − 1.800.
4. The heffingsvrij resultaat is per year: years of at most € 1.800 pay nil; putting two years'
   non-negative results into one year never lowers the tax; two years of € 1.800 pay nil, € 3.600
   and nil pay € 639.
5. Accrual against cash: tax on value rises with no cash at all, and tax per euro of cash received
   without bound; the same for real estate in own use through the vastgoedbijtelling. The tax never
   exceeds 38,5% of the full return (cash plus value rise); it is large only relative to cash.
6. Against the 2026 forfait (Wet IB 2001 as in force in 2026, `Box3.p2026Wettekst`): for the same
   wealth and return the new regime can tax more (a large gain) or less (savings with a return of at
   most € 1.800), with or without the 2026 tegenbewijsregeling. Only the 6% for overige
   bezittingen is a settled 2026 figure; the 1,37% for banktegoeden in `p2026Wettekst` is the final
   2025 percentage still in the statute text, and the final 2026 percentage was not set on
   19 December 2026 (provisionally 1,28%, `Box3.p2026Voorlopig`).

Exact euro figures over several years use the start-year € 1.800 and € 500 in every year. The law
indexes both from the year after the start year (art. 10.1 as amended), so for a run of years the
carried-loss figures (€ 1.300, € 9.500, G − 500) and the tax of later years are those of the
start-year figures, not predictions of the indexed amounts.

Findings
* "Yearly losses of € 500 and gains that exactly offset them still pay tax" is not true in
  general: losses of € 500 alternating with gains of € 500 pay nil, because every gain stays under
  the € 1.800 heffingsvrij resultaat (`alternating_losses_and_gains_of_500_pay_nil`). It is true
  when the offsetting gain falls in one year: four or more loss years of € 500 followed by one gain
  of the same total pay tax and three or fewer pay nil (`losses_of_500_offset_by_one_gain_pay_tax`),
  € 1.136 for ten years.
* No module bug was found behind these theorems. Some results rest on three model choices rather
  than on the statute text alone, and their docstrings say so: the nil floor of art. 2.13 (all of
  section 2), set-off stopping at nil (carried-loss figures), and the same € 1.800 and € 500 in
  every year (multi-year euro figures).
-/

namespace NlTax.Theorems.WerkelijkRendement

open NlTax NlTax.WerkelijkRendement

/-! ## 0. Helpers -/

/-- Your box 3 tax under the adopted table is 35,5% of your positive taxable income plus another
3% of the part above € 60.000.
`belasting pAangenomen x = 35,5% · max 0 x + 3% · max 0 (x − 60.000)` for every `x` (art. 2.13
as Belastingplan 2027 art. LXIA reads: € 21.300 = 35,5% · 60.000 in kolom III; the nil floor for a
negative `x` is the module's reading 2 of that article). -/
theorem belasting_aangenomen_eq (x : Euro) :
    belasting pAangenomen x = pct 35.5 * max 0 x + pct 3 * max 0 (x - 60000) := by
  simp only [belasting, tabel, pAangenomen, tariefAangenomen, pct]
  simp only [max_def]
  split_ifs <;> linarith

/-- Your box 3 tax is at least 35,5% and at most 38,5% of your positive taxable income.
`35,5% · max 0 x ≤ belasting pAangenomen x ≤ 38,5% · max 0 x` for every `x` (art. 2.13, BP 2027
art. LXIA). -/
theorem belasting_aangenomen_bounds (x : Euro) :
    pct 35.5 * max 0 x ≤ belasting pAangenomen x ∧
      belasting pAangenomen x ≤ pct 38.5 * max 0 x := by
  rw [belasting_aangenomen_eq]
  simp only [pct, max_def]
  constructor <;> split_ifs <;> linarith

/-- A taxable income of nil or less costs no box 3 tax.
`x ≤ 0 → belasting pAangenomen x = 0` (art. 2.13 with the module's nil floor, reading 2). -/
theorem belasting_aangenomen_of_nonpos {x : Euro} (hx : x ≤ 0) : belasting pAangenomen x = 0 := by
  rw [belasting_aangenomen_eq, max_eq_left hx, max_eq_left (by linarith)]
  simp

/-- Any positive taxable income costs some box 3 tax.
`0 < x → 0 < belasting pAangenomen x` (art. 2.13, BP 2027 art. LXIA). -/
theorem belasting_aangenomen_pos {x : Euro} (hx : 0 < x) : 0 < belasting pAangenomen x := by
  have h := (belasting_aangenomen_bounds x).1
  rw [max_eq_right hx.le] at h
  simp only [pct] at h
  linarith

/-- In the new box 3 the tax of a year is the rate table applied to the year's result less the
heffingsvrij resultaat less the losses you carry in, nil when that is not positive, whatever the
sign of the result.
For any parameters with `heffingsvrijResultaat ≥ 0` and carried losses `c ≥ 0`:
`(jaar p ⟨c⟩ r).1 = belasting p (r − heffingsvrijResultaat − c)`, with `belasting` the table on
`max 0` of its argument (art. 5.2 lid 1, 5.1, 5.67 lid 1, 2.13; the allowance only for a positive
result; the nil floor is the module's reading 2 of art. 2.13). The tax does not depend on whether
set-off stops at nil. -/
theorem jaar_belasting_eq (p : Parameters) (hH : 0 ≤ p.heffingsvrijResultaat) {c : Euro}
    (hc : 0 ≤ c) (r : Euro) :
    (jaar p ⟨c⟩ r).1 = belasting p (r - p.heffingsvrijResultaat - c) := by
  simp only [jaar, jaarInkomen, belasting, belastbaarInkomen, verrekendVerlies, inkomen,
    verminderdTotNihil, sub_zero]
  congr 1
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- The losses you carry out of a year are the carried losses not used against this year's income
plus the part of this year's loss above the threshold.
For any parameters with `heffingsvrijResultaat ≥ 0`, `verliesdrempel ≥ 0` and `c ≥ 0`:
`(jaar p ⟨c⟩ r).2 = ⟨max 0 (c − max 0 (r − heffingsvrijResultaat)) + max 0 (−r − verliesdrempel)⟩`
(art. 5.2 lid 1, 5.65, 5.67 lid 1). The first term rests on the module's choice that set-off stops
at a nil income (`verrekendVerlies`); the statute does not say so explicitly. -/
theorem jaar_staat_eq (p : Parameters) (hH : 0 ≤ p.heffingsvrijResultaat)
    (hD : 0 ≤ p.verliesdrempel) {c : Euro} (hc : 0 ≤ c) (r : Euro) :
    (jaar p ⟨c⟩ r).2 =
      ⟨max 0 (c - max 0 (r - p.heffingsvrijResultaat)) + max 0 (-r - p.verliesdrempel)⟩ := by
  simp only [jaar, jaarInkomen, nieuwVerlies, voorZoverMeerDan, verrekendVerlies, inkomen,
    verminderdTotNihil, sub_zero, Jaarstaat.mk.injEq]
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- With the adopted figures, one year with result `r` and carried losses `c ≥ 0` costs the table
on `r − 1.800 − c` and carries out `max 0 (c − max 0 (r − 1.800)) + max 0 (−r − 500)`.
(`jaar_belasting_eq` and `jaar_staat_eq` for `pAangenomen`: art. 5.40, 5.65, 5.2 lid 1, 5.1,
5.67 lid 1, 2.13.) -/
theorem jaar_aangenomen {c : Euro} (hc : 0 ≤ c) (r : Euro) :
    jaar pAangenomen ⟨c⟩ r =
      (belasting pAangenomen (r - 1800 - c),
        ⟨max 0 (c - max 0 (r - 1800)) + max 0 (-r - 500)⟩) :=
  Prod.ext (jaar_belasting_eq pAangenomen (by norm_num [pAangenomen]) hc r)
    (jaar_staat_eq pAangenomen (by norm_num [pAangenomen]) (by norm_num [pAangenomen]) hc r)

/-- A year with a result of nil or more, without carried losses, costs the table on the result
above € 1.800 and leaves no loss.
`0 ≤ r → jaar pAangenomen ⟨0⟩ r = (belasting pAangenomen (r − 1.800), ⟨0⟩)` (art. 5.2 lid 1,
5.40, 2.13). -/
theorem jaar_aangenomen_of_nonneg {r : Euro} (hr : 0 ≤ r) :
    jaar pAangenomen ⟨0⟩ r = (belasting pAangenomen (r - 1800), ⟨0⟩) := by
  rw [jaar_aangenomen le_rfl]
  refine Prod.ext (by simp) (congrArg Jaarstaat.mk ?_)
  simp only [max_def]
  split_ifs <;> linarith

/-- A year with a loss `L ≥ 0` costs no tax and adds the part of the loss above € 500 to the
losses you carry.
`0 ≤ c → 0 ≤ L → jaar pAangenomen ⟨c⟩ (−L) = (0, ⟨c + max 0 (L − 500)⟩)` (art. 5.2 lid 1, 5.65,
5.67 lid 1, 2.13). -/
theorem jaar_aangenomen_of_loss {c L : Euro} (hc : 0 ≤ c) (hL : 0 ≤ L) :
    jaar pAangenomen ⟨c⟩ (-L) = (0, ⟨c + max 0 (L - 500)⟩) := by
  rw [jaar_aangenomen hc]
  refine Prod.ext (belasting_aangenomen_of_nonpos (by linarith)) (congrArg Jaarstaat.mk ?_)
  simp only [max_def]
  split_ifs <;> linarith

/-- The tax over a run of years is the tax over the first years plus the tax over the later years
starting from the losses the first years leave.
`overJaren p s (xs ++ ys) = ((overJaren p s xs).1 + (overJaren p s' ys).1, (overJaren p s' ys).2)`
with `s' = (overJaren p s xs).2` (art. 5.67 lid 1: losses go to «de volgende kalenderjaren»). -/
theorem overJaren_append (p : Parameters) (s : Jaarstaat) (xs ys : List Euro) :
    overJaren p s (xs ++ ys) =
      ((overJaren p s xs).1 + (overJaren p (overJaren p s xs).2 ys).1,
        (overJaren p (overJaren p s xs).2 ys).2) := by
  induction xs generalizing s with
  | nil => simp [overJaren]
  | cons x xs ih =>
    simp only [List.cons_append, overJaren, ih, Prod.mk.injEq, and_true]
    ring

/-- The total box 3 tax over any run of years is never negative.
`0 ≤ (overJaren pAangenomen s rs).1` for every state `s` and list `rs` (art. 2.13 with the nil
floor). -/
theorem overJaren_belasting_nonneg (s : Jaarstaat) (rs : List Euro) :
    0 ≤ (overJaren pAangenomen s rs).1 := by
  induction rs generalizing s with
  | nil => exact le_rfl
  | cons r rs ih =>
    simp only [overJaren]
    have h := (belasting_aangenomen_bounds
      (belastbaarInkomen (inkomen pAangenomen r 0) s.teVerrekenenVerliezen)).1
    have h0 : 0 ≤ pct 35.5 * max 0
        (belastbaarInkomen (inkomen pAangenomen r 0) s.teVerrekenenVerliezen) := by
      simp only [pct]; positivity
    exact add_nonneg (h0.trans h) (ih _)

/-! ## 1. The bracket at € 60.000 -/

/-- More taxable income never means less box 3 tax.
`Monotone (belasting pAangenomen)` (art. 2.13, BP 2027 art. LXIA). -/
theorem belasting_monotone : Monotone (belasting pAangenomen) := by
  intro x y h
  rw [belasting_aangenomen_eq, belasting_aangenomen_eq]
  simp only [pct, max_def]
  split_ifs <;> linarith

/-- The box 3 tax has no jump anywhere, also not at € 60.000 or at nil.
`Continuous (belasting pAangenomen)` on `ℚ` (art. 2.13: kolom III, € 21.300, is 35,5% of
€ 60.000). -/
theorem belasting_continuous : Continuous (belasting pAangenomen) := by
  have h : belasting pAangenomen = fun x => pct 35.5 * max 0 x + pct 3 * max 0 (x - 60000) :=
    funext belasting_aangenomen_eq
  rw [h]
  exact (continuous_const.mul (continuous_const.max continuous_id)).add
    (continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const)))

/-- Each extra euro of taxable income costs between nil and 38,5 cents of box 3 tax.
For all `x ≤ y`: `0 ≤ belasting pAangenomen y − belasting pAangenomen x ≤ 38,5% · (y − x)`
(art. 2.13, BP 2027 art. LXIA). -/
theorem belasting_increase_le {x y : Euro} (h : x ≤ y) :
    0 ≤ belasting pAangenomen y - belasting pAangenomen x ∧
      belasting pAangenomen y - belasting pAangenomen x ≤ pct 38.5 * (y - x) := by
  rw [belasting_aangenomen_eq, belasting_aangenomen_eq]
  simp only [pct, max_def]
  constructor <;> split_ifs <;> linarith

/-- Above € 60.000 of taxable income every extra euro costs exactly 38,5 cents.
For all `x ≥ 60.000` and `d ≥ 0`: `belasting pAangenomen (x + d) = belasting pAangenomen x +
38,5% · d` (art. 2.13, second row, BP 2027 art. LXIA). -/
theorem marginal_rate_above_60000 {x d : Euro} (hx : 60000 ≤ x) (hd : 0 ≤ d) :
    belasting pAangenomen (x + d) = belasting pAangenomen x + pct 38.5 * d := by
  rw [belasting_aangenomen_eq, belasting_aangenomen_eq,
    max_eq_right (by linarith : (0 : ℚ) ≤ x + d), max_eq_right (by linarith : (0 : ℚ) ≤ x),
    max_eq_right (by linarith : (0 : ℚ) ≤ x + d - 60000),
    max_eq_right (by linarith : (0 : ℚ) ≤ x - 60000)]
  simp only [pct]
  ring

/-- Between nil and € 60.000 of taxable income every extra euro costs exactly 35,5 cents.
For all `0 ≤ x`, `0 ≤ d` with `x + d ≤ 60.000`: `belasting pAangenomen (x + d) =
belasting pAangenomen x + 35,5% · d` (art. 2.13, first row, BP 2027 art. LXIA). -/
theorem marginal_rate_below_60000 {x d : Euro} (hx : 0 ≤ x) (hd : 0 ≤ d) (h : x + d ≤ 60000) :
    belasting pAangenomen (x + d) = belasting pAangenomen x + pct 35.5 * d := by
  rw [belasting_aangenomen_eq, belasting_aangenomen_eq,
    max_eq_right (by linarith : (0 : ℚ) ≤ x + d), max_eq_right hx,
    max_eq_left (by linarith : x + d - 60000 ≤ 0), max_eq_left (by linarith : x - 60000 ≤ 0)]
  simp only [pct]
  ring

/-- Within one year, a higher result never lowers your box 3 tax and the tax has no jump at
€ 1.800, at nil or at the bracket, whatever losses you carry in.
For every `c ≥ 0`, `r ↦ (jaar pAangenomen ⟨c⟩ r).1` is monotone and continuous on `ℚ` (art. 5.2
lid 1, 5.40, 5.1, 5.67 lid 1, 2.13). -/
theorem year_tax_monotone_continuous {c : Euro} (hc : 0 ≤ c) :
    Monotone (fun r => (jaar pAangenomen ⟨c⟩ r).1) ∧
      Continuous (fun r => (jaar pAangenomen ⟨c⟩ r).1) := by
  have h : (fun r => (jaar pAangenomen ⟨c⟩ r).1) = fun r => belasting pAangenomen (r - 1800 - c) :=
    funext fun r => by rw [jaar_aangenomen hc]
  rw [h]
  exact ⟨belasting_monotone.comp fun a b hab => show a - 1800 - c ≤ b - 1800 - c by linarith,
    belasting_continuous.comp ((continuous_id.sub continuous_const).sub continuous_const)⟩

/-- Once a year's result is € 61.800 above the losses you carry in, every extra euro of result
costs exactly 38,5 cents of box 3 tax that year.
For every `c ≥ 0`, `r ≥ 61.800 + c` and `d ≥ 0`: `(jaar pAangenomen ⟨c⟩ (r + d)).1 =
(jaar pAangenomen ⟨c⟩ r).1 + 38,5% · d` (art. 5.2 lid 1, 5.40, 5.1, 5.67 lid 1, 2.13). -/
theorem marginal_rate_of_result_above_bracket {c r d : Euro} (hc : 0 ≤ c) (hr : 61800 + c ≤ r)
    (hd : 0 ≤ d) :
    (jaar pAangenomen ⟨c⟩ (r + d)).1 = (jaar pAangenomen ⟨c⟩ r).1 + pct 38.5 * d := by
  rw [jaar_aangenomen hc, jaar_aangenomen hc,
    show r + d - 1800 - c = (r - 1800 - c) + d by ring]
  exact marginal_rate_above_60000 (by linarith) hd

/-! ## 2. No carry-back -/

/-- A loss in a later year never gives back box 3 tax of an earlier year: adding years never
lowers the total tax.
For every state `s` and lists `rs`, `rs'`: the first years' tax is unchanged,
`(overJaren pAangenomen s (rs ++ rs')).1 = (overJaren pAangenomen s rs).1 + (tax of the later
years)`, and so `(overJaren pAangenomen s rs).1 ≤ (overJaren pAangenomen s (rs ++ rs')).1`
(art. 5.67 lid 1: set-off only against «de inkomens uit sparen en beleggen van de volgende
kalenderjaren»). The first part holds by construction, because `overJaren` runs forward; the
inequality also needs every year's tax to be at least nil, which is the module's nil floor of
art. 2.13 (without it a later loss year would have a negative tax, `no_carry_back_needs_nil_floor`). -/
theorem later_years_never_lower_tax (s : Jaarstaat) (rs rs' : List Euro) :
    (overJaren pAangenomen s (rs ++ rs')).1 =
        (overJaren pAangenomen s rs).1 +
          (overJaren pAangenomen (overJaren pAangenomen s rs).2 rs').1 ∧
      (overJaren pAangenomen s rs).1 ≤ (overJaren pAangenomen s (rs ++ rs')).1 := by
  rw [overJaren_append]
  exact ⟨rfl, le_add_of_nonneg_right (overJaren_belasting_nonneg _ _)⟩

/-- A gain followed by an equal loss pays box 3 tax on the gain above € 1.800 although the two
years together earned nothing, and leaves the loss above € 500 for later years.
For every `G > 1.800`, from the start of the regime: `belastingOverJaren pAangenomen [G, −G] =
belasting pAangenomen (G − 1.800) > 0`, and the losses carried out are `G − 500` (art. 5.2 lid 1,
5.40, 5.65, 5.67 lid 1, 2.13; € 500 is the start-year threshold, used here also for the second
year). -/
theorem gain_then_loss_pays_tax {G : Euro} (hG : 1800 < G) :
    belastingOverJaren pAangenomen [G, -G] = belasting pAangenomen (G - 1800) ∧
      0 < belastingOverJaren pAangenomen [G, -G] ∧
      (overJaren pAangenomen ⟨0⟩ [G, -G]).2.teVerrekenenVerliezen = G - 500 := by
  have e1 := jaar_aangenomen_of_nonneg (by linarith : (0 : ℚ) ≤ G)
  have e2 := jaar_aangenomen_of_loss (le_refl (0 : ℚ)) (by linarith : (0 : ℚ) ≤ G)
  have hm : max 0 (G - 500) = G - 500 := max_eq_right (by linarith)
  have h : overJaren pAangenomen ⟨0⟩ [G, -G] = (belasting pAangenomen (G - 1800), ⟨G - 500⟩) := by
    simp only [overJaren, e1, e2, hm, add_zero, zero_add]
  rw [belastingOverJaren, h]
  exact ⟨rfl, belasting_aangenomen_pos (by linarith), rfl⟩

/-- The same loss and gain in the reverse order pay no box 3 tax at all: order matters.
For every `G ≥ 0`: `belastingOverJaren pAangenomen [−G, G] = 0`, and for `G ≥ 1.800` the losses
carried out are € 1.300 (the € 1.800 heffingsvrij resultaat is used first, art. 5.2 lid 1; the loss
above € 500 is set off against the rest, art. 5.65, 5.67 lid 1). The € 1.300 = 1.800 − 500 uses the
start-year figures in both years and the module's set-off up to nil (`verrekendVerlies`). -/
theorem loss_then_gain_pays_nil {G : Euro} (hG : 0 ≤ G) :
    belastingOverJaren pAangenomen [-G, G] = 0 ∧
      (1800 ≤ G → (overJaren pAangenomen ⟨0⟩ [-G, G]).2.teVerrekenenVerliezen = 1300) := by
  have e1 : jaar pAangenomen ⟨0⟩ (-G) = (0, ⟨max 0 (G - 500)⟩) := by
    rw [jaar_aangenomen_of_loss le_rfl hG, zero_add]
  have e2 := jaar_aangenomen (le_max_left 0 (G - 500)) G
  simp only [belastingOverJaren, overJaren, e1, e2, add_zero, zero_add]
  refine ⟨belasting_aangenomen_of_nonpos ?_, fun h => ?_⟩
  · simp only [max_def]; split_ifs <;> linarith
  · simp only [max_def]; split_ifs <;> linarith

/-- Crypto held directly (taxed on yearly accrual) that rises from € 50.000 to € 60.000 and falls
back pays € 2.911 and leaves € 9.500 of loss; falling first and rising back it pays nil and leaves
€ 1.300.
Results by art. 5.6 to 5.8 are +10.000 and −10.000; `belastingOverJaren pAangenomen` gives 2.911 =
35,5% · 8.200 against 0 (art. 5.2 lid 1, 5.65, 5.67 lid 1, 2.13; research notes section 6
item 3). Crypto held in an own wallet is not a financial instrument (nota 37 053 G), so it falls
under yearly accrual (art. 5.6 lid 3). Start-year € 1.800 and € 500 in both years. -/
theorem order_matters_crypto :
    resultaatBezittingenEnSchulden
        { saldoBegin := 50000, saldoEinde := 60000, stortingen := 0, onttrekkingen := 0,
          reguliereVoordelen := 0, verschuldigdeRente := 0 } = 10000 ∧
      resultaatBezittingenEnSchulden
        { saldoBegin := 60000, saldoEinde := 50000, stortingen := 0, onttrekkingen := 0,
          reguliereVoordelen := 0, verschuldigdeRente := 0 } = -10000 ∧
      (overJaren pAangenomen ⟨0⟩ [10000, -10000]).1 = 2911 ∧
      (overJaren pAangenomen ⟨0⟩ [10000, -10000]).2.teVerrekenenVerliezen = 9500 ∧
      (overJaren pAangenomen ⟨0⟩ [-10000, 10000]).1 = 0 ∧
      (overJaren pAangenomen ⟨0⟩ [-10000, 10000]).2.teVerrekenenVerliezen = 1300 := by
  decide +kernel

/-- The results of this section rest on the module's reading of art. 2.13 that a negative taxable
income costs nil: read literally without that floor, a loss year would give a negative tax of
35,5% of the loss, and a gain of € 1.800 to € 61.800 followed by an equal loss would come out
€ 639 below nil. (Under that reading the loss above € 500 would also still be carried forward by
art. 5.65, so the loss would count twice.)
For every `G ≥ 0`: `tabel tariefAangenomen (belastbaarInkomen (inkomen pAangenomen (−G) 0) 0) =
−35,5% · G`, and for `1.800 ≤ G ≤ 61.800`: `belasting pAangenomen (G − 1.800) + tabel
tariefAangenomen (belastbaarInkomen (inkomen pAangenomen (−G) 0) 0) = −639` (art. 2.13 as BP 2027
art. LXIA reads, reading 1 of the open question; art. 5.2 lid 1, 5.1). -/
theorem no_carry_back_needs_nil_floor {G : Euro} (hG : 0 ≤ G) :
    tabel tariefAangenomen (belastbaarInkomen (inkomen pAangenomen (-G) 0) 0) = -(pct 35.5 * G) ∧
      (1800 ≤ G → G ≤ 61800 →
        belasting pAangenomen (G - 1800) +
          tabel tariefAangenomen (belastbaarInkomen (inkomen pAangenomen (-G) 0) 0) = -639) := by
  have hi : belastbaarInkomen (inkomen pAangenomen (-G) 0) 0 = -G := by
    have hn : ¬ (0 < -G) := by linarith
    simp only [belastbaarInkomen, verrekendVerlies, inkomen, hn, ↓reduceIte, sub_zero,
      max_eq_left (by linarith : -G ≤ 0), min_self]
  have ht : tabel tariefAangenomen (-G) = -(pct 35.5 * G) := by
    have hle : -G ≤ (60000 : ℚ) := by linarith
    simp only [tabel, tariefAangenomen, hle, ↓reduceIte]
    ring
  rw [hi, ht]
  refine ⟨rfl, fun h1 h2 => ?_⟩
  rw [belasting_aangenomen_eq, max_eq_right (by linarith), max_eq_left (by linarith)]
  simp only [pct]
  ring

/-! ## 3. The € 500 threshold -/

/-- A year with a loss of at most € 500 changes nothing in your box 3 tax: no tax, and no loss to
carry.
For every `c ≥ 0` and `0 ≤ L ≤ 500`: `jaar pAangenomen ⟨c⟩ (−L) = (0, ⟨c⟩)` (art. 5.65: a loss
only «voor zover dit bedrag in absolute zin hoger is dan € 500»). Outside this model: the negative
inkomen uit sparen en beleggen of that year still enters the verzamelinkomen (art. 2.18 as amended
uses the inkomen, not the loss), which the module does not track. -/
theorem loss_up_to_500_changes_nothing {c L : Euro} (hc : 0 ≤ c) (hL : 0 ≤ L) (hL' : L ≤ 500) :
    jaar pAangenomen ⟨c⟩ (-L) = (0, ⟨c⟩) := by
  rw [jaar_aangenomen_of_loss hc hL, max_eq_left (by linarith : L - 500 ≤ 0), add_zero]

/-- A run of `n` years with the same loss `L` adds only the part above € 500 of each loss to the
losses you carry, and costs no tax.
For every `n`, `c ≥ 0`, `L ≥ 0` and later results `rs`:
`overJaren pAangenomen ⟨c⟩ (replicate n (−L) ++ rs) = overJaren pAangenomen ⟨c + n · max 0 (L −
500)⟩ rs` (art. 5.65, 5.67 lid 1). -/
theorem loss_years_add_part_above_500 (n : ℕ) {c L : Euro} (hc : 0 ≤ c) (hL : 0 ≤ L)
    (rs : List Euro) :
    overJaren pAangenomen ⟨c⟩ (List.replicate n (-L) ++ rs) =
      overJaren pAangenomen ⟨c + n * max 0 (L - 500)⟩ rs := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    have hc' : 0 ≤ c + max 0 (L - 500) := by positivity
    rw [List.replicate_succ, List.cons_append]
    simp only [overJaren, jaar_aangenomen_of_loss hc hL, ih hc', zero_add, Prod.mk.eta]
    congr 2
    push_cast
    ring

/-- Years with a loss of at most € 500 leave no trace in box 3: the tax and the losses afterwards
are as if those years had never happened.
For every `n`, `c ≥ 0`, `0 ≤ L ≤ 500` and `rs`: `overJaren pAangenomen ⟨c⟩ (replicate n (−L) ++
rs) = overJaren pAangenomen ⟨c⟩ rs` (art. 5.65, with the start-year € 500 in every year; the
verzamelinkomen effect of `loss_up_to_500_changes_nothing` is outside the model). -/
theorem small_loss_years_vanish (n : ℕ) {c L : Euro} (hc : 0 ≤ c) (hL : 0 ≤ L) (hL' : L ≤ 500)
    (rs : List Euro) :
    overJaren pAangenomen ⟨c⟩ (List.replicate n (-L) ++ rs) = overJaren pAangenomen ⟨c⟩ rs := by
  rw [loss_years_add_part_above_500 n hc hL, max_eq_left (by linarith : L - 500 ≤ 0), mul_zero,
    add_zero]

/-- After `n` years with a loss `L`, one gain that exactly offsets them is taxed as if
`n · min(L, 500)` of it were new income: up to € 500 of every loss year is lost for good.
For every `n` and `L ≥ 0`: `belastingOverJaren pAangenomen (replicate n (−L) ++ [n · L]) =
belasting pAangenomen (n · min L 500 − 1.800)`, although the results add up to nil (art. 5.2
lid 1, 5.40, 5.65, 5.67 lid 1, 2.13; start-year € 1.800 and € 500 in every year). -/
theorem losses_offset_by_one_gain (n : ℕ) {L : Euro} (hL : 0 ≤ L) :
    belastingOverJaren pAangenomen (List.replicate n (-L) ++ [n * L]) =
      belasting pAangenomen (n * min L 500 - 1800) := by
  have hm : (0 : ℚ) ≤ 0 + n * max 0 (L - 500) := by positivity
  simp only [belastingOverJaren, loss_years_add_part_above_500 n le_rfl hL, overJaren,
    jaar_aangenomen hm, add_zero]
  congr 1
  rcases le_total L 500 with h | h
  · rw [max_eq_left (by linarith : L - 500 ≤ 0), min_eq_left h]
    ring
  · rw [max_eq_right (by linarith : 0 ≤ L - 500), min_eq_right h]
    ring

/-- Four or more years with a loss of € 500, followed by one year with a gain of the same total,
pay box 3 tax although the total result is nil; three or fewer pay nil; ten such years cost
€ 1.136.
For every `n`: `0 < belastingOverJaren pAangenomen (replicate n (−500) ++ [n · 500]) ↔ 4 ≤ n`, and
for `n = 10` it is `1.136 = 35,5% · 3.200` (art. 5.65, 5.2 lid 1, 5.40, 2.13; research notes
section 6 item 4; start-year € 1.800 and € 500 in every year, so with indexed amounts the number
of years needed can differ). -/
theorem losses_of_500_offset_by_one_gain_pay_tax (n : ℕ) :
    (0 < belastingOverJaren pAangenomen (List.replicate n (-500 : Euro) ++ [(n : Euro) * 500]) ↔
        4 ≤ n) ∧
      belastingOverJaren pAangenomen (List.replicate 10 (-500 : Euro) ++ [5000]) = 1136 := by
  constructor
  · rw [losses_offset_by_one_gain n (by norm_num), min_self]
    constructor
    · intro h
      by_contra hn
      have h3 : n ≤ 3 := by omega
      have : (n : ℚ) ≤ 3 := by exact_mod_cast h3
      rw [belasting_aangenomen_of_nonpos (by linarith)] at h
      exact lt_irrefl _ h
    · intro hn
      apply belasting_aangenomen_pos
      have : (4 : ℚ) ≤ n := by exact_mod_cast hn
      linarith
  · decide +kernel

/-! ## 4. The heffingsvrij resultaat is per year -/

/-- If no year's result is above € 1.800, you never pay box 3 tax, whatever losses you carry.
For every list `rs` with every `r ≤ 1.800` and every `c ≥ 0`: `(overJaren pAangenomen ⟨c⟩ rs).1 =
0` (art. 5.2 lid 1, 5.40: the allowance reduces a positive result «voor zover» it is positive). -/
theorem small_results_pay_nil (rs : List Euro) (hrs : ∀ r ∈ rs, r ≤ 1800) {c : Euro}
    (hc : 0 ≤ c) : (overJaren pAangenomen ⟨c⟩ rs).1 = 0 := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    have hr : r ≤ 1800 := hrs r (by simp)
    have hrest : ∀ x ∈ rs, x ≤ 1800 := fun x hx => hrs x (by simp [hx])
    have hc' : (0 : ℚ) ≤ max 0 (c - max 0 (r - 1800)) + max 0 (-r - 500) := by positivity
    simp only [overJaren, jaar_aangenomen hc, ih hrest hc', add_zero]
    exact belasting_aangenomen_of_nonpos (by linarith)

/-- Finding: losses of € 500 alternating with gains of € 500 pay no box 3 tax, because each gain
stays under the € 1.800 heffingsvrij resultaat; the claim that offsetting € 500 losses always
leads to tax is false.
For every `n`: `belastingOverJaren pAangenomen (flatten (replicate n [−500, 500])) = 0` (art. 5.2
lid 1, 5.40, 5.65). -/
theorem alternating_losses_and_gains_of_500_pay_nil (n : ℕ) :
    belastingOverJaren pAangenomen (List.replicate n [(-500 : Euro), 500]).flatten = 0 := by
  refine small_results_pay_nil _ (fun r hr => ?_) le_rfl
  simp only [List.mem_flatten, List.mem_replicate] at hr
  obtain ⟨l, ⟨_, rfl⟩, hr⟩ := hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> norm_num

/-- The heffingsvrij resultaat cannot be saved up: two years of € 1.800 pay nil, but € 3.600 in
one year and nil in the other pay € 639, in either order.
`belastingOverJaren pAangenomen [1.800, 1.800] = 0`, `[3.600, 0]` and `[0, 3.600]` give `639 =
35,5% · 1.800` (art. 5.2 lid 1, 5.40, 2.13; start-year € 1.800 in both years: with an indexed
second-year allowance `[0, 3.600]` would pay a little less). -/
theorem allowance_cannot_be_carried :
    belastingOverJaren pAangenomen [1800, 1800] = 0 ∧
      belastingOverJaren pAangenomen [3600, 0] = 639 ∧
      belastingOverJaren pAangenomen [0, 3600] = 639 := by
  decide +kernel

/-- Moving `a` euros of result from one year of € 1.800 to another costs 35,5 cents per euro moved.
For every `0 ≤ a ≤ 1.800`: `belastingOverJaren pAangenomen [1.800 + a, 1.800 − a] = 35,5% · a`
(art. 5.2 lid 1, 5.40, 2.13; start-year € 1.800 in both years). -/
theorem shifting_result_between_years_costs {a : Euro} (ha : 0 ≤ a) (ha' : a ≤ 1800) :
    belastingOverJaren pAangenomen [1800 + a, 1800 - a] = pct 35.5 * a := by
  simp only [belastingOverJaren, overJaren,
    jaar_aangenomen_of_nonneg (by linarith : (0 : ℚ) ≤ 1800 + a),
    jaar_aangenomen_of_nonneg (by linarith : (0 : ℚ) ≤ 1800 - a), add_zero]
  rw [belasting_aangenomen_of_nonpos (by linarith : (1800 - a - 1800 : ℚ) ≤ 0), add_zero,
    belasting_aangenomen_eq, max_eq_right (by linarith : (0 : ℚ) ≤ 1800 + a - 1800),
    max_eq_left (by linarith : (1800 + a - 1800 - 60000 : ℚ) ≤ 0)]
  simp only [pct]
  ring

/-- Putting two years' non-negative results into one year never lowers your box 3 tax: you lose
one € 1.800 allowance and may reach the 38,5% bracket.
For all `a, b ≥ 0`: `belastingOverJaren pAangenomen [a, b] ≤ belastingOverJaren pAangenomen
[a + b, 0]` (art. 5.2 lid 1, 5.40, 2.13). Not true with a negative result: `[5.000, −5.000]` pays
€ 1.136 and `[0, 0]` nil (`gain_then_loss_pays_tax`). -/
theorem bunching_never_lowers_tax {a b : Euro} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    belastingOverJaren pAangenomen [a, b] ≤ belastingOverJaren pAangenomen [a + b, 0] := by
  simp only [belastingOverJaren, overJaren, jaar_aangenomen_of_nonneg ha,
    jaar_aangenomen_of_nonneg hb, jaar_aangenomen_of_nonneg (add_nonneg ha hb),
    jaar_aangenomen_of_nonneg (le_refl (0 : ℚ)), add_zero]
  rw [belasting_aangenomen_of_nonpos (by norm_num : (0 : ℚ) - 1800 ≤ 0), add_zero,
    belasting_aangenomen_eq, belasting_aangenomen_eq, belasting_aangenomen_eq]
  simp only [pct, max_def]
  split_ifs <;> linarith

/-- Bunching costs real money: € 18.000 realised in one year costs € 5.751, € 1.800 in each of ten
years costs nil; € 123.600 in one year costs € 45.093, € 61.800 in each of two years € 42.600.
Exact values of `belastingOverJaren pAangenomen` (art. 5.2 lid 1, 5.40, 2.13; research notes section
6 items 5 and 6; start-year € 1.800 in every year). -/
theorem bunching_examples :
    belastingOverJaren pAangenomen [18000] = 5751 ∧
      belastingOverJaren pAangenomen (List.replicate 10 1800) = 0 ∧
      belastingOverJaren pAangenomen [123600] = 45093 ∧
      belastingOverJaren pAangenomen [61800, 61800] = 42600 := by
  decide +kernel

/-! ## 5. Accrual against cash -/

/-- An asset taxed on yearly accrual (crypto held directly, a claim) that rises in value costs box 3
tax although it paid you nothing.
For every start value `V` and value rise `A > 1.800`, no deposits, withdrawals or regular benefits,
and no carried losses: the year's tax is `belasting pAangenomen (A − 1.800) > 0` (art. 5.6, 5.8
lid 1, 5.2 lid 1, 5.40, 2.13). -/
theorem accrual_gain_taxed_without_cash (V : Euro) {A : Euro} (hA : 1800 < A) :
    (jaar pAangenomen ⟨0⟩ (resultaatBezittingenEnSchulden
        { saldoBegin := V, saldoEinde := V + A, stortingen := 0, onttrekkingen := 0,
          reguliereVoordelen := 0, verschuldigdeRente := 0 })).1 =
        belasting pAangenomen (A - 1800) ∧
      0 < belasting pAangenomen (A - 1800) := by
  have hr : resultaatBezittingenEnSchulden
      { saldoBegin := V, saldoEinde := V + A, stortingen := 0, onttrekkingen := 0,
        reguliereVoordelen := 0, verschuldigdeRente := 0 } = A := by
    simp only [resultaatBezittingenEnSchulden, vermogensaanwas]
    ring
  rw [hr, jaar_aangenomen_of_nonneg (by linarith)]
  exact ⟨rfl, belasting_aangenomen_pos (by linarith)⟩

/-- On assets taxed on yearly accrual the tax can be any multiple of the cash the year paid you.
For every start value `V`, every multiple `M` and every cash amount `k > 0` (interest credited to
the account, counted as a deposit as in MvT example 3), there is a value rise `A ≥ 0` with
`M · k < (jaar pAangenomen ⟨0⟩ (resultaatBezittingenEnSchulden b)).1`, where `b` has regular
benefits `k` (art. 5.6, 5.7 lid 1, 5.8 lid 1, 5.2 lid 1, 2.13). The witness is
`A = 1.800 + 3 · max 0 (M · k)`. The multiple is of cash only: the tax never exceeds 38,5% of the
full return `k + A` (`belasting_aangenomen_bounds`). -/
theorem accrual_tax_per_euro_of_cash_unbounded (V M : Euro) {k : Euro} (hk : 0 < k) :
    ∃ A : Euro, 0 ≤ A ∧
      M * k < (jaar pAangenomen ⟨0⟩ (resultaatBezittingenEnSchulden
        { saldoBegin := V, saldoEinde := V + A + k, stortingen := k, onttrekkingen := 0,
          reguliereVoordelen := k, verschuldigdeRente := 0 })).1 := by
  have hm0 : 0 ≤ max 0 (M * k) := le_max_left _ _
  have hm1 : M * k ≤ max 0 (M * k) := le_max_right _ _
  refine ⟨1800 + 3 * max 0 (M * k), by positivity, ?_⟩
  have hr : resultaatBezittingenEnSchulden
      { saldoBegin := V, saldoEinde := V + (1800 + 3 * max 0 (M * k)) + k, stortingen := k,
        onttrekkingen := 0, reguliereVoordelen := k, verschuldigdeRente := 0 } =
        k + (1800 + 3 * max 0 (M * k)) := by
    simp only [resultaatBezittingenEnSchulden, vermogensaanwas]
    ring
  rw [hr, jaar_aangenomen_of_nonneg (by linarith)]
  have hb := (belasting_aangenomen_bounds (k + (1800 + 3 * max 0 (M * k)) - 1800)).1
  rw [max_eq_right (by linarith)] at hb
  simp only [pct] at hb
  show M * k < belasting pAangenomen (k + (1800 + 3 * max 0 (M * k)) - 1800)
  linarith

/-- A wallet that rises from € 100.000 to € 150.000 and pays € 10 of interest costs € 17.114,55 of
box 3 tax, 1.711 times the cash received.
Exact value of the year's tax: `35,5% · (50.010 − 1.800)` (art. 5.6 to 5.8, 5.2 lid 1, 2.13). -/
theorem accrual_tax_far_above_cash :
    (jaar pAangenomen ⟨0⟩ (resultaatBezittingenEnSchulden
        { saldoBegin := 100000, saldoEinde := 150010, stortingen := 10, onttrekkingen := 0,
          reguliereVoordelen := 10, verschuldigdeRente := 0 })).1 = 17114.55 ∧
      (1711 : ℚ) * 10 < 17114.55 := by
  decide +kernel

/-- A property kept for your own use (a holiday home) worth more than about € 53.731 costs box 3
tax in a year through the vastgoedbijtelling, although it pays you nothing.
For every value `W` with `3,35% · W > 1.800` (so `W > 3.600.000 / 67 ≈ 53.731,34`), owned all
year, not let, no rent and no sale, no costs and no carried losses: the year's tax is
`belasting pAangenomen (3,35% · W − 1.800) > 0` (art. 5.15 lid 1, 2 and 6, 5.19 lid 1, 5.2 lid 1,
2.13; for a home `W` is the WOZ value of art. 5.20 lid 2). -/
theorem own_use_real_estate_taxed_without_cash {W : Euro} (hW : 1800 < pct 3.35 * W) :
    (jaar pAangenomen ⟨0⟩ (resultaat 0 (resultaatOnroerendeZaak pAangenomen
        { waarde := W, dagenInJaar := 365, dagenInBezitNietInAanbouw := 365,
          reguliereVoordelen := 0, verhuurdNagenoegGeheel := false,
          vervreemdingsvoordeel := 0 }) 0 0)).1 =
        belasting pAangenomen (pct 3.35 * W - 1800) ∧
      0 < belasting pAangenomen (pct 3.35 * W - 1800) := by
  have hv : resultaat 0 (resultaatOnroerendeZaak pAangenomen
        { waarde := W, dagenInJaar := 365, dagenInBezitNietInAanbouw := 365,
          reguliereVoordelen := 0, verhuurdNagenoegGeheel := false,
          vervreemdingsvoordeel := 0 }) 0 0 = pct 3.35 * W := by
    have hvb : vastgoedbijtelling pAangenomen
        { waarde := W, dagenInJaar := 365, dagenInBezitNietInAanbouw := 365,
          reguliereVoordelen := 0, verhuurdNagenoegGeheel := false,
          vervreemdingsvoordeel := 0 } = pct 3.35 * W := by
      simp [vastgoedbijtelling, pAangenomen]
    have hn : ¬ (pct 3.35 * W < 0) := by simp only [not_lt]; linarith
    simp only [resultaat, resultaatOnroerendeZaak, reguliereVoordelenDanWelVastgoedbijtelling, hvb,
      Bool.false_eq_true, false_or, hn, ↓reduceIte]
    ring
  rw [hv, jaar_aangenomen_of_nonneg (by linarith)]
  exact ⟨rfl, belasting_aangenomen_pos (by linarith)⟩

/-! ## 6. Against the 2026 forfait -/

/-- In 2026, with or without the tegenbewijsregeling, your box 3 income is between nil and the
deemed voordeel.
`0 ≤ v → 0 ≤ inkomenVoorPersoonsgebondenAftrek v w ≤ v` for every `w` (Wet IB 2001 art. 5.25 lid 1
and 2). -/
theorem income_2026_at_most_deemed_benefit (v : Euro) (hv : 0 ≤ v) (w : Option Euro) :
    0 ≤ Box3.inkomenVoorPersoonsgebondenAftrek v w ∧ Box3.inkomenVoorPersoonsgebondenAftrek v w ≤ v := by
  cases w with
  | none => exact ⟨hv, le_rfl⟩
  | some w =>
    simp only [Box3.inkomenVoorPersoonsgebondenAftrek, Box3.werkelijkRendementTenMinsteNihil]
    by_cases h : max 0 w < v
    · simp only [h, ↓reduceIte]
      exact ⟨le_max_left _ _, h.le⟩
    · simp only [h, ↓reduceIte]
      exact ⟨hv, le_rfl⟩

/-- In 2026, savings alone above the € 59.357 heffingvrij vermogen give a deemed benefit equal to
the bank percentage times the excess: 1,37% with the percentage the statute text holds now.
`voordeelUitSparenEnBeleggen p2026Wettekst ⟨B, 0, 0⟩ = 1,37% · (B − 59.357)` for `B > 59.357`
(Wet IB 2001 art. 5.2 lid 1 and 2, 5.3, 5.5). The 1,37% is the final 2025 percentage left in art. 5.2
lid 2 (Stcrt. 2026, 3708); the final 2026 bank percentage was not set on 19 December 2026 (the
Belastingdienst uses 1,28% provisionally). -/
theorem deemed_benefit_2026_savings_only {B : Euro} (hB : 59357 < B) :
    Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst
        { banktegoeden := B, overigeBezittingen := 0, schulden := 0 } =
      pct 1.37 * (B - 59357) := by
  have h0 : max (0 : ℚ) (0 - 3800) = 0 := by norm_num
  simp only [Box3.voordeelUitSparenEnBeleggen, Box3.effectiefRendementspercentage, Box3.rendement,
    Box3.rendementsgrondslag, Box3.grondslagSparenEnBeleggen, Box3.schuldenInAanmerking,
    Box3.schuldendrempelVan, Box3.heffingvrijVermogenVan, voorZoverMeerDan, Box3.p2026Wettekst,
    h0, mul_zero, add_zero, sub_zero]
  have hBpos : (0 : ℚ) < B := by linarith
  rw [max_eq_right (by simp only [pct]; positivity), max_eq_right (by linarith), mul_div_assoc,
    div_self hBpos.ne', mul_one]

/-- In 2026, other assets alone (shares, crypto) give a deemed benefit of 6% of the part above
the € 59.357 heffingvrij vermogen.
`voordeelUitSparenEnBeleggen p2026Wettekst ⟨0, O, 0⟩ = 6% · max 0 (O − 59.357)` (Wet IB 2001
art. 5.2 lid 1 and 2, 5.3, 5.5). -/
theorem deemed_benefit_2026_other_assets_only {O : Euro} (hO : 0 ≤ O) :
    Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst
        { banktegoeden := 0, overigeBezittingen := O, schulden := 0 } =
      pct 6 * max 0 (O - 59357) := by
  have h0 : max (0 : ℚ) (0 - 3800) = 0 := by norm_num
  simp only [Box3.voordeelUitSparenEnBeleggen, Box3.effectiefRendementspercentage, Box3.rendement,
    Box3.rendementsgrondslag, Box3.grondslagSparenEnBeleggen, Box3.schuldenInAanmerking,
    Box3.schuldendrempelVan, Box3.heffingvrijVermogenVan, voorZoverMeerDan, Box3.p2026Wettekst,
    h0, mul_zero, zero_add, sub_zero]
  rcases eq_or_lt_of_le hO with h | h
  · subst h
    simp
  · rw [max_eq_right (by simp only [pct]; positivity), mul_div_assoc, div_self h.ne', mul_one]

/-- For the same wealth and return the new box 3 can tax more than the 2026 forfait: crypto of
€ 100.000 that rises to € 120.000 costs € 6.461 under the new regime and € 877,89 under the 2026
forfait, also when the 2026 tegenbewijsregeling is invoked.
New: `jaar pAangenomen ⟨0⟩` on the accrual result 20.000 gives 6.461 (art. 5.8, 5.2 lid 1, 2.13 BP
2027). 2026: 36% · 6% · (100.000 − 59.357) = 877,8888 under `p2026Wettekst` (Wet IB 2001 art. 2.13,
5.2, 5.5); the actual return 20.000 is above the voordeel, so art. 5.25 changes nothing. Only the
settled 2026 figure of 6% enters, so the open 2026 bank percentage does not matter here. -/
theorem new_regime_taxes_more_instance :
    (jaar pAangenomen ⟨0⟩ (resultaatBezittingenEnSchulden
        { saldoBegin := 100000, saldoEinde := 120000, stortingen := 0, onttrekkingen := 0,
          reguliereVoordelen := 0, verschuldigdeRente := 0 })).1 = 6461 ∧
      Box3.belastingBox3 Box3.p2026Wettekst (Box3.belastbaarInkomenSparenEnBeleggen
        (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst
          { banktegoeden := 0, overigeBezittingen := 100000, schulden := 0 }) none 0) =
        877.8888 ∧
      Box3.belastingBox3 Box3.p2026Wettekst (Box3.belastbaarInkomenSparenEnBeleggen
        (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst
          { banktegoeden := 0, overigeBezittingen := 100000, schulden := 0 })
        (some (Box3.werkelijkRendement
          { reguliereVoordelen := 0, negatieveReguliereVoordelen := 0, saldoBegin := 100000,
            saldoEinde := 120000, stortingen := 0, onttrekkingen := 0 })) 0) = 877.8888 := by
  decide +kernel

/-- For the same wealth and return the new box 3 can tax less than the 2026 forfait: € 100.000 of
savings earning € 1.000 interest costs nil under the new regime and € 200,45 under the 2026 forfait
(statute text, 1,37%; € 187,28 with the provisional 1,28%), also with the tegenbewijsregeling.
New: result 1.000 is below € 1.800 (art. 5.2 lid 1, 5.40). 2026: 36% · 1,37% · 40.643 =
200,451276 (`p2026Wettekst`) and 36% · 1,28% · 40.643 = 187,282944 (`p2026Voorlopig`); the actual
return 1.000 is above the voordeel, so art. 5.25 changes nothing. The interest is credited to the
account and counted as a deposit, as in MvT example 3. -/
theorem new_regime_taxes_less_instance :
    (jaar pAangenomen ⟨0⟩ (resultaatBezittingenEnSchulden
        { saldoBegin := 100000, saldoEinde := 101000, stortingen := 1000, onttrekkingen := 0,
          reguliereVoordelen := 1000, verschuldigdeRente := 0 })).1 = 0 ∧
      Box3.belastingBox3 Box3.p2026Wettekst (Box3.belastbaarInkomenSparenEnBeleggen
        (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst
          { banktegoeden := 100000, overigeBezittingen := 0, schulden := 0 })
        (some (Box3.werkelijkRendement
          { reguliereVoordelen := 1000, negatieveReguliereVoordelen := 0, saldoBegin := 100000,
            saldoEinde := 101000, stortingen := 1000, onttrekkingen := 0 })) 0) = 200.451276 ∧
      Box3.belastingBox3 Box3.p2026Voorlopig (Box3.belastbaarInkomenSparenEnBeleggen
        (Box3.voordeelUitSparenEnBeleggen Box3.p2026Voorlopig
          { banktegoeden := 100000, overigeBezittingen := 0, schulden := 0 })
        (some (Box3.werkelijkRendement
          { reguliereVoordelen := 1000, negatieveReguliereVoordelen := 0, saldoBegin := 100000,
            saldoEinde := 101000, stortingen := 1000, onttrekkingen := 0 })) 0) = 187.282944 := by
  decide +kernel

/-- Savers above the 2026 heffingvrij vermogen whose interest is at most € 1.800 pay box 3 tax in
2026 (also with the tegenbewijsregeling) but none under the new regime.
For every savings balance `B > 59.357` and interest `0 < r ≤ 1.800` (credited and counted as a
deposit): the new-regime tax is 0, and the 2026 tax under `p2026Wettekst` is positive both without
and with the tegenbewijsregeling (new: art. 5.2 lid 1, 5.40; 2026: Wet IB 2001 art. 2.13, 5.1, 5.2,
5.5, 5.25 lid 1 and 2). The 2026 part is stated for the 1,37% now in the statute text; the proof
only uses that the bank percentage is positive. -/
theorem savings_taxed_in_2026_not_in_new_regime {B r : Euro} (hB : 59357 < B) (hr0 : 0 < r)
    (hr : r ≤ 1800) :
    (jaar pAangenomen ⟨0⟩ (resultaatBezittingenEnSchulden
        { saldoBegin := B, saldoEinde := B + r, stortingen := r, onttrekkingen := 0,
          reguliereVoordelen := r, verschuldigdeRente := 0 })).1 = 0 ∧
      0 < Box3.belastingBox3 Box3.p2026Wettekst (Box3.belastbaarInkomenSparenEnBeleggen
        (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst
          { banktegoeden := B, overigeBezittingen := 0, schulden := 0 }) none 0) ∧
      0 < Box3.belastingBox3 Box3.p2026Wettekst (Box3.belastbaarInkomenSparenEnBeleggen
        (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst
          { banktegoeden := B, overigeBezittingen := 0, schulden := 0 })
        (some (Box3.werkelijkRendement
          { reguliereVoordelen := r, negatieveReguliereVoordelen := 0, saldoBegin := B,
            saldoEinde := B + r, stortingen := r, onttrekkingen := 0 })) 0) := by
  have hres : resultaatBezittingenEnSchulden
      { saldoBegin := B, saldoEinde := B + r, stortingen := r, onttrekkingen := 0,
        reguliereVoordelen := r, verschuldigdeRente := 0 } = r := by
    simp only [resultaatBezittingenEnSchulden, vermogensaanwas]
    ring
  have hw : Box3.werkelijkRendement
      { reguliereVoordelen := r, negatieveReguliereVoordelen := 0, saldoBegin := B,
        saldoEinde := B + r, stortingen := r, onttrekkingen := 0 } = r := by
    simp only [Box3.werkelijkRendement, Box3.vermogensaanwas]
    ring
  have hvpos : 0 < pct 1.37 * (B - 59357) := by
    simp only [pct]
    have : 0 < B - 59357 := by linarith
    positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hres, jaar_aangenomen_of_nonneg hr0.le]
    exact belasting_aangenomen_of_nonpos (by linarith)
  · simp only [Box3.belastingBox3, Box3.belastbaarInkomenSparenEnBeleggen,
      Box3.inkomenVoorPersoonsgebondenAftrek, verminderdTotNihil, sub_zero, deemed_benefit_2026_savings_only hB]
    rw [max_eq_right hvpos.le]
    simp only [Box3.p2026Wettekst, pct] at hvpos ⊢
    positivity
  · simp only [Box3.belastingBox3, Box3.belastbaarInkomenSparenEnBeleggen,
      Box3.inkomenVoorPersoonsgebondenAftrek, Box3.werkelijkRendementTenMinsteNihil,
      verminderdTotNihil, sub_zero, deemed_benefit_2026_savings_only hB, hw, max_eq_right hr0.le]
    split_ifs
    · rw [max_eq_right hr0.le]
      simp only [Box3.p2026Wettekst, pct]
      positivity
    · rw [max_eq_right hvpos.le]
      simp only [Box3.p2026Wettekst, pct] at hvpos ⊢
      positivity

/-- Whatever your wealth, a value rise of more than € 1.800 plus a tenth of that wealth costs more
tax under the new box 3 than under the 2026 forfait, with or without the tegenbewijsregeling.
For every `O ≥ 0` held as other assets (crypto held directly: accrual in the new regime, «overige
bezittingen» in 2026), every rise `A > 1.800 + O / 10` and every tegenbewijs claim `w`: the 2026
tax under `p2026Wettekst` is below the new-regime tax of the year (2026 tax ≤ 36% · 6% · O; new tax
≥ 35,5% · (A − 1.800); new: art. 5.8, 5.2 lid 1, 2.13 BP 2027; 2026: Wet IB 2001 art. 2.13, 5.1,
5.2, 5.5, 5.25). Only the settled 2026 figure of 6% enters. The bound `O / 10` is sufficient, not
the break-even. -/
theorem large_gain_taxed_more_in_new_regime {O A : Euro} (hO : 0 ≤ O) (hA : 1800 + O / 10 < A)
    (w : Option Euro) :
    Box3.belastingBox3 Box3.p2026Wettekst (Box3.belastbaarInkomenSparenEnBeleggen
        (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst
          { banktegoeden := 0, overigeBezittingen := O, schulden := 0 }) w 0) <
      (jaar pAangenomen ⟨0⟩ (resultaatBezittingenEnSchulden
        { saldoBegin := O, saldoEinde := O + A, stortingen := 0, onttrekkingen := 0,
          reguliereVoordelen := 0, verschuldigdeRente := 0 })).1 := by
  have hres : resultaatBezittingenEnSchulden
      { saldoBegin := O, saldoEinde := O + A, stortingen := 0, onttrekkingen := 0,
        reguliereVoordelen := 0, verschuldigdeRente := 0 } = A := by
    simp only [resultaatBezittingenEnSchulden, vermogensaanwas]
    ring
  have hv0 : 0 ≤ pct 6 * max 0 (O - 59357) := by simp only [pct]; positivity
  have hvle : pct 6 * max 0 (O - 59357) ≤ pct 6 * O := by
    simp only [pct, max_def]; split_ifs <;> linarith
  obtain ⟨hi0, hi1⟩ := income_2026_at_most_deemed_benefit _ hv0 w
  rw [hres, jaar_aangenomen_of_nonneg (by linarith)]
  have hb := (belasting_aangenomen_bounds (A - 1800)).1
  rw [max_eq_right (by linarith)] at hb
  simp only [Box3.belastingBox3, Box3.belastbaarInkomenSparenEnBeleggen, verminderdTotNihil,
    sub_zero, deemed_benefit_2026_other_assets_only hO]
  rw [max_eq_right hi0]
  simp only [Box3.p2026Wettekst, pct] at hb hvle hi1 ⊢
  nlinarith

end NlTax.Theorems.WerkelijkRendement
