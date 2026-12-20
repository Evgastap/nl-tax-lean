import NlTax.Box3.WerkelijkRendement
import NlTax.Theorems.Box3

/-!
# Theorems: the future box 3 (Wet werkelijk rendement box 3)

Not in force: adopted by the Eerste Kamer on 15 December 2026, not found in the Staatsblad, intended
for 1 January 2029. The figures are the adopted ones (`pAangenomen`): heffingsvrij resultaat
€ 1.800, loss threshold € 500, and 35,5% up to € 60.000 of taxable income and 38,5% above. Every
year is one of a single person without persoonsgebonden aftrek. "The new box 3" below means this
law.

In this file
1. The rate: no jump at € 60.000, and what an extra euro costs.
2. No set-off backwards: a gain and then an equal loss pays tax, the other order pays nothing.
3. The € 500 threshold: up to € 500 of every loss year is lost for good.
4. The heffingsvrij resultaat counts per year, so gains in one year cost more than gains spread out.
5. Tax on gains that paid no cash.
6. The new box 3 against the 2026 forfait: it can cost more or less.

Left out: indexation. The law indexes the € 1.800 and the € 500 from the year after the start year;
results over several years use the same amounts in every year.

A claim that turns out to be false
* "Offsetting € 500 losses with gains always leads to tax." Losses of € 500 that alternate with
  gains of € 500 pay nothing (`alternating_losses_and_gains_of_500_pay_nil`). Four or more such loss
  years offset by one gain do pay tax (`losses_of_500_offset_by_one_gain_pay_tax`).

Open legal questions behind these results
* No tax on a negative taxable income: the text no longer says so. All of section 2 rests on it
  (`no_carry_back_needs_nil_floor`).
* Set-off of carried losses stops at nil (`verrekendVerlies`): the figures for carried losses rest
  on it.
* The 2026 bank percentage is not final. The 1,37% of `Box3.p2026Wettekst` is the final 2025 figure
  still in the statute text; the Belastingdienst provisionally uses 1,28%.
-/

namespace NlTax.Theorems.WerkelijkRendement

open NlTax NlTax.WerkelijkRendement

/-! ## Helpers -/

/-- The adopted table as one formula: 35,5% of the positive taxable income plus 3% of the part above
€ 60.000. -/
lemma belasting_aangenomen_eq (x : Euro) :
    belasting pAangenomen x = pct 35.5 * max 0 x + pct 3 * max 0 (x - 60000) := by
  simp only [belasting, tabel, pAangenomen, tariefAangenomen, pct, max_def]
  split_ifs <;> linarith

/-- A taxable income of nil or less costs no tax. -/
lemma belasting_aangenomen_of_nonpos {x : Euro} (hx : x ≤ 0) : belasting pAangenomen x = 0 := by
  rw [belasting_aangenomen_eq, max_eq_left hx, max_eq_left (by linarith)]
  simp

/-- A positive taxable income costs some tax. -/
lemma belasting_aangenomen_pos {x : Euro} (hx : 0 < x) : 0 < belasting pAangenomen x := by
  rw [belasting_aangenomen_eq, max_eq_right hx.le]
  have := le_max_left 0 (x - 60000)
  simp only [pct]
  linarith

/-- A year's tax written out, for any parameters and carried losses `c ≥ 0`: the table on
`r − heffingsvrijResultaat − c`. It does not depend on whether set-off stops at nil. -/
lemma jaar_belasting_eq (p : Parameters) (hH : 0 ≤ p.heffingsvrijResultaat) {c : Euro}
    (hc : 0 ≤ c) (r : Euro) :
    (jaar p ⟨c⟩ r).1 = belasting p (r - p.heffingsvrijResultaat - c) := by
  simp only [jaar, jaarInkomen, belasting, belastbaarInkomen, verrekendVerlies, inkomen,
    verminderdTotNihil, sub_zero]
  congr 1
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- The losses carried out of a year written out: the carried losses not used, plus the part of this
year's loss above the threshold. -/
lemma jaar_staat_eq (p : Parameters) (hH : 0 ≤ p.heffingsvrijResultaat)
    (hD : 0 ≤ p.verliesdrempel) {c : Euro} (hc : 0 ≤ c) (r : Euro) :
    (jaar p ⟨c⟩ r).2 =
      ⟨max 0 (c - max 0 (r - p.heffingsvrijResultaat)) + max 0 (-r - p.verliesdrempel)⟩ := by
  simp only [jaar, jaarInkomen, nieuwVerlies, voorZoverMeerDan, verrekendVerlies, inkomen,
    verminderdTotNihil, sub_zero, Jaarstaat.mk.injEq, max_def, min_def]
  split_ifs <;> linarith

/-- `jaar_belasting_eq` and `jaar_staat_eq` with the adopted figures. -/
lemma jaar_aangenomen {c : Euro} (hc : 0 ≤ c) (r : Euro) :
    jaar pAangenomen ⟨c⟩ r =
      (belasting pAangenomen (r - 1800 - c),
        ⟨max 0 (c - max 0 (r - 1800)) + max 0 (-r - 500)⟩) :=
  Prod.ext (jaar_belasting_eq pAangenomen (by norm_num [pAangenomen]) hc r)
    (jaar_staat_eq pAangenomen (by norm_num [pAangenomen]) (by norm_num [pAangenomen]) hc r)

/-- A year with a result `r ≥ 0` and no carried losses: the table on `r − 1.800`, and no loss. -/
lemma jaar_aangenomen_of_nonneg {r : Euro} (hr : 0 ≤ r) :
    jaar pAangenomen ⟨0⟩ r = (belasting pAangenomen (r - 1800), ⟨0⟩) := by
  rw [jaar_aangenomen le_rfl]
  refine Prod.ext (by simp) (congrArg Jaarstaat.mk ?_)
  simp only [max_def]
  split_ifs <;> linarith

/-- A year with a loss `L ≥ 0`: no tax, and the part of the loss above € 500 joins the carried
losses. -/
lemma jaar_aangenomen_of_loss {c L : Euro} (hc : 0 ≤ c) (hL : 0 ≤ L) :
    jaar pAangenomen ⟨c⟩ (-L) = (0, ⟨c + max 0 (L - 500)⟩) := by
  rw [jaar_aangenomen hc]
  refine Prod.ext (belasting_aangenomen_of_nonpos (by linarith)) (congrArg Jaarstaat.mk ?_)
  simp only [max_def]
  split_ifs <;> linarith

/-- A run of years splits into the first years and the later ones, which start from the losses the
first years leave. -/
lemma overJaren_append (p : Parameters) (s : Jaarstaat) (xs ys : List Euro) :
    overJaren p s (xs ++ ys) =
      ((overJaren p s xs).1 + (overJaren p (overJaren p s xs).2 ys).1,
        (overJaren p (overJaren p s xs).2 ys).2) := by
  induction xs generalizing s with
  | nil => simp [overJaren]
  | cons x xs ih =>
    simp only [List.cons_append, overJaren, ih, Prod.mk.injEq, and_true]
    ring

/-- The total tax over any run of years is at least nil. -/
lemma overJaren_belasting_nonneg (s : Jaarstaat) (rs : List Euro) :
    0 ≤ (overJaren pAangenomen s rs).1 := by
  induction rs generalizing s with
  | nil => exact le_rfl
  | cons r rs ih =>
    simp only [overJaren]
    refine add_nonneg ?_ (ih _)
    simp only [jaar, jaarInkomen, belasting_aangenomen_eq, pct]
    positivity

/-- In 2026, with or without the tegenbewijsregeling, box 3 income is between nil and the deemed
return. -/
lemma income_2026_at_most_deemed_benefit (v : Euro) (hv : 0 ≤ v) (w : Option Euro) :
    0 ≤ Box3.inkomenVoorPersoonsgebondenAftrek v w ∧
      Box3.inkomenVoorPersoonsgebondenAftrek v w ≤ v := by
  cases w with
  | none => exact ⟨hv, le_rfl⟩
  | some w =>
    rw [Box3.inkomenVoorPersoonsgebondenAftrek_some]
    exact ⟨le_min hv (le_max_left _ _), min_le_left _ _⟩

/-- An asset that only rises in value by `A`, with nothing put in or taken out, has result `A`. -/
lemma resultaat_waardestijging (V A : Euro) :
    resultaatBezittingenEnSchulden { saldoBegin := V, saldoEinde := V + A } = A := by
  simp only [resultaatBezittingenEnSchulden, vermogensaanwas]
  ring

/-! ## 1. The rate -/

/-- Under the new box 3 your tax is at least 35,5% and at most 38,5% of your positive taxable
income.
Exact claim: `35,5% · max 0 x ≤ belasting pAangenomen x ≤ 38,5% · max 0 x` for every taxable income
`x` (art. 2.13). -/
theorem belasting_aangenomen_bounds (x : Euro) :
    pct 35.5 * max 0 x ≤ belasting pAangenomen x ∧
      belasting pAangenomen x ≤ pct 38.5 * max 0 x := by
  rw [belasting_aangenomen_eq]
  simp only [pct, max_def]
  constructor <;> split_ifs <;> linarith

/-- Under the new box 3 more taxable income never means less tax.
Exact claim: `Monotone (belasting pAangenomen)` (art. 2.13). -/
theorem belasting_monotone : Monotone (belasting pAangenomen) := by
  intro x y h
  rw [belasting_aangenomen_eq, belasting_aangenomen_eq]
  simp only [pct, max_def]
  split_ifs <;> linarith

/-- The tax of the new box 3 has no jump anywhere, also not at € 60.000 or at nil.
Exact claim: `Continuous (belasting pAangenomen)` on `ℚ` (art. 2.13: the € 21.300 in kolom III is
35,5% of € 60.000). -/
theorem belasting_continuous : Continuous (belasting pAangenomen) := by
  rw [show belasting pAangenomen = fun x => pct 35.5 * max 0 x + pct 3 * max 0 (x - 60000) from
    funext belasting_aangenomen_eq]
  exact (continuous_const.mul (continuous_const.max continuous_id)).add
    (continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const)))

/-- Under the new box 3 each extra euro of taxable income costs between nil and 38,5 cents of tax.
Exact claim: for all `x ≤ y`, `0 ≤ belasting y − belasting x ≤ 38,5% · (y − x)` (art. 2.13). -/
theorem belasting_increase_le {x y : Euro} (h : x ≤ y) :
    0 ≤ belasting pAangenomen y - belasting pAangenomen x ∧
      belasting pAangenomen y - belasting pAangenomen x ≤ pct 38.5 * (y - x) := by
  rw [belasting_aangenomen_eq, belasting_aangenomen_eq]
  simp only [pct, max_def]
  constructor <;> split_ifs <;> linarith

/-- Under the new box 3 every extra euro above € 60.000 of taxable income costs exactly 38,5 cents.
Exact claim: for `x ≥ 60.000` and `d ≥ 0`, `belasting (x + d) = belasting x + 38,5% · d` (art. 2.13,
second row). -/
theorem marginal_rate_above_60000 {x d : Euro} (hx : 60000 ≤ x) (hd : 0 ≤ d) :
    belasting pAangenomen (x + d) = belasting pAangenomen x + pct 38.5 * d := by
  rw [belasting_aangenomen_eq, belasting_aangenomen_eq,
    max_eq_right (by linarith : (0 : ℚ) ≤ x + d), max_eq_right (by linarith : (0 : ℚ) ≤ x),
    max_eq_right (by linarith : (0 : ℚ) ≤ x + d - 60000),
    max_eq_right (by linarith : (0 : ℚ) ≤ x - 60000)]
  simp only [pct]
  ring

/-- Under the new box 3 every extra euro between nil and € 60.000 of taxable income costs exactly
35,5 cents.
Exact claim: for `x, d ≥ 0` with `x + d ≤ 60.000`, `belasting (x + d) = belasting x + 35,5% · d`
(art. 2.13, first row). -/
theorem marginal_rate_below_60000 {x d : Euro} (hx : 0 ≤ x) (hd : 0 ≤ d) (h : x + d ≤ 60000) :
    belasting pAangenomen (x + d) = belasting pAangenomen x + pct 35.5 * d := by
  rw [belasting_aangenomen_eq, belasting_aangenomen_eq,
    max_eq_right (by linarith : (0 : ℚ) ≤ x + d), max_eq_right hx,
    max_eq_left (by linarith : x + d - 60000 ≤ 0), max_eq_left (by linarith : x - 60000 ≤ 0)]
  simp only [pct]
  ring

/-- Under the new box 3 a higher result in a year never lowers that year's tax, and the tax has no
jump at € 1.800, at nil or at the bracket, whatever losses you carry in.
Exact claim: for every `c ≥ 0`, `r ↦ (jaar pAangenomen ⟨c⟩ r).1` is monotone and continuous on `ℚ`
(art. 5.2 lid 1, 5.40, 5.1, 5.67 lid 1, 2.13). -/
theorem year_tax_monotone_continuous {c : Euro} (hc : 0 ≤ c) :
    Monotone (fun r => (jaar pAangenomen ⟨c⟩ r).1) ∧
      Continuous (fun r => (jaar pAangenomen ⟨c⟩ r).1) := by
  have h : (fun r => (jaar pAangenomen ⟨c⟩ r).1) = fun r => belasting pAangenomen (r - 1800 - c) :=
    funext fun r => by rw [jaar_aangenomen hc]
  rw [h]
  exact ⟨belasting_monotone.comp fun a b hab => show a - 1800 - c ≤ b - 1800 - c by linarith,
    belasting_continuous.comp ((continuous_id.sub continuous_const).sub continuous_const)⟩

/-- Under the new box 3, once a year's result is more than € 61.800 above the losses you carry in,
every extra euro of result costs exactly 38,5 cents that year.
Exact claim: for `c ≥ 0`, `r ≥ 61.800 + c` and `d ≥ 0`, the year's tax at `r + d` is that at `r`
plus `38,5% · d` (art. 5.2 lid 1, 5.40, 5.1, 5.67 lid 1, 2.13). -/
theorem marginal_rate_of_result_above_bracket {c r d : Euro} (hc : 0 ≤ c) (hr : 61800 + c ≤ r)
    (hd : 0 ≤ d) :
    (jaar pAangenomen ⟨c⟩ (r + d)).1 = (jaar pAangenomen ⟨c⟩ r).1 + pct 38.5 * d := by
  rw [jaar_aangenomen hc, jaar_aangenomen hc,
    show r + d - 1800 - c = (r - 1800 - c) + d by ring]
  exact marginal_rate_above_60000 (by linarith) hd

/-! ## 2. No set-off backwards -/

/-- Under the new box 3 a loss in a later year never gives back tax of an earlier year.
Exact claim: for every state `s` and lists of results `rs` and `rs'`, the tax over `rs ++ rs'` is
the tax over `rs` plus that of the later years, so at least the tax over `rs` (art. 5.67 lid 1:
set-off only against «de inkomens uit sparen en beleggen van de volgende kalenderjaren»). This needs
that a negative income pays no tax (`no_carry_back_needs_nil_floor`). -/
theorem later_years_never_lower_tax (s : Jaarstaat) (rs rs' : List Euro) :
    (overJaren pAangenomen s (rs ++ rs')).1 =
        (overJaren pAangenomen s rs).1 +
          (overJaren pAangenomen (overJaren pAangenomen s rs).2 rs').1 ∧
      (overJaren pAangenomen s rs).1 ≤ (overJaren pAangenomen s (rs ++ rs')).1 := by
  rw [overJaren_append]
  exact ⟨rfl, le_add_of_nonneg_right (overJaren_belasting_nonneg _ _)⟩

/-- Under the new box 3 a gain of more than € 1.800 followed by an equal loss pays tax, although the
two years together earned nothing. The loss above € 500 is kept for later years.
Exact claim: for every `G > 1.800`, from the start of the regime, the tax over `[G, −G]` is
`belasting (G − 1.800) > 0`, and the losses carried out are `G − 500` (art. 5.2 lid 1, 5.40, 5.65,
5.67 lid 1, 2.13). -/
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

/-- Under the new box 3 a loss followed by an equal gain pays no tax at all, so the order matters.
Exact claim: for every `G ≥ 0` the tax over `[−G, G]` is 0. For `G ≥ 1.800` the losses carried out
are € 1.300, because the heffingsvrij resultaat of € 1.800 comes off first and € 500 of the loss
never counted (art. 5.2 lid 1, 5.65, 5.67 lid 1). -/
theorem loss_then_gain_pays_nil {G : Euro} (hG : 0 ≤ G) :
    belastingOverJaren pAangenomen [-G, G] = 0 ∧
      (1800 ≤ G → (overJaren pAangenomen ⟨0⟩ [-G, G]).2.teVerrekenenVerliezen = 1300) := by
  have e1 : jaar pAangenomen ⟨0⟩ (-G) = (0, ⟨max 0 (G - 500)⟩) := by
    rw [jaar_aangenomen_of_loss le_rfl hG, zero_add]
  have e2 := jaar_aangenomen (le_max_left 0 (G - 500)) G
  simp only [belastingOverJaren, overJaren, e1, e2, add_zero, zero_add]
  refine ⟨belasting_aangenomen_of_nonpos ?_, fun h => ?_⟩ <;>
    simp only [max_def] <;> split_ifs <;> linarith

/-- Under the new box 3, crypto in your own wallet that rises from € 50.000 to € 60.000 and falls
back costs € 2.911 of tax, and crypto that first falls by € 10.000 and then rises back costs
nothing.
Exact claim: the results are +10.000 and −10.000. Rise first: tax 2.911 = 35,5% · 8.200, and 9.500
of loss is carried out. Fall first: tax 0, and 1.300 is carried out (art. 5.2 lid 1, 5.6 to 5.8,
5.65, 5.67 lid 1, 2.13; own computation). Crypto held directly is not a financial instrument
(Kamerstuk 37 053 G), so it is taxed on yearly growth. -/
theorem order_matters_crypto :
    resultaatBezittingenEnSchulden
        { saldoBegin := 50000, saldoEinde := 60000 } = 10000 ∧
      resultaatBezittingenEnSchulden
        { saldoBegin := 60000, saldoEinde := 50000 } = -10000 ∧
      (overJaren pAangenomen ⟨0⟩ [10000, -10000]).1 = 2911 ∧
      (overJaren pAangenomen ⟨0⟩ [10000, -10000]).2.teVerrekenenVerliezen = 9500 ∧
      (overJaren pAangenomen ⟨0⟩ [-10000, 10000]).1 = 0 ∧
      (overJaren pAangenomen ⟨0⟩ [-10000, 10000]).2.teVerrekenenVerliezen = 1300 := by
  decide +kernel

/-- If the new rate table were applied literally to a loss year, that year would have a negative tax
of 35,5% of the loss, and a gain of € 1.800 to € 61.800 followed by an equal loss would end € 639
below nil.
Exact claim: for every `G ≥ 0`, `tabel tariefAangenomen` on the taxable income of a year with result
`−G` is `−35,5% · G`, and for `1.800 ≤ G ≤ 61.800` the two years add up to −639 (art. 2.13, 5.2
lid 1, 5.1). The loss above € 500 would still be carried forward (5.65), so it would count twice.
The model therefore stops the tax at nil (`belasting`). -/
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

/-- Under the new box 3 a year with a loss of at most € 500 changes nothing: no tax, and no loss to
carry on.
Exact claim: for every `c ≥ 0` and `0 ≤ L ≤ 500`, `jaar pAangenomen ⟨c⟩ (−L) = (0, ⟨c⟩)` (art. 5.65:
a loss only «voor zover dit bedrag in absolute zin hoger is dan € 500»). The negative income does
still lower the verzamelinkomen (art. 2.18), which `jaar` does not track. -/
theorem loss_up_to_500_changes_nothing {c L : Euro} (hc : 0 ≤ c) (hL : 0 ≤ L) (hL' : L ≤ 500) :
    jaar pAangenomen ⟨c⟩ (-L) = (0, ⟨c⟩) := by
  rw [jaar_aangenomen_of_loss hc hL, max_eq_left (by linarith : L - 500 ≤ 0), add_zero]

/-- Under the new box 3 a run of years with the same loss costs no tax and adds only the part above
€ 500 of each loss to the losses you carry.
Exact claim: for every `n`, `c ≥ 0`, `L ≥ 0` and later results `rs`, `n` years of `−L` followed by
`rs` from the losses `c` is the same as `rs` from the losses `c + n · max 0 (L − 500)` (art. 5.65,
5.67 lid 1). -/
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

/-- Under the new box 3 years with a loss of at most € 500 leave no trace: the tax and the losses
afterwards are as if those years had never happened.
Exact claim: for every `n`, `c ≥ 0`, `0 ≤ L ≤ 500` and `rs`, `n` years of `−L` followed by `rs` is
the same as `rs` alone (art. 5.65). -/
theorem small_loss_years_vanish (n : ℕ) {c L : Euro} (hc : 0 ≤ c) (hL : 0 ≤ L) (hL' : L ≤ 500)
    (rs : List Euro) :
    overJaren pAangenomen ⟨c⟩ (List.replicate n (-L) ++ rs) = overJaren pAangenomen ⟨c⟩ rs := by
  rw [loss_years_add_part_above_500 n hc hL, max_eq_left (by linarith : L - 500 ≤ 0), mul_zero,
    add_zero]

/-- Under the new box 3, up to € 500 of every loss year is lost for good: after `n` years with a
loss `L`, one gain that exactly offsets them is taxed as if `n · min(L, 500)` of it were new income.
Exact claim: for every `n` and `L ≥ 0`, the tax over `n` years of `−L` and one of `n · L` is
`belasting (n · min L 500 − 1.800)`, although the results add up to nil (art. 5.2 lid 1, 5.40, 5.65,
5.67 lid 1, 2.13). -/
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

/-- Under the new box 3, four or more years with a loss of € 500 followed by one gain of the same
total pay tax although you earned nothing: ten such years cost € 1.136. Three or fewer pay nothing.
Exact claim: the tax over `n` years of −500 and one of `n · 500` is positive exactly when `n ≥ 4`,
and 1.136 = 35,5% · 3.200 for `n = 10` (art. 5.65, 5.2 lid 1, 5.40, 2.13; own computation). With
indexed amounts the number of years can differ. -/
theorem losses_of_500_offset_by_one_gain_pay_tax (n : ℕ) :
    (0 < belastingOverJaren pAangenomen (List.replicate n (-500 : Euro) ++ [(n : Euro) * 500]) ↔
        4 ≤ n) ∧
      belastingOverJaren pAangenomen (List.replicate 10 (-500 : Euro) ++ [5000]) = 1136 := by
  refine ⟨?_, by decide +kernel⟩
  rw [losses_offset_by_one_gain n (by norm_num), min_self]
  constructor
  · intro h
    by_contra hn
    have : (n : ℚ) ≤ 3 := by exact_mod_cast (by omega : n ≤ 3)
    rw [belasting_aangenomen_of_nonpos (by linarith)] at h
    exact lt_irrefl _ h
  · intro hn
    have : (4 : ℚ) ≤ n := by exact_mod_cast hn
    exact belasting_aangenomen_pos (by linarith)

/-! ## 4. The heffingsvrij resultaat counts per year -/

/-- Under the new box 3 you never pay tax if no year's result is above € 1.800, whatever losses you
carry.
Exact claim: for every list of results that are all `≤ 1.800` and every `c ≥ 0`, the total tax is 0
(art. 5.2 lid 1, 5.40). -/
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

/-- Under the new box 3, losses of € 500 that alternate with gains of € 500 pay no tax, because each
gain stays below € 1.800.
Exact claim: for every `n` the tax over `n` times `[−500, 500]` is 0 (art. 5.2 lid 1, 5.40, 5.65).
-/
theorem alternating_losses_and_gains_of_500_pay_nil (n : ℕ) :
    belastingOverJaren pAangenomen (List.replicate n [(-500 : Euro), 500]).flatten = 0 := by
  refine small_results_pay_nil _ (fun r hr => ?_) le_rfl
  simp only [List.mem_flatten, List.mem_replicate] at hr
  obtain ⟨l, ⟨_, rfl⟩, hr⟩ := hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> norm_num

/-- The heffingsvrij resultaat of the new box 3 cannot be saved up: two years of € 1.800 pay
nothing, but € 3.600 in one year and nothing in the other pay € 639, in either order.
Exact claim: the tax over `[1.800, 1.800]` is 0, and over `[3.600, 0]` and `[0, 3.600]` it is 639 =
35,5% · 1.800 (art. 5.2 lid 1, 5.40, 2.13). -/
theorem allowance_cannot_be_carried :
    belastingOverJaren pAangenomen [1800, 1800] = 0 ∧
      belastingOverJaren pAangenomen [3600, 0] = 639 ∧
      belastingOverJaren pAangenomen [0, 3600] = 639 := by
  decide +kernel

/-- Under the new box 3, moving result from one year of € 1.800 to another such year costs 35,5
cents per euro moved.
Exact claim: for every `0 ≤ a ≤ 1.800` the tax over `[1.800 + a, 1.800 − a]` is `35,5% · a`
(art. 5.2 lid 1, 5.40, 2.13). -/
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

/-- Under the new box 3, earning two years' results in one year never lowers your tax, when neither
year has a loss: you lose one € 1.800 allowance and may reach the 38,5% bracket.
Exact claim: for all `a, b ≥ 0`, the tax over `[a, b]` is at most that over `[a + b, 0]` (art. 5.2
lid 1, 5.40, 2.13). With a loss it can go the other way: `[5.000, −5.000]` pays € 1.136 and `[0, 0]`
nothing. -/
theorem bunching_never_lowers_tax {a b : Euro} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    belastingOverJaren pAangenomen [a, b] ≤ belastingOverJaren pAangenomen [a + b, 0] := by
  simp only [belastingOverJaren, overJaren, jaar_aangenomen_of_nonneg ha,
    jaar_aangenomen_of_nonneg hb, jaar_aangenomen_of_nonneg (add_nonneg ha hb),
    jaar_aangenomen_of_nonneg (le_refl (0 : ℚ)), add_zero]
  rw [belasting_aangenomen_of_nonpos (by norm_num : (0 : ℚ) - 1800 ≤ 0), add_zero,
    belasting_aangenomen_eq, belasting_aangenomen_eq, belasting_aangenomen_eq]
  simp only [pct, max_def]
  split_ifs <;> linarith

/-- Under the new box 3, € 18.000 of gain in one year costs € 5.751, and € 1.800 in each of ten
years costs nothing.
Exact claim: these two, and 45.093 for 123.600 in one year against 42.600 for 61.800 in each of two
years (art. 5.2 lid 1, 5.40, 2.13; own computation). -/
theorem bunching_examples :
    belastingOverJaren pAangenomen [18000] = 5751 ∧
      belastingOverJaren pAangenomen (List.replicate 10 1800) = 0 ∧
      belastingOverJaren pAangenomen [123600] = 45093 ∧
      belastingOverJaren pAangenomen [61800, 61800] = 42600 := by
  decide +kernel

/-! ## 5. Tax on gains that paid no cash -/

/-- Under the new box 3, crypto held directly or another asset taxed on yearly growth costs tax when
it rises by more than € 1.800, although it paid you nothing.
Exact claim: for every start value `V` and rise `A > 1.800`, without deposits, withdrawals, income
or carried losses, the year's tax is `belasting (A − 1.800) > 0` (art. 5.6, 5.8 lid 1, 5.2 lid 1,
5.40, 2.13). -/
theorem accrual_gain_taxed_without_cash (V : Euro) {A : Euro} (hA : 1800 < A) :
    (jaar pAangenomen ⟨0⟩ (resultaatBezittingenEnSchulden
        { saldoBegin := V, saldoEinde := V + A })).1 =
        belasting pAangenomen (A - 1800) ∧
      0 < belasting pAangenomen (A - 1800) := by
  rw [resultaat_waardestijging, jaar_aangenomen_of_nonneg (by linarith)]
  exact ⟨rfl, belasting_aangenomen_pos (by linarith)⟩

/-- Under the new box 3, the tax on assets taxed on yearly growth can be any multiple of the cash
they paid you that year.
Exact claim: for every start value `V`, multiple `M` and cash amount `k > 0` there is a rise `A ≥ 0`
with a year's tax above `M · k` (art. 5.6, 5.7 lid 1, 5.8 lid 1, 5.2 lid 1, 2.13). The cash is
interest credited to the account. The tax never exceeds 38,5% of the full return `k + A`
(`belasting_aangenomen_bounds`). -/
theorem accrual_tax_per_euro_of_cash_unbounded (V M : Euro) {k : Euro} (hk : 0 < k) :
    ∃ A : Euro, 0 ≤ A ∧
      M * k < (jaar pAangenomen ⟨0⟩ (resultaatBezittingenEnSchulden
        { saldoBegin := V, saldoEinde := V + A + k, stortingen := k,
          reguliereVoordelen := k })).1 := by
  have hm0 : 0 ≤ max 0 (M * k) := le_max_left _ _
  have hm1 : M * k ≤ max 0 (M * k) := le_max_right _ _
  refine ⟨1800 + 3 * max 0 (M * k), by positivity, ?_⟩
  have hr : resultaatBezittingenEnSchulden
      { saldoBegin := V, saldoEinde := V + (1800 + 3 * max 0 (M * k)) + k, stortingen := k,
        reguliereVoordelen := k } =
        k + (1800 + 3 * max 0 (M * k)) := by
    simp only [resultaatBezittingenEnSchulden, vermogensaanwas]
    ring
  rw [hr, jaar_aangenomen_of_nonneg (by linarith)]
  have hb := (belasting_aangenomen_bounds (k + (1800 + 3 * max 0 (M * k)) - 1800)).1
  rw [max_eq_right (by linarith)] at hb
  simp only [pct] at hb
  show M * k < belasting pAangenomen (k + (1800 + 3 * max 0 (M * k)) - 1800)
  linarith

/-- Under the new box 3, a crypto wallet that rises from € 100.000 to € 150.000 and pays € 10 of
interest costs € 17.114,55 of tax, more than 1700 times the cash it paid.
Exact claim: the year's tax is 35,5% · (50.010 − 1.800) (art. 5.6 to 5.8, 5.2 lid 1, 2.13). -/
theorem accrual_tax_far_above_cash :
    (jaar pAangenomen ⟨0⟩ (resultaatBezittingenEnSchulden
        { saldoBegin := 100000, saldoEinde := 150010, stortingen := 10,
          reguliereVoordelen := 10 })).1 = 17114.55 ∧
      (1711 : ℚ) * 10 < 17114.55 := by
  decide +kernel

/-- Under the new box 3, a holiday home kept for your own use all year costs tax when it is worth
more than about € 53.731, although it pays you nothing.
Exact claim: for every value `W` with `3,35% · W > 1.800`, not let, without a sale, costs or carried
losses, the year's tax is `belasting (3,35% · W − 1.800) > 0`, through the vastgoedbijtelling
(art. 5.15 lid 1, 2 and 6, 5.19 lid 1, 5.2 lid 1, 2.13). `W` is the WOZ value (art. 5.20 lid 2). -/
theorem own_use_real_estate_taxed_without_cash {W : Euro} (hW : 1800 < pct 3.35 * W) :
    (jaar pAangenomen ⟨0⟩ (resultaat 0 (resultaatOnroerendeZaak pAangenomen
        { waarde := W, dagenInJaar := 365, dagenInBezitNietInAanbouw := 365,
          verhuurdNagenoegGeheel := false }) 0 0)).1 =
        belasting pAangenomen (pct 3.35 * W - 1800) ∧
      0 < belasting pAangenomen (pct 3.35 * W - 1800) := by
  have hv : resultaat 0 (resultaatOnroerendeZaak pAangenomen
        { waarde := W, dagenInJaar := 365, dagenInBezitNietInAanbouw := 365,
          verhuurdNagenoegGeheel := false }) 0 0 = pct 3.35 * W := by
    have hn : ¬ (pct 3.35 * W < 0) := by simp only [not_lt]; linarith
    simp only [resultaat, resultaatOnroerendeZaak, reguliereVoordelenDanWelVastgoedbijtelling,
      vastgoedbijtelling, pAangenomen, Bool.false_eq_true, false_or, hn, ↓reduceIte]
    ring
  rw [hv, jaar_aangenomen_of_nonneg (by linarith)]
  exact ⟨rfl, belasting_aangenomen_pos (by linarith)⟩

/-! ## 6. The new box 3 against the 2026 forfait -/

/-- For the same wealth and return the new box 3 can cost more than the 2026 forfait: crypto of
€ 100.000 that rises to € 120.000 costs € 6.461 under the new law and € 877,89 in 2026.
Exact claim: new, 6.461 on a result of 20.000 (art. 5.8, 5.2 lid 1, 2.13). In 2026, 36% · 6% ·
(100.000 − 59.357) = 877,8888 (Wet IB 2001 art. 2.13, 5.2, 5.5), also with the tegenbewijsregeling,
since the actual return is higher (art. 5.25). Of the 2026 percentages only the settled 6% is used.
-/
theorem new_regime_taxes_more_instance :
    (jaar pAangenomen ⟨0⟩ (resultaatBezittingenEnSchulden
        { saldoBegin := 100000, saldoEinde := 120000 })).1 = 6461 ∧
      Box3.belastingBox3 Box3.p2026Wettekst (Box3.belastbaarInkomenSparenEnBeleggen
        (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst
          { banktegoeden := 0, overigeBezittingen := 100000, schulden := 0 }) none 0) =
        877.8888 ∧
      Box3.belastingBox3 Box3.p2026Wettekst (Box3.belastbaarInkomenSparenEnBeleggen
        (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst
          { banktegoeden := 0, overigeBezittingen := 100000, schulden := 0 })
        (some (Box3.werkelijkRendement
          { saldoBegin := 100000, saldoEinde := 120000 })) 0) = 877.8888 := by
  decide +kernel

/-- For the same wealth and return the new box 3 can cost less than the 2026 forfait: € 100.000 of
savings that earn € 1.000 of interest cost nothing under the new law and € 200,45 in 2026 (€ 187,28
with the provisional bank percentage).
Exact claim: new, the result of 1.000 is below 1.800 (art. 5.2 lid 1, 5.40). In 2026, 36% · 1,37% ·
40.643 and 36% · 1,28% · 40.643, also with the tegenbewijsregeling, since the actual return is
higher (art. 5.25). The interest is credited to the account and counts as a deposit. -/
theorem new_regime_taxes_less_instance :
    (jaar pAangenomen ⟨0⟩ (resultaatBezittingenEnSchulden
        { saldoBegin := 100000, saldoEinde := 101000, stortingen := 1000,
          reguliereVoordelen := 1000 })).1 = 0 ∧
      Box3.belastingBox3 Box3.p2026Wettekst (Box3.belastbaarInkomenSparenEnBeleggen
        (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst
          { banktegoeden := 100000, overigeBezittingen := 0, schulden := 0 })
        (some (Box3.werkelijkRendement
          { reguliereVoordelen := 1000, saldoBegin := 100000, saldoEinde := 101000,
            stortingen := 1000 })) 0) = 200.451276 ∧
      Box3.belastingBox3 Box3.p2026Voorlopig (Box3.belastbaarInkomenSparenEnBeleggen
        (Box3.voordeelUitSparenEnBeleggen Box3.p2026Voorlopig
          { banktegoeden := 100000, overigeBezittingen := 0, schulden := 0 })
        (some (Box3.werkelijkRendement
          { reguliereVoordelen := 1000, saldoBegin := 100000, saldoEinde := 101000,
            stortingen := 1000 })) 0) = 187.282944 := by
  decide +kernel

/-- A single saver with more than € 59.357 and some interest, at most € 1.800, pays box 3 tax in
2026, also with the tegenbewijsregeling, and nothing under the new law.
Exact claim: for every savings balance `B > 59.357` and interest `0 < r ≤ 1.800`, the tax under the
new law is 0, and the 2026 tax under `p2026Wettekst` is positive without and with the
tegenbewijsregeling (new: art. 5.2 lid 1, 5.40; 2026: Wet IB 2001 art. 2.13, 5.1, 5.2, 5.5, 5.25
lid 1 and 2). -/
theorem savings_taxed_in_2026_not_in_new_regime {B r : Euro} (hB : 59357 < B) (hr0 : 0 < r)
    (hr : r ≤ 1800) :
    (jaar pAangenomen ⟨0⟩ (resultaatBezittingenEnSchulden
        { saldoBegin := B, saldoEinde := B + r, stortingen := r, reguliereVoordelen := r })).1 = 0 ∧
      0 < Box3.belastingBox3 Box3.p2026Wettekst (Box3.belastbaarInkomenSparenEnBeleggen
        (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst
          { banktegoeden := B, overigeBezittingen := 0, schulden := 0 }) none 0) ∧
      0 < Box3.belastingBox3 Box3.p2026Wettekst (Box3.belastbaarInkomenSparenEnBeleggen
        (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst
          { banktegoeden := B, overigeBezittingen := 0, schulden := 0 })
        (some (Box3.werkelijkRendement
          { reguliereVoordelen := r, saldoBegin := B, saldoEinde := B + r,
            stortingen := r })) 0) := by
  have hres : resultaatBezittingenEnSchulden
      { saldoBegin := B, saldoEinde := B + r, stortingen := r, reguliereVoordelen := r } = r := by
    simp only [resultaatBezittingenEnSchulden, vermogensaanwas]
    ring
  have hw : Box3.werkelijkRendement
      { reguliereVoordelen := r, saldoBegin := B, saldoEinde := B + r, stortingen := r } = r := by
    simp only [Box3.werkelijkRendement, Box3.vermogensaanwas]
    ring
  have hv : 0 < Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst ⟨B, 0, 0⟩ := by
    rw [Box3.voordeel_bank_only _ (by decide +kernel) (by decide +kernel) _ _ (by decide +kernel)]
    exact mul_pos (by decide +kernel) (lt_max_of_lt_right (sub_pos.2 hB))
  have hT : 0 < Box3.p2026Wettekst.tarief := by decide +kernel
  refine ⟨?_, mul_pos hT (lt_max_of_lt_right ?_), mul_pos hT (lt_max_of_lt_right ?_)⟩
  · rw [hres, jaar_aangenomen_of_nonneg hr0.le]
    exact belasting_aangenomen_of_nonpos (by linarith)
  · rwa [sub_zero]
  · rw [hw, Box3.inkomenVoorPersoonsgebondenAftrek_some, sub_zero]
    exact lt_min hv (lt_max_of_lt_right hr0)

/-- On a value rise of more than € 1.800 plus a tenth of your wealth, the new box 3 costs more tax
than the 2026 forfait, with or without the tegenbewijsregeling, when all your wealth is crypto held
directly.
Exact claim: for every `O ≥ 0` of other assets, rise `A > 1.800 + O / 10` and claim `w`, the 2026
tax under `p2026Wettekst` (at most 36% · 6% · O) is below the tax under the new law (at least 35,5%
· (A − 1.800)) (new: art. 5.8, 5.2 lid 1, 2.13; 2026: Wet IB 2001 art. 2.13, 5.1, 5.2, 5.5, 5.25).
The bound `O / 10` is enough, not the break-even point. -/
theorem large_gain_taxed_more_in_new_regime {O A : Euro} (hO : 0 ≤ O) (hA : 1800 + O / 10 < A)
    (w : Option Euro) :
    Box3.belastingBox3 Box3.p2026Wettekst (Box3.belastbaarInkomenSparenEnBeleggen
        (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst
          { banktegoeden := 0, overigeBezittingen := O, schulden := 0 }) w 0) <
      (jaar pAangenomen ⟨0⟩ (resultaatBezittingenEnSchulden
        { saldoBegin := O, saldoEinde := O + A })).1 := by
  have hv : Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst ⟨0, O, 0⟩ =
      pct 6 * max 0 (O - 59357) :=
    Box3.deemed_only_other_assets Box3.p2026Wettekst .zonderPartner (by decide +kernel)
      (by decide +kernel) O 0 (by decide +kernel)
  have hv0 : 0 ≤ pct 6 * max 0 (O - 59357) := by simp only [pct]; positivity
  have hvle : pct 6 * max 0 (O - 59357) ≤ pct 6 * O := by
    simp only [pct, max_def]; split_ifs <;> linarith
  obtain ⟨hi0, hi1⟩ := income_2026_at_most_deemed_benefit _ hv0 w
  have hb := (belasting_aangenomen_bounds (A - 1800)).1
  rw [max_eq_right (by linarith)] at hb
  rw [resultaat_waardestijging, jaar_aangenomen_of_nonneg (by linarith), hv]
  simp only [Box3.belastingBox3, Box3.belastbaarInkomenSparenEnBeleggen, verminderdTotNihil,
    sub_zero]
  rw [max_eq_right hi0]
  simp only [Box3.p2026Wettekst, pct] at hb hvle hi1 ⊢
  nlinarith

end NlTax.Theorems.WerkelijkRendement
