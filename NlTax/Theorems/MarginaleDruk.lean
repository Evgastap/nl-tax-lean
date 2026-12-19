import NlTax.Inkomstenbelasting

/-!
# Marginal rates of the whole 2026 assessment (marginale druk)

What one extra euro of income costs in income tax plus premie volksverzekeringen, after the
credits, for the whole assessment of `NlTax.Inkomstenbelasting.verschuldigd jaar2026`.

"Marginal rate" here means income tax plus premie volksverzekeringen only. Toeslagen and the
income-related Zvw contribution are outside the model.

Taxpayers covered (all resident all year and insured for the volksverzekeringen, except the AOW
once past the AOW age; born in 1946 or later, no partner, no own home, no deductions, no box 2):
* `werknemer x`: an employee under the AOW age whose only income is wage `x` (box 1 income and
  arbeidsinkomen both `x`), exactly `{ overigInkomenWerkEnWoning := x, arbeidsinkomen := x }`;
* `werknemerMetBeleggingen x o`: the same employee with `o` of overige bezittingen in box 3;
* `gepensioneerde x`: a pensioner past the AOW age for the whole year whose only income is a
  pension `x` in box 1 (no arbeidsinkomen);
* `gepensioneerdeMetBeleggingen x o`: the same pensioner with `o` of overige bezittingen in box 3.

Where the model departs from the law (from the modules; it matters for how to read the results):
* Art. 8.11 lid 2, second sentence, is not modelled: for an arbeidsinkomen up to € 45.592 the
  arbeidskorting is at least the arbeidskorting granted through the wage tax (art. 22a Wet LB
  1964). That amount depends on how the wage was paid over the year, not on `x` alone. Where it is
  higher than the formula, the real arbeidskorting is higher and the employee's rates below
  € 45.592 (the nil range, the −3,583% window) can differ. All employee results are about the
  formula of the first sentence.
* The pensioner gets no alleenstaande ouderenkorting (art. 8.18). A pensioner without a partner
  who draws the AOW pension for a single person would get € 540 more credit. That is a fixed
  amount, so it changes no rate where tax is due; it would only move where tax starts.
* Box 3 uses the deemed return of art. 5.2 without a tegenbewijs (art. 5.25).
* Amounts are exact. The Belastingdienst works in whole euros in practice; the law orders no such
  rounding of income or tax.

Results (all exact, kernel-checked):
* The employee's marginal rate on every income range: nothing due up to ≈ € 11.357,84, then twelve
  ranges with rates from −3,583% to 56,01%, with the exact breakpoints where a credit reaches its
  maximum or nil.
* The highest marginal rate of the employee is exactly 56,01% (49,50% top rate + 6,51%
  arbeidskorting phase-out), between € 78.426 and € 132.919,19; it is the least upper bound of
  every difference quotient, over all incomes.
* The negative marginal rate of −3,583% between € 11.965 and € 11.965,40 (8,324% + 31,009%
  arbeidskorting build-up against 35,75% tax and premium, 8,10% + 27,65%). The window is
  835/2.081 (≈ 40 cents) wide.
* The kolom III drops: at € 38.883 the due amount falls by € 0,523 minus 42,008% of the extra
  income (51,88 cents for the first cent). It stays below the amount at € 38.883 up to
  ≈ € 38.884,245, so € 38.884 still owes 10,292 cents less. At € 78.426 it falls by € 0,3508
  minus 56,01% of the extra income.
* The pensioner's peak rate 37,56% + 15% + 6,398% × 357/715 ≈ 55,7545% on € 46.002 to
  € 59.782, the least upper bound over all pension incomes; an extra euro of box 3 income in that
  range costs 36% + 15% + 6,398% × 357/715 ≈ 54,1945%.
* An extra euro of box 3 income for an employee in the algemene heffingskorting phase-out costs
  36% + 6,398% = 42,398%.

The proofs reduce the assessment to the module functions for the table (art. 2.10 lid 1), the
premium (Wfsv art. 8 lid 3, 10, 11), the credits (art. 8.10, 8.11, 8.17, split by art. 8.3 to 8.7
and Wfsv art. 12) and box 3 (art. 2.13, 5.2), then use closed forms of each piece.
-/

namespace NlTax.Theorems.MarginaleDruk

open NlTax NlTax.Inkomstenbelasting

/-! ## The taxpayers -/

/-- A simple return: born in 1946 or later, AOW status `s`, box 1 income `x`, arbeidsinkomen `w`,
box 3 wealth `v`; every other input at its default (nil, no own home, no tegenbewijs). -/
@[modelkeuze "invoer: aangifte met alleen box 1-inkomen, arbeidsinkomen en box 3-vermogen"]
def eenvoudigeAangifte (s : Heffingskortingen.AowStatus) (x w : Euro) (v : Box3.Vermogen) :
    Aangifte where
  aow := s
  overigInkomenWerkEnWoning := x
  arbeidsinkomen := w
  vermogen := v

/-- An employee under the AOW age whose only income is wage `x`. -/
@[modelkeuze "invoer: werknemer onder de AOW-leeftijd met alleen loon"]
def werknemer (x : Euro) : Aangifte := eenvoudigeAangifte .nietBereikt x x ⟨0, 0, 0⟩

/-- An employee under the AOW age with wage `x` and overige bezittingen `o` in box 3. -/
@[modelkeuze "invoer: werknemer onder de AOW-leeftijd met loon en overige bezittingen in box 3"]
def werknemerMetBeleggingen (x o : Euro) : Aangifte :=
  eenvoudigeAangifte .nietBereikt x x ⟨0, o, 0⟩

/-- A pensioner who reached the AOW age before the year, with only a pension `x` in box 1. -/
@[modelkeuze "invoer: gepensioneerde boven de AOW-leeftijd met alleen pensioen"]
def gepensioneerde (x : Euro) : Aangifte := eenvoudigeAangifte .bereiktVoorHetJaar x 0 ⟨0, 0, 0⟩

/-- A pensioner past the AOW age with pension `x` and overige bezittingen `o` in box 3. -/
@[modelkeuze "invoer: gepensioneerde boven de AOW-leeftijd met pensioen en box 3-vermogen"]
def gepensioneerdeMetBeleggingen (x o : Euro) : Aangifte :=
  eenvoudigeAangifte .bereiktVoorHetJaar x 0 ⟨0, o, 0⟩

/-- The employee is exactly the return with wage `x` as box 1 income and arbeidsinkomen and every
other input left at its default. -/
theorem werknemer_eq (x : Euro) :
    werknemer x = { overigInkomenWerkEnWoning := x, arbeidsinkomen := x } := rfl

/-- The pensioner is exactly the return with AOW age reached before the year, pension `x` as
box 1 income, no arbeidsinkomen, every other input at its default. -/
theorem gepensioneerde_eq (x : Euro) :
    gepensioneerde x = { aow := .bereiktVoorHetJaar, overigInkomenWerkEnWoning := x,
                         arbeidsinkomen := 0 } := rfl

section Velden
variable (s : Heffingskortingen.AowStatus) (x w : Euro) (v : Box3.Vermogen)
/-- Field of the simple return. -/
@[simp] private theorem ea_aow : (eenvoudigeAangifte s x w v).aow = s := rfl
/-- Field of the simple return. -/
@[simp] private theorem ea_overig :
    (eenvoudigeAangifte s x w v).overigInkomenWerkEnWoning = x := rfl
/-- Field of the simple return. -/
@[simp] private theorem ea_arbeid : (eenvoudigeAangifte s x w v).arbeidsinkomen = w := rfl
/-- Field of the simple return. -/
@[simp] private theorem ea_vermogen : (eenvoudigeAangifte s x w v).vermogen = v := rfl
/-- Field of the simple return. -/
@[simp] private theorem ea_eigenWoning : (eenvoudigeAangifte s x w v).eigenWoning = none := rfl
/-- Field of the simple return. -/
@[simp] private theorem ea_pga : (eenvoudigeAangifte s x w v).persoonsgebondenAftrek = 0 := rfl
/-- Field of the simple return. -/
@[simp] private theorem ea_verl : (eenvoudigeAangifte s x w v).teVerrekenenVerliezen = 0 := rfl
/-- Field of the simple return. -/
@[simp] private theorem ea_oa : (eenvoudigeAangifte s x w v).ondernemersaftrek = 0 := rfl
/-- Field of the simple return. -/
@[simp] private theorem ea_mkb : (eenvoudigeAangifte s x w v).mkbWinstvrijstelling = 0 := rfl
/-- Field of the simple return. -/
@[simp] private theorem ea_tbs :
    (eenvoudigeAangifte s x w v).terbeschikkingstellingsvrijstelling = 0 := rfl
/-- Field of the simple return. -/
@[simp] private theorem ea_ab : (eenvoudigeAangifte s x w v).inkomenAanmerkelijkBelang = 0 := rfl
/-- Field of the simple return. -/
@[simp] private theorem ea_bab :
    (eenvoudigeAangifte s x w v).belastingAanmerkelijkBelang = 0 := rfl
/-- Field of the simple return. -/
@[simp] private theorem ea_wr : (eenvoudigeAangifte s x w v).werkelijkRendement = none := rfl
/-- Field of the simple return. -/
@[simp] private theorem ea_1946 : (eenvoudigeAangifte s x w v).geborenVoor1946 = false := rfl
/-- Field of the simple return. -/
@[simp] private theorem ea_iack : (eenvoudigeAangifte s x w v).iackRecht = false := rfl
/-- Field of the simple return. -/
@[simp] private theorem ea_wajong : (eenvoudigeAangifte s x w v).wajong = false := rfl
/-- Field of the simple return. -/
@[simp] private theorem ea_aok :
    (eenvoudigeAangifte s x w v).alleenstaandeOuderenkortingRecht = false := rfl
end Velden

/-- The 2026 box 1 parameters of the assessment. -/
@[simp] private theorem jaar2026_box1 : jaar2026.box1 = Box1.jaar2026 := rfl
/-- The 2026 table of the assessment. -/
@[simp] private theorem box1_jaar2026_tarief : Box1.jaar2026.tarief = Box1.tarief2026 := rfl
/-- The 2026 box 3 parameters of the assessment. -/
@[simp] private theorem jaar2026_box3 : jaar2026.box3 = Box3.p2026Wettekst := rfl
/-- The 2026 credit parameters of the assessment. -/
@[simp] private theorem jaar2026_kortingen : jaar2026.kortingen = Heffingskortingen.p2026 := rfl

local notation "T" => Box1.belastingWerkEnWoning Box1.tarief2026
local notation "AHK" => Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026
local notation "AK" => Heffingskortingen.arbeidskorting Heffingskortingen.p2026
local notation "OK" => Heffingskortingen.ouderenkorting Heffingskortingen.p2026

/-! ## Small facts about `max` and `min` -/

/-- Nothing above a threshold that is not exceeded. -/
private theorem mz_l {a g : ℚ} (h : a ≤ g) : max 0 (a - g) = 0 := max_eq_left (by linarith)
/-- The whole excess above a threshold that is exceeded. -/
private theorem mz_r {a g : ℚ} (h : g ≤ a) : max 0 (a - g) = a - g := max_eq_right (by linarith)
/-- A floor at nil cannot increase a difference. -/
private theorem max0_sub_le {X Y d : ℚ} (h : X ≤ Y + d) (hd : 0 ≤ d) :
    max 0 X - max 0 Y ≤ d := by
  simp only [max_def]; split_ifs <;> linarith
/-- The excess above a threshold grows with the amount. -/
private theorem max0_mono {a b g : ℚ} (h : a ≤ b) : max 0 (a - g) ≤ max 0 (b - g) :=
  max_le_max le_rfl (by linarith)
/-- The excess above a threshold grows at most as fast as the amount. -/
private theorem max0_lip {a b g : ℚ} (h : a ≤ b) : max 0 (b - g) - max 0 (a - g) ≤ b - a := by
  simp only [max_def]; split_ifs <;> linarith

/-! ## The table of art. 2.10 lid 1 (2026) and the premium -/

/-- Without positive box 1 income there is no box 1 tax. Art. 2.10 lid 1 with the module's
choice for income of nil or less. -/
theorem tariff_nonpositive {x : Euro} (h0 : x ≤ 0) : T x = 0 := by
  simp [Box1.belastingWerkEnWoning, h0]

/-- In the first row the tax is 8,10% of the income: for 0 ≤ x ≤ 38.883, art. 2.10 lid 1. -/
theorem tariff_first_row {x : Euro} (h0 : 0 ≤ x) (h1 : x ≤ 38883) : T x = pct 8.10 * x := by
  unfold Box1.belastingWerkEnWoning
  split_ifs <;> norm_num [Box1.tarief2026, pct] at * <;> linarith

/-- In the second row the tax is the printed € 3.149 plus 37,56% above € 38.883: for
38.883 < x ≤ 78.426, art. 2.10 lid 1. -/
theorem tariff_second_row {x : Euro} (h0 : 38883 < x) (h1 : x ≤ 78426) :
    T x = 3149 + pct 37.56 * (x - 38883) := by
  unfold Box1.belastingWerkEnWoning
  split_ifs <;> norm_num [Box1.tarief2026, pct] at * <;> linarith

/-- In the third row the tax is the printed € 18.001 plus 49,50% above € 78.426: for
x > 78.426, art. 2.10 lid 1. -/
theorem tariff_third_row {x : Euro} (h0 : 78426 < x) : T x = 18001 + pct 49.50 * (x - 78426) := by
  have a : ¬ x ≤ 0 := by linarith
  have b : ¬ x ≤ 38883 := by linarith
  have c : ¬ x ≤ 78426 := by linarith
  simp [Box1.belastingWerkEnWoning, Box1.tarief2026, a, b, c]

/-- The premium is the year's percentage of the box 1 income, floored at nil and capped at
€ 38.883 (Wfsv art. 8 lid 1 and 3, art. 10 lid 1; the floor at nil is the module's choice, the
Wfsv has none). -/
theorem premium_eq (a : Box1.AowPositie) (x : Euro) :
    Box1.premieVolksverzekeringen Box1.jaar2026 a false x
      = Box1.premiepercentage Box1.premies2026 a * min (max 0 x) 38883 := rfl

/-- Under the AOW age the premium is 27,65% (17,90 + 0,10 + 9,65; Wfsv art. 10 and 11). -/
theorem premium_rate_under_aow_age :
    Box1.premiepercentage Box1.premies2026 .onder = pct 27.65 := by
  norm_num [Box1.premiepercentage, Box1.premies2026, pct]

/-- Past the AOW age the premium is 9,75% (Anw 0,10 + Wlz 9,65; Wfsv art. 10 lid 2). -/
theorem premium_rate_past_aow_age :
    Box1.premiepercentage Box1.premies2026 .erboven = pct 9.75 := by
  norm_num [Box1.premiepercentage, Box1.premies2026, pct]

/-- The premium base below nil is nil. -/
private theorem pb_nonpos {x : Euro} (h : x ≤ 0) : min (max 0 x) 38883 = 0 := by
  rw [max_eq_left h, min_eq_left (by norm_num)]
/-- The premium base in the first row is the income. -/
private theorem pb_mid {x : Euro} (h0 : 0 ≤ x) (h1 : x ≤ 38883) : min (max 0 x) 38883 = x := by
  rw [max_eq_right h0, min_eq_left h1]
/-- The premium base above € 38.883 is € 38.883. -/
private theorem pb_high {x : Euro} (h : 38883 ≤ x) : min (max 0 x) 38883 = 38883 := by
  rw [max_eq_right (by linarith), min_eq_right h]

/-- Every box 1 income falls in one of four cases for tax and premium base (art. 2.10 lid 1,
Wfsv art. 8 lid 3). -/
private theorem tariff_cases (t : Euro) :
    (t ≤ 0 ∧ T t = 0 ∧ min (max 0 t) 38883 = 0) ∨
    (0 ≤ t ∧ t ≤ 38883 ∧ T t = pct 8.10 * t ∧ min (max 0 t) 38883 = t) ∨
    (38883 < t ∧ t ≤ 78426 ∧ T t = 3149 + pct 37.56 * (t - 38883) ∧
      min (max 0 t) 38883 = 38883) ∨
    (78426 < t ∧ T t = 18001 + pct 49.50 * (t - 78426) ∧ min (max 0 t) 38883 = 38883) := by
  rcases le_or_gt t 0 with h0 | h0
  · exact Or.inl ⟨h0, tariff_nonpositive h0, pb_nonpos h0⟩
  rcases le_or_gt t 38883 with h1 | h1
  · exact Or.inr (Or.inl ⟨h0.le, h1, tariff_first_row h0.le h1, pb_mid h0.le h1⟩)
  rcases le_or_gt t 78426 with h2 | h2
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, tariff_second_row h1 h2, pb_high h1.le⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h2, tariff_third_row h2, pb_high (by linarith)⟩))

/-- Up to € 78.426, tax plus premium never rise faster than 37,56% of the extra income, for any
premium rate up to 27,65%: the first row (8,10% plus at most 27,65%) is slower, and the step down
of kolom III at € 38.883 only lowers the sum. Art. 2.10 lid 1, Wfsv art. 8 lid 3 and 10. -/
theorem tax_and_premium_slope_le_low (r : ℚ) (hr : r ≤ pct 27.65) {x y : Euro}
    (hxy : x ≤ y) (hy : y ≤ 78426) :
    T y + r * min (max 0 y) 38883 - (T x + r * min (max 0 x) 38883) ≤ pct 37.56 * (y - x) := by
  have hm : min (max 0 x) 38883 ≤ min (max 0 y) 38883 := min_le_min (max_le_max le_rfl hxy) le_rfl
  have key : r * (min (max 0 y) 38883 - min (max 0 x) 38883)
      ≤ pct 27.65 * (min (max 0 y) 38883 - min (max 0 x) 38883) :=
    mul_le_mul_of_nonneg_right hr (by linarith)
  rcases tariff_cases x with ⟨hx1, hTx, hmx⟩ | ⟨hx1, hx2, hTx, hmx⟩ | ⟨hx1, hx2, hTx, hmx⟩ |
      ⟨hx1, hTx, hmx⟩ <;>
    rcases tariff_cases y with ⟨hy1, hTy, hmy⟩ | ⟨hy1, hy2, hTy, hmy⟩ | ⟨hy1, hy2, hTy, hmy⟩ |
      ⟨hy1, hTy, hmy⟩ <;>
    simp only [hTx, hTy, hmx, hmy, pct] at key ⊢ <;> linarith

/-- From € 78.426 up, tax plus premium never rise faster than 49,50% of the extra income: the
premium is at its cap and the step down of kolom III at € 78.426 only lowers the tax.
Art. 2.10 lid 1, Wfsv art. 8 lid 3. -/
theorem tax_and_premium_slope_le_high (r : ℚ) {x y : Euro} (hx : 78426 ≤ x) (hxy : x ≤ y) :
    T y + r * min (max 0 y) 38883 - (T x + r * min (max 0 x) 38883) ≤ pct 49.50 * (y - x) := by
  rcases tariff_cases x with ⟨hx1, hTx, hmx⟩ | ⟨hx1, hx2, hTx, hmx⟩ | ⟨hx1, hx2, hTx, hmx⟩ |
      ⟨hx1, hTx, hmx⟩ <;>
    rcases tariff_cases y with ⟨hy1, hTy, hmy⟩ | ⟨hy1, hy2, hTy, hmy⟩ | ⟨hy1, hy2, hTy, hmy⟩ |
      ⟨hy1, hTy, hmy⟩ <;>
    simp only [hTx, hTy, hmx, hmy, pct] at ⊢ <;> linarith

/-! ## The credits (art. 8.10, 8.11, 8.17) in closed form -/

/-- The arbeidskorting with the 2026 figures written out (art. 8.11 lid 2). -/
private theorem ak_eq (w : Euro) : AK w =
    max 0 (min (min (min (pct 8.324 * w) 996 + pct 31.009 * max 0 (w - 11965)) 5300
      + pct 1.950 * max 0 (w - 25845)) 5685 - pct 6.51 * max 0 (w - 45592)) := rfl

/-- The algemene heffingskorting with the 2026 figures written out (art. 8.10 lid 2). -/
private theorem ahk_eq (v : Euro) : AHK v = max 0 (3115 - pct 6.398 * max 0 (v - 29736)) := rfl

/-- The ouderenkorting with the 2026 figures written out (art. 8.17 lid 2). -/
private theorem ok_eq (v : Euro) : OK v = max 0 (2067 - pct 15 * max 0 (v - 46002)) := rfl

/-- Without arbeidsinkomen there is no arbeidskorting (art. 8.11 lid 2, floor of onderdeel d). -/
theorem arbeidskorting_nonpositive {w : Euro} (h1 : w ≤ 0) : AK w = 0 := by
  rw [ak_eq, mz_l (by linarith : w ≤ 11965), mz_l (by linarith : w ≤ 25845),
    mz_l (by linarith : w ≤ 45592)]
  simp only [mul_zero, add_zero, sub_zero]
  rw [min_eq_left (show pct 8.324 * w ≤ 996 by norm_num [pct]; linarith),
    min_eq_left (show pct 8.324 * w ≤ 5300 by norm_num [pct]; linarith),
    min_eq_left (show pct 8.324 * w ≤ 5685 by norm_num [pct]; linarith),
    max_eq_left (show pct 8.324 * w ≤ 0 by norm_num [pct]; linarith)]

/-- Up to € 11.965 the arbeidskorting is 8,324% of the arbeidsinkomen (art. 8.11 lid 2 a). -/
theorem arbeidskorting_upto_11965 {w : Euro} (h0 : 0 ≤ w) (h1 : w ≤ 11965) :
    AK w = pct 8.324 * w := by
  rw [ak_eq, mz_l (by linarith : w ≤ 11965), mz_l (by linarith : w ≤ 25845),
    mz_l (by linarith : w ≤ 45592)]
  simp only [mul_zero, add_zero, sub_zero]
  rw [min_eq_left (show pct 8.324 * w ≤ 996 by norm_num [pct]; linarith),
    min_eq_left (show pct 8.324 * w ≤ 5300 by norm_num [pct]; linarith),
    min_eq_left (show pct 8.324 * w ≤ 5685 by norm_num [pct]; linarith),
    max_eq_right (show 0 ≤ pct 8.324 * w by norm_num [pct]; linarith)]

/-- From € 11.965 until the a-part reaches its € 996 maximum at 996 / 8,324% = 24.900.000/2.081
(≈ € 11.965,40), the arbeidskorting builds up at 8,324% + 31,009% (art. 8.11 lid 2 a and b). -/
theorem arbeidskorting_double_build_up {w : Euro} (h0 : 11965 ≤ w) (h1 : w ≤ 24900000 / 2081) :
    AK w = pct 8.324 * w + pct 31.009 * (w - 11965) := by
  rw [ak_eq, mz_r (by linarith : 11965 ≤ w), mz_l (by linarith : w ≤ 25845),
    mz_l (by linarith : w ≤ 45592)]
  simp only [mul_zero, add_zero, sub_zero]
  rw [min_eq_left (show pct 8.324 * w ≤ 996 by norm_num [pct]; linarith),
    min_eq_left (show pct 8.324 * w + pct 31.009 * (w - 11965) ≤ 5300 by
      norm_num [pct]; linarith),
    min_eq_left (show pct 8.324 * w + pct 31.009 * (w - 11965) ≤ 5685 by
      norm_num [pct]; linarith),
    max_eq_right (show 0 ≤ pct 8.324 * w + pct 31.009 * (w - 11965) by
      norm_num [pct]; linarith)]

/-- From ≈ € 11.965,40 until a and b together reach € 5.300 at 11.965 + 4.304 / 31,009% =
801.422.685/31.009 (≈ € 25.844,84), the arbeidskorting is € 996 plus 31,009% above € 11.965
(art. 8.11 lid 2 a and b). -/
theorem arbeidskorting_b_build_up {w : Euro} (h0 : 24900000 / 2081 ≤ w)
    (h1 : w ≤ 801422685 / 31009) : AK w = 996 + pct 31.009 * (w - 11965) := by
  rw [ak_eq, mz_r (by linarith : 11965 ≤ w), mz_l (by linarith : w ≤ 25845),
    mz_l (by linarith : w ≤ 45592)]
  simp only [mul_zero, add_zero, sub_zero]
  rw [min_eq_right (show 996 ≤ pct 8.324 * w by norm_num [pct]; linarith),
    min_eq_left (show 996 + pct 31.009 * (w - 11965) ≤ 5300 by norm_num [pct]; linarith),
    min_eq_left (show 996 + pct 31.009 * (w - 11965) ≤ 5685 by norm_num [pct]; linarith),
    max_eq_right (show 0 ≤ 996 + pct 31.009 * (w - 11965) by norm_num [pct]; linarith)]

/-- From ≈ € 25.844,84 to € 25.845 the arbeidskorting stays at € 5.300 (art. 8.11 lid 2 b). -/
theorem arbeidskorting_first_plateau {w : Euro} (h0 : 801422685 / 31009 ≤ w) (h1 : w ≤ 25845) :
    AK w = 5300 := by
  rw [ak_eq, mz_r (by linarith : 11965 ≤ w), mz_l (by linarith : w ≤ 25845),
    mz_l (by linarith : w ≤ 45592)]
  simp only [mul_zero, add_zero, sub_zero]
  rw [min_eq_right (show 996 ≤ pct 8.324 * w by norm_num [pct]; linarith),
    min_eq_right (show 5300 ≤ 996 + pct 31.009 * (w - 11965) by norm_num [pct]; linarith),
    min_eq_left (show (5300 : ℚ) ≤ 5685 by norm_num), max_eq_right (by norm_num)]

/-- From € 25.845 until the € 5.685 maximum at 25.845 + 385 / 1,950% = 1.777.955/39
(≈ € 45.588,59), the arbeidskorting is € 5.300 plus 1,950% above € 25.845 (art. 8.11 lid 2 c). -/
theorem arbeidskorting_c_build_up {w : Euro} (h0 : 25845 ≤ w) (h1 : w ≤ 1777955 / 39) :
    AK w = 5300 + pct 1.950 * (w - 25845) := by
  rw [ak_eq, mz_r (by linarith : 11965 ≤ w), mz_r (by linarith : 25845 ≤ w),
    mz_l (by linarith : w ≤ 45592)]
  simp only [mul_zero, sub_zero]
  rw [min_eq_right (show 996 ≤ pct 8.324 * w by norm_num [pct]; linarith),
    min_eq_right (show 5300 ≤ 996 + pct 31.009 * (w - 11965) by norm_num [pct]; linarith),
    min_eq_left (show 5300 + pct 1.950 * (w - 25845) ≤ 5685 by norm_num [pct]; linarith),
    max_eq_right (show 0 ≤ 5300 + pct 1.950 * (w - 25845) by norm_num [pct]; linarith)]

/-- From ≈ € 45.588,59 to € 45.592 the arbeidskorting is at its € 5.685 maximum
(art. 8.11 lid 2 c). -/
theorem arbeidskorting_maximum {w : Euro} (h0 : 1777955 / 39 ≤ w) (h1 : w ≤ 45592) :
    AK w = 5685 := by
  rw [ak_eq, mz_r (by linarith : 11965 ≤ w), mz_r (by linarith : 25845 ≤ w),
    mz_l (by linarith : w ≤ 45592)]
  simp only [mul_zero, sub_zero]
  rw [min_eq_right (show 996 ≤ pct 8.324 * w by norm_num [pct]; linarith),
    min_eq_right (show 5300 ≤ 996 + pct 31.009 * (w - 11965) by norm_num [pct]; linarith),
    min_eq_right (show 5685 ≤ 5300 + pct 1.950 * (w - 25845) by norm_num [pct]; linarith),
    max_eq_right (by norm_num)]

/-- From € 45.592 the arbeidskorting falls by 6,51% until it is nil at 45.592 + 5.685 / 6,51% =
86.530.392/651 (≈ € 132.919,19) (art. 8.11 lid 2 d). -/
theorem arbeidskorting_phase_out {w : Euro} (h0 : 45592 ≤ w) (h1 : w ≤ 86530392 / 651) :
    AK w = 5685 - pct 6.51 * (w - 45592) := by
  rw [ak_eq, mz_r (by linarith : 11965 ≤ w), mz_r (by linarith : 25845 ≤ w),
    mz_r (by linarith : 45592 ≤ w)]
  rw [min_eq_right (show 996 ≤ pct 8.324 * w by norm_num [pct]; linarith),
    min_eq_right (show 5300 ≤ 996 + pct 31.009 * (w - 11965) by norm_num [pct]; linarith),
    min_eq_right (show 5685 ≤ 5300 + pct 1.950 * (w - 25845) by norm_num [pct]; linarith),
    max_eq_right (show 0 ≤ 5685 - pct 6.51 * (w - 45592) by norm_num [pct]; linarith)]

/-- From ≈ € 132.919,19 there is no arbeidskorting (art. 8.11 lid 2 d, «niet verder dan tot
nihil»). -/
theorem arbeidskorting_nil {w : Euro} (h0 : 86530392 / 651 ≤ w) : AK w = 0 := by
  rw [ak_eq, mz_r (by linarith : 11965 ≤ w), mz_r (by linarith : 25845 ≤ w),
    mz_r (by linarith : 45592 ≤ w)]
  rw [min_eq_right (show 996 ≤ pct 8.324 * w by norm_num [pct]; linarith),
    min_eq_right (show 5300 ≤ 996 + pct 31.009 * (w - 11965) by norm_num [pct]; linarith),
    min_eq_right (show 5685 ≤ 5300 + pct 1.950 * (w - 25845) by norm_num [pct]; linarith),
    max_eq_left (show 5685 - pct 6.51 * (w - 45592) ≤ 0 by norm_num [pct]; linarith)]

/-- An extra euro of arbeidsinkomen never lowers the arbeidskorting by more than 6,51 cents:
for s ≤ t, AK(s) − AK(t) ≤ 6,51% · (t − s) (art. 8.11 lid 2; a, b and c only add). -/
theorem arbeidskorting_drop_le {s t : Euro} (h : s ≤ t) : AK s - AK t ≤ pct 6.51 * (t - s) := by
  rw [ak_eq, ak_eq]
  have hA : min (pct 8.324 * s) 996 ≤ min (pct 8.324 * t) 996 :=
    min_le_min (by norm_num [pct]; linarith) le_rfl
  have hAB := min_le_min (add_le_add hA (mul_le_mul_of_nonneg_left (max0_mono (g := 11965) h)
    (by norm_num [pct] : (0 : ℚ) ≤ pct 31.009))) (le_refl (5300 : ℚ))
  have hABC := min_le_min (add_le_add hAB (mul_le_mul_of_nonneg_left (max0_mono (g := 25845) h)
    (by norm_num [pct] : (0 : ℚ) ≤ pct 1.950))) (le_refl (5685 : ℚ))
  have hD := mul_le_mul_of_nonneg_left (max0_lip (g := 45592) h)
    (by norm_num [pct] : (0 : ℚ) ≤ pct 6.51)
  apply max0_sub_le _ (by norm_num [pct]; linarith)
  linarith

/-- The arbeidskorting is never more than € 5.685 (art. 8.11 lid 2 c). -/
theorem arbeidskorting_le (w : Euro) : AK w ≤ 5685 := by
  rw [ak_eq]
  apply max_le (by norm_num)
  have := min_le_right (min (min (pct 8.324 * w) 996 + pct 31.009 * max 0 (w - 11965)) 5300
      + pct 1.950 * max 0 (w - 25845)) 5685
  have h2 : 0 ≤ pct 6.51 * max 0 (w - 45592) :=
    mul_nonneg (by norm_num [pct]) (le_max_left _ _)
  linarith

/-- Up to a verzamelinkomen of € 29.736 the algemene heffingskorting is the full € 3.115
(art. 8.10 lid 2). -/
theorem ahk_full {v : Euro} (h : v ≤ 29736) : AHK v = 3115 := by
  rw [ahk_eq, mz_l h, mul_zero, sub_zero, max_eq_right (by norm_num)]

/-- Above € 29.736 the algemene heffingskorting falls by 6,398% until it is nil at
29.736 + 3.115 / 6,398% = 250.875.464/3.199 (≈ € 78.423,09) (art. 8.10 lid 2). -/
theorem ahk_phase_out {v : Euro} (h0 : 29736 ≤ v) (h1 : v ≤ 250875464 / 3199) :
    AHK v = 3115 - pct 6.398 * (v - 29736) := by
  rw [ahk_eq, mz_r h0, max_eq_right (by norm_num [pct]; linarith)]

/-- From ≈ € 78.423,09 there is no algemene heffingskorting (art. 8.10 lid 2). -/
theorem ahk_nil {v : Euro} (h0 : 250875464 / 3199 ≤ v) : AHK v = 0 := by
  rw [ahk_eq, mz_r (by linarith : 29736 ≤ v), max_eq_left (by norm_num [pct]; linarith)]

/-- An extra euro of verzamelinkomen never lowers the algemene heffingskorting by more than
6,398 cents (art. 8.10 lid 2). -/
theorem ahk_drop_le {s t : Euro} (h : s ≤ t) : AHK s - AHK t ≤ pct 6.398 * (t - s) := by
  rw [ahk_eq, ahk_eq]
  have hD := mul_le_mul_of_nonneg_left (max0_lip (g := 29736) h)
    (by norm_num [pct] : (0 : ℚ) ≤ pct 6.398)
  apply max0_sub_le _ (by norm_num [pct]; linarith)
  linarith

/-- The algemene heffingskorting is never more than € 3.115 (art. 8.10 lid 2). -/
theorem ahk_le (v : Euro) : AHK v ≤ 3115 := by
  rw [ahk_eq]
  exact max_le (by norm_num) (by
    have : 0 ≤ pct 6.398 * max 0 (v - 29736) := mul_nonneg (by norm_num [pct]) (le_max_left _ _)
    linarith)

/-- Up to a verzamelinkomen of € 46.002 the ouderenkorting is the full € 2.067
(art. 8.17 lid 2). -/
theorem ouderenkorting_full {v : Euro} (h : v ≤ 46002) : OK v = 2067 := by
  rw [ok_eq, mz_l h, mul_zero, sub_zero, max_eq_right (by norm_num)]

/-- From € 46.002 the ouderenkorting falls by 15% until it is nil at exactly € 59.782
(art. 8.17 lid 2). -/
theorem ouderenkorting_phase_out {v : Euro} (h0 : 46002 ≤ v) (h1 : v ≤ 59782) :
    OK v = 2067 - pct 15 * (v - 46002) := by
  rw [ok_eq, mz_r h0, max_eq_right (by norm_num [pct]; linarith)]

/-- From € 59.782 there is no ouderenkorting (art. 8.17 lid 2). -/
theorem ouderenkorting_nil {v : Euro} (h0 : 59782 ≤ v) : OK v = 0 := by
  rw [ok_eq, mz_r (by linarith : 46002 ≤ v), max_eq_left (by norm_num [pct]; linarith)]

/-- An extra euro of verzamelinkomen never lowers the ouderenkorting by more than 15 cents
(art. 8.17 lid 2). -/
theorem ouderenkorting_drop_le {s t : Euro} (h : s ≤ t) : OK s - OK t ≤ pct 15 * (t - s) := by
  rw [ok_eq, ok_eq]
  have hD := mul_le_mul_of_nonneg_left (max0_lip (g := 46002) h)
    (by norm_num [pct] : (0 : ℚ) ≤ pct 15)
  apply max0_sub_le _ (by norm_num [pct]; linarith)
  linarith

/-- The ouderenkorting is never more than € 2.067 (art. 8.17 lid 2). -/
theorem ouderenkorting_le (v : Euro) : OK v ≤ 2067 := by
  rw [ok_eq]
  exact max_le (by norm_num) (by
    have : 0 ≤ pct 15 * max 0 (v - 46002) := mul_nonneg (by norm_num [pct]) (le_max_left _ _)
    linarith)

/-- Under the AOW age, with all premiums due all year, the combined credit before the cap is the
algemene heffingskorting plus the arbeidskorting: the split of art. 8.3 to 8.6 hands out all of
it (no IACK, Wajong, ouderenkorting or green investments here). -/
theorem credits_under_aow_age (vz w : Euro) :
    Heffingskortingen.gecombineerdeHeffingskortingVoorMaximum Heffingskortingen.p2026
      { verzamelinkomen := vz, arbeidsinkomen := w, aow := .nietBereikt } = AHK vz + AK w := by
  simp only [Heffingskortingen.gecombineerdeHeffingskortingVoorMaximum,
    Heffingskortingen.heffingskortingInkomstenbelasting,
    Heffingskortingen.heffingskortingVolksverzekeringen, Heffingskortingen.heffingskortingAow,
    Heffingskortingen.heffingskortingAnw, Heffingskortingen.heffingskortingWlz,
    Heffingskortingen.deelMetAowDeel, Heffingskortingen.deelZonderAowDeel,
    Heffingskortingen.kortingen, Heffingskortingen.gecombineerdHeffingspercentage,
    Heffingskortingen.premieplichtIngezetene, Heffingskortingen.premieplichtAowFractie,
    Heffingskortingen.ouderenkortingGeldt, Heffingskortingen.inkomensafhankelijkeCombinatiekorting,
    Heffingskortingen.jonggehandicaptenkorting, Heffingskortingen.jonggehandicaptenkortingGeldt,
    Heffingskortingen.alleenstaandeOuderenkorting, Heffingskortingen.kortingGroeneBeleggingen]
  generalize AHK vz = a
  generalize AK w = b
  norm_num [Heffingskortingen.p2026, pct]
  ring

/-- Past the AOW age (reached before the year) a pensioner gets 357/715 (= 17,85/35,75) of the
algemene heffingskorting and arbeidskorting, because the AOW part is dropped, and the whole
ouderenkorting (art. 8.3 to 8.7, Wfsv art. 12 lid 1). -/
theorem credits_past_aow_age (vz w : Euro) :
    Heffingskortingen.gecombineerdeHeffingskortingVoorMaximum Heffingskortingen.p2026
      { verzamelinkomen := vz, arbeidsinkomen := w, aow := .bereiktVoorHetJaar }
      = (AHK vz + AK w) * (357 / 715) + OK vz := by
  simp only [Heffingskortingen.gecombineerdeHeffingskortingVoorMaximum,
    Heffingskortingen.heffingskortingInkomstenbelasting,
    Heffingskortingen.heffingskortingVolksverzekeringen, Heffingskortingen.heffingskortingAow,
    Heffingskortingen.heffingskortingAnw, Heffingskortingen.heffingskortingWlz,
    Heffingskortingen.deelMetAowDeel, Heffingskortingen.deelZonderAowDeel,
    Heffingskortingen.kortingen, Heffingskortingen.gecombineerdHeffingspercentage,
    Heffingskortingen.premieplichtIngezetene, Heffingskortingen.premieplichtAowFractie,
    Heffingskortingen.ouderenkortingGeldt, Heffingskortingen.inkomensafhankelijkeCombinatiekorting,
    Heffingskortingen.jonggehandicaptenkorting, Heffingskortingen.jonggehandicaptenkortingGeldt,
    Heffingskortingen.alleenstaandeOuderenkorting, Heffingskortingen.kortingGroeneBeleggingen]
  generalize AHK vz = a
  generalize AK w = b
  generalize OK vz = c
  norm_num [Heffingskortingen.p2026, pct]
  ring

/-- With only overige bezittingen `o` in box 3, the deemed box 3 benefit is 6% of the part above
the € 59.357 heffingvrij vermogen (art. 5.2 lid 1 and 2, 5.3, 5.5; no debts). -/
theorem box3_voordeel_other_assets (o : Euro) :
    Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst ⟨0, o, 0⟩ = pct 6 * max 0 (o - 59357) := by
  simp only [Box3.voordeelUitSparenEnBeleggen, Box3.effectiefRendementspercentage, Box3.rendement,
    Box3.rendementsgrondslag, Box3.grondslagSparenEnBeleggen, Box3.schuldenInAanmerking,
    Box3.schuldendrempelVan, Box3.heffingvrijVermogenVan, voorZoverMeerDan, Box3.p2026Wettekst]
  rw [max_eq_left (by norm_num : (0:ℚ) - 3800 ≤ 0)]
  simp only [mul_zero, zero_add, sub_zero]
  rcases le_or_gt o 59357 with h | h
  · rw [max_eq_left (by linarith : o - 59357 ≤ 0), mul_zero, mul_zero]
  · rw [max_eq_right (by linarith : (0:ℚ) ≤ o - 59357),
      max_eq_right (by norm_num [pct]; linarith : (0:ℚ) ≤ pct 6 * o)]
    field_simp

/-! ## The whole assessment for the simple return -/

/-- For a simple return, what is due is the table tax plus premium plus 36% of the box 3
benefit, minus the combined credit before the cap (computed on the verzamelinkomen, box 1 income
plus box 3 benefit, and on the arbeidsinkomen `w`), floored at nil. Art. 2.7, 2.10, 2.13, 2.18,
8.8, Wfsv art. 9 and 10. -/
theorem due_simple_return (s : Heffingskortingen.AowStatus) (x w : Euro) (v : Box3.Vermogen) :
    verschuldigd jaar2026 (eenvoudigeAangifte s x w v) =
      max 0 (T x + Box1.premieVolksverzekeringen Box1.jaar2026 (aowPositie s) false x
        + pct 36 * max 0 (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst v)
        - Heffingskortingen.gecombineerdeHeffingskortingVoorMaximum Heffingskortingen.p2026
            { verzamelinkomen := x + max 0 (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst v)
              arbeidsinkomen := w
              aow := s }) := by
  have h1 : saldoEigenWoning jaar2026 (eenvoudigeAangifte s x w v) = 0 := rfl
  have h2 : persoonsgebondenAftrekBox1 jaar2026 (eenvoudigeAangifte s x w v) = 0 := by
    simp [persoonsgebondenAftrekBox1, h1]
  have h3 : inkomenWerkEnWoning jaar2026 (eenvoudigeAangifte s x w v) = x := by
    simp [inkomenWerkEnWoning, h1, h2]
  have h4 : belastbaarInkomenWerkEnWoning jaar2026 (eenvoudigeAangifte s x w v) = x := by
    simp [belastbaarInkomenWerkEnWoning, h3]
  have h5 : Box1.somGrondslagverminderendePosten
      (grondslagverminderendePosten jaar2026 (eenvoudigeAangifte s x w v)) = 0 := by
    simp [Box1.somGrondslagverminderendePosten, grondslagverminderendePosten, h2,
      aftrekbareKostenEigenWoning]
  have h6 : heffingBox1 jaar2026 (eenvoudigeAangifte s x w v) =
      T x + Box1.premieVolksverzekeringen Box1.jaar2026 (aowPositie s) false x := by
    have hn : (0 : ℚ) ≤ Box1.tarief2026.percentageTariefsaanpassing := by
      simp [Box1.tarief2026, pct]; norm_num
    simp only [heffingBox1, Box1.gecombineerdeHeffingBox1, h4, h5, Box1.belastingBox1,
      Box1.tariefsaanpassing, Box1.tabel, ea_1946, ea_aow, jaar2026_box1, mul_zero,
      Bool.false_eq_true, ite_false, box1_jaar2026_tarief, voorZoverMeerDan]
    rw [min_eq_right (mul_nonneg hn (le_max_left _ _)), add_zero]
  have h7 : belastbaarInkomenSparenEnBeleggen jaar2026 (eenvoudigeAangifte s x w v)
      = max 0 (Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst v) := by
    simp [belastbaarInkomenSparenEnBeleggen, Box3.belastbaarInkomenSparenEnBeleggen,
      Box3.inkomenVoorPersoonsgebondenAftrek, h2, voordeelSparenEnBeleggen, verminderdTotNihil]
  have h8 : inkomenAanmerkelijkBelangNaAftrek jaar2026 (eenvoudigeAangifte s x w v) = 0 :=
    inkomenAanmerkelijkBelangNaAftrek_of_zero _ _ rfl
  unfold verschuldigd
  rw [Heffingskortingen.verschuldigd_eq]
  simp only [gecombineerdeInkomensheffing, belastingSparenEnBeleggen, Box3.belastingBox3, h6, h7,
    persoon, verzamelinkomen, h3, h8, ea_bab, ea_ab, add_zero, jaar2026_box3, jaar2026_kortingen]
  simp [Box3.p2026Wettekst]

/-- The verzamelinkomen of a simple return with overige bezittingen `o` is the box 1 income plus
6% of the wealth above € 59.357 (art. 2.18, 5.2). -/
theorem verzamelinkomen_simple_return (s : Heffingskortingen.AowStatus) (x w o : Euro) :
    verzamelinkomen jaar2026 (eenvoudigeAangifte s x w ⟨0, o, 0⟩)
      = x + pct 6 * max 0 (o - 59357) := by
  have hV := box3_voordeel_other_assets o
  have hV0 : 0 ≤ pct 6 * max 0 (o - 59357) := mul_nonneg (by norm_num [pct]) (le_max_left _ _)
  have h1 : saldoEigenWoning jaar2026 (eenvoudigeAangifte s x w ⟨0, o, 0⟩) = 0 := rfl
  have h2 : persoonsgebondenAftrekBox1 jaar2026 (eenvoudigeAangifte s x w ⟨0, o, 0⟩) = 0 := by
    simp [persoonsgebondenAftrekBox1, h1]
  have h8 : inkomenAanmerkelijkBelangNaAftrek jaar2026 (eenvoudigeAangifte s x w ⟨0, o, 0⟩) = 0 :=
    inkomenAanmerkelijkBelangNaAftrek_of_zero _ _ rfl
  simp only [verzamelinkomen, inkomenWerkEnWoning, belastbaarInkomenSparenEnBeleggen, h8,
    Box3.belastbaarInkomenSparenEnBeleggen, Box3.inkomenVoorPersoonsgebondenAftrek,
    voordeelSparenEnBeleggen, verminderdTotNihil, h1, h2, ea_overig, ea_ab, ea_wr, ea_pga,
    ea_vermogen, jaar2026_box3, hV, sub_zero, add_zero, max_eq_right hV0]

/-- The box 3 benefit of a simple return with overige bezittingen `o` (art. 5.2). -/
theorem voordeel_simple_return (s : Heffingskortingen.AowStatus) (x w o : Euro) :
    voordeelSparenEnBeleggen jaar2026 (eenvoudigeAangifte s x w ⟨0, o, 0⟩)
      = pct 6 * max 0 (o - 59357) := box3_voordeel_other_assets o

/-- What an employee with wage `x` and overige bezittingen `o` owes: table tax plus 27,65% premium
up to € 38.883 plus 36% of the box 3 benefit, minus the algemene heffingskorting on the
verzamelinkomen and the arbeidskorting on the wage, floored at nil. -/
theorem due_employee_with_box3 (x o : Euro) :
    verschuldigd jaar2026 (werknemerMetBeleggingen x o) =
      max 0 (T x + pct 27.65 * min (max 0 x) 38883 + pct 36 * (pct 6 * max 0 (o - 59357))
        - (AHK (x + pct 6 * max 0 (o - 59357)) + AK x)) := by
  have hV0 : 0 ≤ pct 6 * max 0 (o - 59357) := mul_nonneg (by norm_num [pct]) (le_max_left _ _)
  rw [werknemerMetBeleggingen, due_simple_return, box3_voordeel_other_assets, max_eq_right hV0,
    credits_under_aow_age, premium_eq]
  simp only [aowPositie, premium_rate_under_aow_age]

/-- What an employee with only wage `x` owes: max(0, T(x) + 27,65% · min(max(0, x), 38.883) −
AHK(x) − AK(x)). Art. 2.7, 2.10 lid 1, 8.8, 8.10, 8.11; Wfsv art. 8 lid 3, 9, 10. -/
theorem due_employee (x : Euro) :
    verschuldigd jaar2026 (werknemer x) =
      max 0 (T x + pct 27.65 * min (max 0 x) 38883 - (AHK x + AK x)) := by
  rw [show werknemer x = werknemerMetBeleggingen x 0 from rfl]
  have := due_employee_with_box3 x 0
  rw [mz_l (by norm_num : (0 : ℚ) ≤ 59357)] at this
  simpa using this

/-- What a pensioner with pension `x` and overige bezittingen `o` owes: table tax plus 9,75%
premium up to € 38.883 plus 36% of the box 3 benefit, minus 357/715 of the algemene
heffingskorting and the whole ouderenkorting, both on the verzamelinkomen, floored at nil. -/
theorem due_pensioner_with_box3 (x o : Euro) :
    verschuldigd jaar2026 (gepensioneerdeMetBeleggingen x o) =
      max 0 (T x + pct 9.75 * min (max 0 x) 38883 + pct 36 * (pct 6 * max 0 (o - 59357))
        - (AHK (x + pct 6 * max 0 (o - 59357)) * (357 / 715)
          + OK (x + pct 6 * max 0 (o - 59357)))) := by
  have hV0 : 0 ≤ pct 6 * max 0 (o - 59357) := mul_nonneg (by norm_num [pct]) (le_max_left _ _)
  rw [gepensioneerdeMetBeleggingen, due_simple_return, box3_voordeel_other_assets,
    max_eq_right hV0, credits_past_aow_age, premium_eq, arbeidskorting_nonpositive le_rfl,
    add_zero]
  simp only [aowPositie, premium_rate_past_aow_age]

/-- What a pensioner with only pension `x` owes: max(0, T(x) + 9,75% · min(max(0, x), 38.883) −
357/715 · AHK(x) − OK(x)). Art. 2.7, 2.10 lid 1, 8.3 to 8.8, 8.10, 8.17; Wfsv art. 10, 12. -/
theorem due_pensioner (x : Euro) :
    verschuldigd jaar2026 (gepensioneerde x) =
      max 0 (T x + pct 9.75 * min (max 0 x) 38883 - (AHK x * (357 / 715) + OK x)) := by
  rw [show gepensioneerde x = gepensioneerdeMetBeleggingen x 0 from rfl]
  have := due_pensioner_with_box3 x 0
  rw [mz_l (by norm_num : (0 : ℚ) ≤ 59357)] at this
  simpa using this

/-! ## Employee under the AOW age, wage only: the marginal rate on every range

Rate = 8,10% or 37,56% or 49,50% (art. 2.10 lid 1) + 27,65% up to € 38.883 (Wfsv art. 8 lid 3,
10) − the build-up or + the phase-out of the arbeidskorting (art. 8.11 lid 2) + the phase-out of
the algemene heffingskorting (art. 8.10 lid 2). The credits never exceed the levy from
≈ € 11.357,84 on, so the cap of art. 8.8 binds only below that. -/

/-- An employee earning at most 155.750.000/13.713 (≈ € 11.357,84) owes nothing: the algemene
heffingskorting and the arbeidskorting cover all tax and premium.

For all x ≤ 155750000/13713: verschuldigd = 0. Art. 2.10 lid 1, Wfsv art. 10, art. 8.8,
8.10 lid 2, 8.11 lid 2 a. Model: the arbeidskorting is the formula of art. 8.11 lid 2, first
sentence; a higher arbeidskorting granted through the wage tax (second sentence) would move this
point up. -/
theorem employee_due_nil_upto_11357 {x : Euro} (h : x ≤ 155750000 / 13713) :
    verschuldigd jaar2026 (werknemer x) = 0 := by
  rw [due_employee]
  apply max_eq_left
  rcases le_or_gt x 0 with h0 | h0
  · rw [tariff_nonpositive h0, pb_nonpos h0, ahk_full (by linarith), arbeidskorting_nonpositive h0]
    norm_num
  · rw [tariff_first_row h0.le (by linarith), pb_mid h0.le (by linarith), ahk_full (by linarith),
      arbeidskorting_upto_11965 h0.le (by linarith)]
    norm_num [pct]; linarith

/-- From ≈ € 11.357,84 to € 11.965 an employee pays 27,426 cents of each extra euro: 8,10% tax
plus 27,65% premium minus the 8,324% arbeidskorting build-up.

For 155750000/13713 ≤ x ≤ y ≤ 11965: due(y) − due(x) = 27,426% · (y − x). Art. 2.10 lid 1,
Wfsv art. 8 lid 3 and 10, art. 8.8, 8.10 lid 2, 8.11 lid 2 a. -/
theorem employee_marginal_rate_11357_to_11965 {x y : Euro} (hx : 155750000 / 13713 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 11965) :
    verschuldigd jaar2026 (werknemer y) - verschuldigd jaar2026 (werknemer x)
      = pct 27.426 * (y - x) := by
  rw [due_employee, due_employee, tariff_first_row (x := x) (by linarith) (by linarith),
    tariff_first_row (x := y) (by linarith) (by linarith), pb_mid (x := x) (by linarith)
    (by linarith), pb_mid (x := y) (by linarith) (by linarith), ahk_full (v := x) (by linarith),
    ahk_full (v := y) (by linarith), arbeidskorting_upto_11965 (w := x) (by linarith)
    (by linarith), arbeidskorting_upto_11965 (w := y) (by linarith) (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  simp only [pct]; ring

/-- Between € 11.965 and 24.900.000/2.081 (≈ € 11.965,40) an extra euro of wage LOWERS what the
employee owes by 3,583 cents: both the a- and the b-part of the arbeidskorting build up
(8,324% + 31,009% = 39,333%), more than the 35,75% of tax and premium. The window is 835/2.081
(≈ 40 cents) wide, so earning more inside it saves at most ≈ 1,44 cent.

For 11965 ≤ x ≤ y ≤ 24900000/2081: due(y) − due(x) = −3,583% · (y − x). Art. 2.10 lid 1,
Wfsv art. 8 lid 3 and 10, art. 8.8, 8.10 lid 2, 8.11 lid 2 a and b. Model: the formula of
art. 8.11 lid 2, first sentence. Under the second sentence the arbeidskorting is at least what the
wage tax granted, which can exceed the formula by more than this window is worth; for such an
employee the window need not exist. -/
theorem employee_negative_marginal_rate_11965_to_11965_40 {x y : Euro} (hx : 11965 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 24900000 / 2081) :
    verschuldigd jaar2026 (werknemer y) - verschuldigd jaar2026 (werknemer x)
      = -pct 3.583 * (y - x) := by
  rw [due_employee, due_employee, tariff_first_row (x := x) (by linarith) (by linarith),
    tariff_first_row (x := y) (by linarith) (by linarith), pb_mid (x := x) (by linarith)
    (by linarith), pb_mid (x := y) (by linarith) (by linarith), ahk_full (v := x) (by linarith),
    ahk_full (v := y) (by linarith), arbeidskorting_double_build_up (w := x) (by linarith)
    (by linarith), arbeidskorting_double_build_up (w := y) (by linarith) (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  simp only [pct]; ring

/-- The negative window in euros: an employee earning 24.900.000/2.081 (≈ € 11.965,40) owes
3,583% · 835/2.081 (≈ 1,44 cent) less than one earning € 11.965.

due(11.965) − due(24900000/2081) = 3,583% · 835/2081, and that is positive. -/
theorem employee_due_lower_at_11965_40 :
    verschuldigd jaar2026 (werknemer 11965) - verschuldigd jaar2026 (werknemer (24900000 / 2081))
      = pct 3.583 * (835 / 2081) ∧
    verschuldigd jaar2026 (werknemer (24900000 / 2081))
      < verschuldigd jaar2026 (werknemer 11965) := by
  have := employee_negative_marginal_rate_11965_to_11965_40 (x := 11965) (y := 24900000 / 2081)
    le_rfl (by norm_num) le_rfl
  constructor
  · norm_num [pct] at this ⊢; linarith
  · norm_num [pct] at this; linarith

/-- From ≈ € 11.965,40 to ≈ € 25.844,84 an employee pays 4,741 cents of each extra euro: 35,75%
tax and premium against the 31,009% b-part of the arbeidskorting.

For 24900000/2081 ≤ x ≤ y ≤ 801422685/31009: due(y) − due(x) = 4,741% · (y − x). Art. 2.10
lid 1, Wfsv art. 8 lid 3 and 10, art. 8.8, 8.10 lid 2, 8.11 lid 2 a and b. -/
theorem employee_marginal_rate_11965_40_to_25844_84 {x y : Euro} (hx : 24900000 / 2081 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 801422685 / 31009) :
    verschuldigd jaar2026 (werknemer y) - verschuldigd jaar2026 (werknemer x)
      = pct 4.741 * (y - x) := by
  rw [due_employee, due_employee, tariff_first_row (x := x) (by linarith) (by linarith),
    tariff_first_row (x := y) (by linarith) (by linarith), pb_mid (x := x) (by linarith)
    (by linarith), pb_mid (x := y) (by linarith) (by linarith), ahk_full (v := x) (by linarith),
    ahk_full (v := y) (by linarith), arbeidskorting_b_build_up (w := x) (by linarith)
    (by linarith), arbeidskorting_b_build_up (w := y) (by linarith) (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  simp only [pct]; ring

/-- From ≈ € 25.844,84 to € 25.845 the arbeidskorting is stuck at € 5.300 and the employee pays
the full 35,75% (8,10% tax + 27,65% premium).

For 801422685/31009 ≤ x ≤ y ≤ 25845: due(y) − due(x) = 35,75% · (y − x). Art. 2.10 lid 1,
Wfsv art. 8 lid 3 and 10, art. 8.8, 8.10 lid 2, 8.11 lid 2 b. -/
theorem employee_marginal_rate_25844_84_to_25845 {x y : Euro} (hx : 801422685 / 31009 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 25845) :
    verschuldigd jaar2026 (werknemer y) - verschuldigd jaar2026 (werknemer x)
      = pct 35.75 * (y - x) := by
  rw [due_employee, due_employee, tariff_first_row (x := x) (by linarith) (by linarith),
    tariff_first_row (x := y) (by linarith) (by linarith), pb_mid (x := x) (by linarith)
    (by linarith), pb_mid (x := y) (by linarith) (by linarith), ahk_full (v := x) (by linarith),
    ahk_full (v := y) (by linarith), arbeidskorting_first_plateau (w := x) (by linarith)
    (by linarith), arbeidskorting_first_plateau (w := y) (by linarith) (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  simp only [pct]; ring

/-- From € 25.845 to € 29.736 an employee pays 33,80 cents of each extra euro: 35,75% minus the
1,950% c-part of the arbeidskorting.

For 25845 ≤ x ≤ y ≤ 29736: due(y) − due(x) = 33,80% · (y − x). Art. 2.10 lid 1, Wfsv art. 8
lid 3 and 10, art. 8.8, 8.10 lid 2, 8.11 lid 2 c. -/
theorem employee_marginal_rate_25845_to_29736 {x y : Euro} (hx : 25845 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 29736) :
    verschuldigd jaar2026 (werknemer y) - verschuldigd jaar2026 (werknemer x)
      = pct 33.80 * (y - x) := by
  rw [due_employee, due_employee, tariff_first_row (x := x) (by linarith) (by linarith),
    tariff_first_row (x := y) (by linarith) (by linarith), pb_mid (x := x) (by linarith)
    (by linarith), pb_mid (x := y) (by linarith) (by linarith), ahk_full (v := x) (by linarith),
    ahk_full (v := y) (by linarith), arbeidskorting_c_build_up (w := x) (by linarith)
    (by linarith), arbeidskorting_c_build_up (w := y) (by linarith) (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  simp only [pct]; ring

/-- From € 29.736 to € 38.883 an employee pays 40,198 cents of each extra euro: 35,75% − 1,950%
+ 6,398% algemene heffingskorting phase-out.

For 29736 ≤ x ≤ y ≤ 38883: due(y) − due(x) = 40,198% · (y − x). Art. 2.10 lid 1, Wfsv art. 8
lid 3 and 10, art. 8.8, 8.10 lid 2, 8.11 lid 2 c. -/
theorem employee_marginal_rate_29736_to_38883 {x y : Euro} (hx : 29736 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 38883) :
    verschuldigd jaar2026 (werknemer y) - verschuldigd jaar2026 (werknemer x)
      = pct 40.198 * (y - x) := by
  rw [due_employee, due_employee, tariff_first_row (x := x) (by linarith) (by linarith),
    tariff_first_row (x := y) (by linarith) (by linarith), pb_mid (x := x) (by linarith)
    (by linarith), pb_mid (x := y) (by linarith) (by linarith),
    ahk_phase_out (v := x) (by linarith) (by linarith),
    ahk_phase_out (v := y) (by linarith) (by linarith), arbeidskorting_c_build_up (w := x)
    (by linarith) (by linarith), arbeidskorting_c_build_up (w := y) (by linarith) (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  simp only [pct]; ring

/-- Just above € 38.883 to ≈ € 45.588,59 an employee pays 42,008 cents of each extra euro:
37,56% − 1,950% + 6,398% (the premium is capped).

For 38883 < x ≤ y ≤ 1777955/39: due(y) − due(x) = 42,008% · (y − x). Art. 2.10 lid 1 (second
row), Wfsv art. 8 lid 3, art. 8.8, 8.10 lid 2, 8.11 lid 2 c. -/
theorem employee_marginal_rate_38883_to_45588_59 {x y : Euro} (hx : 38883 < x) (hxy : x ≤ y)
    (hy : y ≤ 1777955 / 39) :
    verschuldigd jaar2026 (werknemer y) - verschuldigd jaar2026 (werknemer x)
      = pct 42.008 * (y - x) := by
  rw [due_employee, due_employee, tariff_second_row (x := x) (by linarith) (by linarith),
    tariff_second_row (x := y) (by linarith) (by linarith), pb_high (x := x) (by linarith),
    pb_high (x := y) (by linarith), ahk_phase_out (v := x) (by linarith) (by linarith),
    ahk_phase_out (v := y) (by linarith) (by linarith), arbeidskorting_c_build_up (w := x)
    (by linarith) (by linarith), arbeidskorting_c_build_up (w := y) (by linarith) (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  simp only [pct]; ring

/-- From ≈ € 45.588,59 to € 45.592 the arbeidskorting is at its € 5.685 maximum and an employee
pays 43,958 cents of each extra euro: 37,56% + 6,398%.

For 1777955/39 ≤ x ≤ y ≤ 45592: due(y) − due(x) = 43,958% · (y − x). Art. 2.10 lid 1, Wfsv
art. 8 lid 3, art. 8.8, 8.10 lid 2, 8.11 lid 2 c. -/
theorem employee_marginal_rate_45588_59_to_45592 {x y : Euro} (hx : 1777955 / 39 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 45592) :
    verschuldigd jaar2026 (werknemer y) - verschuldigd jaar2026 (werknemer x)
      = pct 43.958 * (y - x) := by
  rw [due_employee, due_employee, tariff_second_row (x := x) (by linarith) (by linarith),
    tariff_second_row (x := y) (by linarith) (by linarith), pb_high (x := x) (by linarith),
    pb_high (x := y) (by linarith), ahk_phase_out (v := x) (by linarith) (by linarith),
    ahk_phase_out (v := y) (by linarith) (by linarith), arbeidskorting_maximum (w := x)
    (by linarith) (by linarith), arbeidskorting_maximum (w := y) (by linarith) (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  simp only [pct]; ring

/-- From € 45.592 to 250.875.464/3.199 (≈ € 78.423,09, where the algemene heffingskorting
reaches nil) an employee pays 50,468 cents of each extra euro: 37,56% tax + 6,51% arbeidskorting
phase-out + 6,398% algemene heffingskorting phase-out.

For 45592 ≤ x ≤ y ≤ 250875464/3199: due(y) − due(x) = 50,468% · (y − x). Art. 2.10 lid 1,
Wfsv art. 8 lid 3, art. 8.8, 8.10 lid 2, 8.11 lid 2 d. -/
theorem employee_marginal_rate_45592_to_78423_09 {x y : Euro} (hx : 45592 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 250875464 / 3199) :
    verschuldigd jaar2026 (werknemer y) - verschuldigd jaar2026 (werknemer x)
      = pct 50.468 * (y - x) := by
  rw [due_employee, due_employee, tariff_second_row (x := x) (by linarith) (by linarith),
    tariff_second_row (x := y) (by linarith) (by linarith), pb_high (x := x) (by linarith),
    pb_high (x := y) (by linarith), ahk_phase_out (v := x) (by linarith) (by linarith),
    ahk_phase_out (v := y) (by linarith) (by linarith), arbeidskorting_phase_out (w := x)
    (by linarith) (by linarith), arbeidskorting_phase_out (w := y) (by linarith) (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  simp only [pct]; ring

/-- From ≈ € 78.423,09 to € 78.426 the algemene heffingskorting is gone but the top rate has not
started: an employee pays 44,07 cents of each extra euro (37,56% + 6,51%).

For 250875464/3199 ≤ x ≤ y ≤ 78426: due(y) − due(x) = 44,07% · (y − x). Art. 2.10 lid 1,
Wfsv art. 8 lid 3, art. 8.8, 8.10 lid 2, 8.11 lid 2 d. -/
theorem employee_marginal_rate_78423_09_to_78426 {x y : Euro} (hx : 250875464 / 3199 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 78426) :
    verschuldigd jaar2026 (werknemer y) - verschuldigd jaar2026 (werknemer x)
      = pct 44.07 * (y - x) := by
  rw [due_employee, due_employee, tariff_second_row (x := x) (by linarith) (by linarith),
    tariff_second_row (x := y) (by linarith) (by linarith), pb_high (x := x) (by linarith),
    pb_high (x := y) (by linarith), ahk_nil (v := x) (by linarith), ahk_nil (v := y) (by linarith),
    arbeidskorting_phase_out (w := x) (by linarith) (by linarith),
    arbeidskorting_phase_out (w := y) (by linarith) (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  simp only [pct]; ring

/-- Above € 78.426 until the arbeidskorting is gone at 86.530.392/651 (≈ € 132.919,19) an
employee pays 56,01 cents of each extra euro: the 49,50% top rate plus the 6,51% arbeidskorting
phase-out.

For 78426 < x ≤ y ≤ 86530392/651: due(y) − due(x) = 56,01% · (y − x). Art. 2.10 lid 1 (third
row), Wfsv art. 8 lid 3, art. 8.8, 8.10 lid 2, 8.11 lid 2 d. -/
theorem employee_marginal_rate_78426_to_132919_19 {x y : Euro} (hx : 78426 < x) (hxy : x ≤ y)
    (hy : y ≤ 86530392 / 651) :
    verschuldigd jaar2026 (werknemer y) - verschuldigd jaar2026 (werknemer x)
      = pct 56.01 * (y - x) := by
  rw [due_employee, due_employee, tariff_third_row (x := x) (by linarith),
    tariff_third_row (x := y) (by linarith), pb_high (x := x) (by linarith),
    pb_high (x := y) (by linarith), ahk_nil (v := x) (by linarith), ahk_nil (v := y) (by linarith),
    arbeidskorting_phase_out (w := x) (by linarith) (by linarith),
    arbeidskorting_phase_out (w := y) (by linarith) (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  simp only [pct]; ring

/-- Above ≈ € 132.919,19 an employee pays the 49,50% top rate and nothing else on each extra
euro.

For 86530392/651 ≤ x ≤ y: due(y) − due(x) = 49,50% · (y − x). Art. 2.10 lid 1, Wfsv art. 8
lid 3, art. 8.10 lid 2, 8.11 lid 2 d. -/
theorem employee_marginal_rate_above_132919_19 {x y : Euro} (hx : 86530392 / 651 ≤ x)
    (hxy : x ≤ y) :
    verschuldigd jaar2026 (werknemer y) - verschuldigd jaar2026 (werknemer x)
      = pct 49.50 * (y - x) := by
  rw [due_employee, due_employee, tariff_third_row (x := x) (by linarith),
    tariff_third_row (x := y) (by linarith), pb_high (x := x) (by linarith),
    pb_high (x := y) (by linarith), ahk_nil (v := x) (by linarith), ahk_nil (v := y) (by linarith),
    arbeidskorting_nil (w := x) (by linarith), arbeidskorting_nil (w := y) (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  simp only [pct]; ring

/-- The 56,01% range ends at ≈ € 132.919,19, not at € 132.920: from € 132.919 to € 132.920 an
employee pays 50,73 cents, not 56,01 cents. A finding against the rounded bound "132.920".

due(132.920) − due(132.919) = 0,5073 (49,50% plus the last € 0,0123 of arbeidskorting). -/
theorem employee_rate_56_01_ends_before_132920 :
    verschuldigd jaar2026 (werknemer 132920) - verschuldigd jaar2026 (werknemer 132919)
      = 5073 / 10000 := by
  have e1 := employee_marginal_rate_78426_to_132919_19 (x := 132919) (y := 86530392 / 651)
    (by norm_num) (by norm_num) le_rfl
  have e2 := employee_marginal_rate_above_132919_19 (x := 86530392 / 651) (y := 132920) le_rfl
    (by norm_num)
  norm_num [pct] at e1 e2
  linarith

/-! ## The kolom III drops -/

/-- Earning just over € 38.883 lowers what an employee owes: kolom III of the second row prints
€ 3.149, € 0,523 below the 8,10% of € 38.883 in the first row.

For 38883 < y ≤ 1777955/39: due(y) − due(38.883) = 42,008% · (y − 38.883) − 0,523. Art. 2.10
lid 1 (kolom III), Wfsv art. 8 lid 3, art. 8.10 lid 2, 8.11 lid 2 c. -/
theorem employee_due_drops_above_38883 {y : Euro} (hy0 : 38883 < y) (hy : y ≤ 1777955 / 39) :
    verschuldigd jaar2026 (werknemer y) - verschuldigd jaar2026 (werknemer 38883)
      = pct 42.008 * (y - 38883) - 523 / 1000 := by
  rw [due_employee, due_employee, tariff_second_row hy0 (by linarith),
    tariff_first_row (by norm_num) le_rfl, pb_high hy0.le, pb_mid (by norm_num) le_rfl,
    ahk_phase_out (v := y) (by linarith) (by linarith), ahk_phase_out (by norm_num) (by norm_num),
    arbeidskorting_c_build_up (w := y) (by linarith) hy,
    arbeidskorting_c_build_up (by norm_num) (by norm_num)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct])]
  simp only [pct]; ring

/-- One cent more than € 38.883 lowers what an employee owes by 51,88 cents (exactly 0,5187992),
as nl-law-rocq claims. This is the exact statutory amount; the law orders no rounding of income.

due(38.883,01) − due(38.883) = −0,5187992. -/
theorem employee_first_cent_above_38883 :
    verschuldigd jaar2026 (werknemer (3888301 / 100)) - verschuldigd jaar2026 (werknemer 38883)
      = -5187992 / 10000000 := by
  rw [employee_due_drops_above_38883 (by norm_num) (by norm_num)]
  norm_num [pct]

/-- The drop at € 38.883 is not a matter of cents: every wage above € 38.883 up to
408.362.341/10.502 (≈ € 38.884,245, where 42,008% of the extra wage has made up the € 0,523)
leaves the employee owing less than at € 38.883. So a whole euro more, € 38.884, still owes
10,292 cents less; incomes in whole euros, as the Belastingdienst uses in practice, do not hide it.

For 38883 < y < 408362341/10502: due(y) < due(38.883); and due(38.884) − due(38.883) = −0,10292.
Art. 2.10 lid 1 (kolom III), Wfsv art. 8 lid 3, art. 8.10 lid 2, 8.11 lid 2 c. -/
theorem employee_due_lower_than_at_38883_until_38884_24 :
    (∀ y : Euro, 38883 < y → y < 408362341 / 10502 →
      verschuldigd jaar2026 (werknemer y) < verschuldigd jaar2026 (werknemer 38883)) ∧
    verschuldigd jaar2026 (werknemer 38884) - verschuldigd jaar2026 (werknemer 38883)
      = -10292 / 100000 := by
  refine ⟨fun y h0 h1 => ?_, ?_⟩
  · have h := employee_due_drops_above_38883 h0 (by linarith)
    simp only [pct] at h
    linarith
  · rw [employee_due_drops_above_38883 (by norm_num) (by norm_num)]
    norm_num [pct]

/-- Earning just over € 78.426 lowers what an employee owes: kolom III of the third row prints
€ 18.001, € 0,3508 below the second-row tax at € 78.426.

For 78426 < y ≤ 86530392/651: due(y) − due(78.426) = 56,01% · (y − 78.426) − 0,3508. Art. 2.10
lid 1 (kolom III), art. 8.10 lid 2, 8.11 lid 2 d. -/
theorem employee_due_drops_above_78426 {y : Euro} (hy0 : 78426 < y) (hy : y ≤ 86530392 / 651) :
    verschuldigd jaar2026 (werknemer y) - verschuldigd jaar2026 (werknemer 78426)
      = pct 56.01 * (y - 78426) - 3508 / 10000 := by
  rw [due_employee, due_employee, tariff_third_row hy0, tariff_second_row (by norm_num) le_rfl,
    pb_high (by linarith), pb_high (by norm_num), ahk_nil (v := y) (by linarith),
    ahk_nil (by norm_num), arbeidskorting_phase_out (w := y) (by linarith) hy,
    arbeidskorting_phase_out (by norm_num) (by norm_num)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct])]
  simp only [pct]; ring

/-! ## The highest marginal rate of the employee -/

/-- The employee's levy minus credits (before the floor at nil) never rises faster than 56,01%. -/
private theorem employee_levy_slope {x y : Euro} (h : x ≤ y) :
    (T y + pct 27.65 * min (max 0 y) 38883 - (AHK y + AK y))
      - (T x + pct 27.65 * min (max 0 x) 38883 - (AHK x + AK x)) ≤ pct 56.01 * (y - x) := by
  have low : ∀ a b : Euro, a ≤ b → b ≤ 78426 →
      (T b + pct 27.65 * min (max 0 b) 38883 - (AHK b + AK b))
        - (T a + pct 27.65 * min (max 0 a) 38883 - (AHK a + AK a)) ≤ pct 56.01 * (b - a) := by
    intro a b hab hb
    have h1 := tax_and_premium_slope_le_low (pct 27.65) le_rfl hab hb
    have h2 := ahk_drop_le hab
    have h3 := arbeidskorting_drop_le hab
    simp only [pct] at h1 h2 h3 ⊢
    linarith
  have high : ∀ a b : Euro, 78426 ≤ a → a ≤ b →
      (T b + pct 27.65 * min (max 0 b) 38883 - (AHK b + AK b))
        - (T a + pct 27.65 * min (max 0 a) 38883 - (AHK a + AK a)) ≤ pct 56.01 * (b - a) := by
    intro a b ha hab
    have h1 := tax_and_premium_slope_le_high (pct 27.65) ha hab
    have h3 := arbeidskorting_drop_le hab
    rw [ahk_nil (v := a) (by linarith), ahk_nil (v := b) (by linarith)]
    simp only [pct] at h1 h3 ⊢
    linarith
  rcases le_or_gt y 78426 with hy | hy
  · exact low x y h hy
  rcases le_or_gt 78426 x with hx | hx
  · exact high x y hx h
  · have e1 := low x 78426 hx.le le_rfl
    have e2 := high 78426 y le_rfl hy.le
    simp only [pct] at e1 e2 ⊢
    linarith

/-- No extra wage ever costs an employee more than 56,01% of it, at any income.

For all x ≤ y: due(y) − due(x) ≤ 56,01% · (y − x). Art. 2.10 lid 1, Wfsv art. 8 lid 3 and 10,
art. 8.8, 8.10 lid 2, 8.11 lid 2. -/
theorem employee_marginal_rate_le_56_01 {x y : Euro} (h : x ≤ y) :
    verschuldigd jaar2026 (werknemer y) - verschuldigd jaar2026 (werknemer x)
      ≤ pct 56.01 * (y - x) := by
  rw [due_employee, due_employee]
  exact max0_sub_le (by linarith [employee_levy_slope h]) (by simp only [pct]; linarith)

/-- The highest marginal rate an employee faces is exactly 56,01%, above the 49,50% top rate:
56,01% bounds every increase, and no smaller rate does.

56,01% is the least `c` with due(y) − due(x) ≤ c · (y − x) for all x ≤ y. Art. 2.10 lid 1,
Wfsv art. 8 lid 3, art. 8.8, 8.10 lid 2, 8.11 lid 2 d. -/
theorem employee_max_marginal_rate_is_56_01 :
    IsLeast {c : ℚ | ∀ x y : Euro, x ≤ y →
      verschuldigd jaar2026 (werknemer y) - verschuldigd jaar2026 (werknemer x) ≤ c * (y - x)}
      (pct 56.01) := by
  refine ⟨fun x y h => employee_marginal_rate_le_56_01 h, fun c hc => ?_⟩
  have h1 := hc 80000 90000 (by norm_num)
  rw [employee_marginal_rate_78426_to_132919_19 (by norm_num) (by norm_num) (by norm_num)] at h1
  simp only [pct] at h1 ⊢
  linarith

/-! ## Pensioner past the AOW age, pension only

Without the alleenstaande ouderenkorting (art. 8.18). That credit is a fixed € 540, so adding it
would change none of the rates below wherever tax is due. -/

/-- The pensioner's levy minus credits never rises faster than 37,56% + 15% + 6,398% × 357/715. -/
private theorem pensioner_levy_slope {x y : Euro} (h : x ≤ y) :
    (T y + pct 9.75 * min (max 0 y) 38883 - (AHK y * (357 / 715) + OK y))
      - (T x + pct 9.75 * min (max 0 x) 38883 - (AHK x * (357 / 715) + OK x))
      ≤ (pct 37.56 + pct 15 + pct 6.398 * (357 / 715)) * (y - x) := by
  have low : ∀ a b : Euro, a ≤ b → b ≤ 78426 →
      (T b + pct 9.75 * min (max 0 b) 38883 - (AHK b * (357 / 715) + OK b))
        - (T a + pct 9.75 * min (max 0 a) 38883 - (AHK a * (357 / 715) + OK a))
        ≤ (pct 37.56 + pct 15 + pct 6.398 * (357 / 715)) * (b - a) := by
    intro a b hab hb
    have h1 := tax_and_premium_slope_le_low (pct 9.75) (by norm_num [pct]) hab hb
    have h2 := ahk_drop_le hab
    have h3 := ouderenkorting_drop_le hab
    simp only [pct] at h1 h2 h3 ⊢
    linarith
  have high : ∀ a b : Euro, 78426 ≤ a → a ≤ b →
      (T b + pct 9.75 * min (max 0 b) 38883 - (AHK b * (357 / 715) + OK b))
        - (T a + pct 9.75 * min (max 0 a) 38883 - (AHK a * (357 / 715) + OK a))
        ≤ (pct 37.56 + pct 15 + pct 6.398 * (357 / 715)) * (b - a) := by
    intro a b ha hab
    have h1 := tax_and_premium_slope_le_high (pct 9.75) ha hab
    rw [ahk_nil (v := a) (by linarith), ahk_nil (v := b) (by linarith),
      ouderenkorting_nil (v := a) (by linarith), ouderenkorting_nil (v := b) (by linarith)]
    simp only [pct] at h1 ⊢
    linarith
  rcases le_or_gt y 78426 with hy | hy
  · exact low x y h hy
  rcases le_or_gt 78426 x with hx | hx
  · exact high x y hx h
  · have e1 := low x 78426 hx.le le_rfl
    have e2 := high 78426 y le_rfl hy.le
    simp only [pct] at e1 e2 ⊢
    linarith

/-- A pensioner past the AOW age with a pension between € 46.002 and € 59.782 pays about 55,75
cents of each extra euro: 37,56% tax + 15% ouderenkorting phase-out + the algemene
heffingskorting phase-out at the AOW-age share 357/715 (6,398% × 17,85/35,75 ≈ 3,1945%). The
premium (9,75%) is capped below this range.

For 46002 ≤ x ≤ y ≤ 59782: due(y) − due(x) = (37,56% + 15% + 6,398% · 357/715) · (y − x).
Art. 2.10 lid 1, Wfsv art. 8 lid 3 and 10 lid 2, art. 8.3 to 8.8, 8.10 lid 2, 8.17 lid 2,
Wfsv art. 12. -/
theorem pensioner_marginal_rate_46002_to_59782 {x y : Euro} (hx : 46002 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 59782) :
    verschuldigd jaar2026 (gepensioneerde y) - verschuldigd jaar2026 (gepensioneerde x)
      = (pct 37.56 + pct 15 + pct 6.398 * (357 / 715)) * (y - x) := by
  rw [due_pensioner, due_pensioner, tariff_second_row (x := x) (by linarith) (by linarith),
    tariff_second_row (x := y) (by linarith) (by linarith), pb_high (x := x) (by linarith),
    pb_high (x := y) (by linarith), ahk_phase_out (v := x) (by linarith) (by linarith),
    ahk_phase_out (v := y) (by linarith) (by linarith), ouderenkorting_phase_out (v := x)
    (by linarith) (by linarith), ouderenkorting_phase_out (v := y) (by linarith) (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  simp only [pct]; ring

/-- No extra pension ever costs a pensioner past the AOW age more than 37,56% + 15% +
6,398% × 357/715 (≈ 55,7545%) of it.

For all x ≤ y: due(y) − due(x) ≤ (37,56% + 15% + 6,398% · 357/715) · (y − x). Art. 2.10 lid 1,
Wfsv art. 8 lid 3 and 10 lid 2, art. 8.3 to 8.8, 8.10 lid 2, 8.17 lid 2. -/
theorem pensioner_marginal_rate_le_peak {x y : Euro} (h : x ≤ y) :
    verschuldigd jaar2026 (gepensioneerde y) - verschuldigd jaar2026 (gepensioneerde x)
      ≤ (pct 37.56 + pct 15 + pct 6.398 * (357 / 715)) * (y - x) := by
  rw [due_pensioner, due_pensioner]
  exact max0_sub_le (by linarith [pensioner_levy_slope h]) (by simp only [pct]; nlinarith)

/-- The highest marginal rate a pensioner past the AOW age faces is exactly 37,56% + 15% +
6,398% × 357/715 (≈ 55,7545%), reached on € 46.002 to € 59.782; the top rate is only 49,50%.

That rate is the least `c` with due(y) − due(x) ≤ c · (y − x) for all x ≤ y. -/
theorem pensioner_max_marginal_rate :
    IsLeast {c : ℚ | ∀ x y : Euro, x ≤ y →
      verschuldigd jaar2026 (gepensioneerde y) - verschuldigd jaar2026 (gepensioneerde x)
        ≤ c * (y - x)}
      (pct 37.56 + pct 15 + pct 6.398 * (357 / 715)) := by
  refine ⟨fun x y h => pensioner_marginal_rate_le_peak h, fun c hc => ?_⟩
  have h1 := hc 50000 55000 (by norm_num)
  rw [pensioner_marginal_rate_46002_to_59782 (by norm_num) (by norm_num) (by norm_num)] at h1
  simp only [pct] at h1 ⊢
  linarith

/-! ## Box 3 income through the verzamelinkomen -/

/-- With a verzamelinkomen of at least € 46.002, a pensioner's levy exceeds the credits. -/
private theorem pensioner_box3_levy_nonneg {x V : Euro} (hV : 0 ≤ V) (h : 46002 ≤ x + V) :
    0 ≤ T x + pct 9.75 * min (max 0 x) 38883 + pct 36 * V
      - (AHK (x + V) * (357 / 715) + OK (x + V)) := by
  have hA := ahk_le (x + V)
  have hO := ouderenkorting_le (x + V)
  rcases tariff_cases x with ⟨hx1, hTx, hmx⟩ | ⟨hx1, hx2, hTx, hmx⟩ | ⟨hx1, hx2, hTx, hmx⟩ |
      ⟨hx1, hTx, hmx⟩ <;>
    rw [hTx, hmx] <;> simp only [pct] <;> linarith

/-- With a verzamelinkomen of at least € 29.736, an employee's levy exceeds the credits. -/
private theorem employee_box3_levy_nonneg {x V : Euro} (hV : 0 ≤ V) (h : 29736 ≤ x + V) :
    0 ≤ T x + pct 27.65 * min (max 0 x) 38883 + pct 36 * V - (AHK (x + V) + AK x) := by
  have hA := ahk_le (x + V)
  rcases le_or_gt x 0 with h0 | h0
  · rw [tariff_nonpositive h0, pb_nonpos h0, arbeidskorting_nonpositive h0]
    simp only [pct]; linarith
  rcases le_or_gt x 11965 with h1 | h1
  · rw [tariff_first_row h0.le (by linarith), pb_mid h0.le (by linarith),
      arbeidskorting_upto_11965 h0.le h1]
    simp only [pct]; linarith
  rcases le_or_gt x (24900000 / 2081) with h2 | h2
  · rw [tariff_first_row (by linarith) (by linarith), pb_mid (by linarith) (by linarith),
      arbeidskorting_double_build_up h1.le h2]
    simp only [pct]; linarith
  rcases le_or_gt x (801422685 / 31009) with h3 | h3
  · rw [tariff_first_row (by linarith) (by linarith), pb_mid (by linarith) (by linarith),
      arbeidskorting_b_build_up h2.le h3]
    simp only [pct]; linarith
  rcases le_or_gt x 25845 with h4 | h4
  · rw [tariff_first_row (by linarith) (by linarith), pb_mid (by linarith) (by linarith),
      arbeidskorting_first_plateau h3.le h4]
    simp only [pct]; linarith
  · have hK := arbeidskorting_le x
    rcases tariff_cases x with ⟨hx1, hTx, hmx⟩ | ⟨hx1, hx2, hTx, hmx⟩ | ⟨hx1, hx2, hTx, hmx⟩ |
        ⟨hx1, hTx, hmx⟩ <;>
      rw [hTx, hmx] <;> simp only [pct] <;> linarith

/-- For a pensioner past the AOW age whose verzamelinkomen stays between € 46.002 and € 59.782,
an extra euro of box 3 income costs about 54,19 cents: 36% box 3 tax, plus 15% less
ouderenkorting and 6,398% × 357/715 less algemene heffingskorting, because box 3 income counts in
the verzamelinkomen.

For pension `x` and overige bezittingen `o`, `o'` with both verzamelinkomens in [46.002, 59.782]:
due(o') − due(o) = (36% + 15% + 6,398% · 357/715) · (voordeel(o') − voordeel(o)). Art. 2.13,
2.18, 5.2, 8.3 to 8.8, 8.10 lid 2, 8.17 lid 2. Box 3 is the deemed return, without a tegenbewijs
(art. 5.25). -/
theorem pensioner_box3_marginal_rate {x o o' : Euro}
    (h1 : 46002 ≤ verzamelinkomen jaar2026 (gepensioneerdeMetBeleggingen x o))
    (h2 : verzamelinkomen jaar2026 (gepensioneerdeMetBeleggingen x o) ≤ 59782)
    (h3 : 46002 ≤ verzamelinkomen jaar2026 (gepensioneerdeMetBeleggingen x o'))
    (h4 : verzamelinkomen jaar2026 (gepensioneerdeMetBeleggingen x o') ≤ 59782) :
    verschuldigd jaar2026 (gepensioneerdeMetBeleggingen x o')
        - verschuldigd jaar2026 (gepensioneerdeMetBeleggingen x o)
      = (pct 36 + pct 15 + pct 6.398 * (357 / 715))
        * (voordeelSparenEnBeleggen jaar2026 (gepensioneerdeMetBeleggingen x o')
          - voordeelSparenEnBeleggen jaar2026 (gepensioneerdeMetBeleggingen x o)) := by
  rw [gepensioneerdeMetBeleggingen, verzamelinkomen_simple_return] at h1 h2 h3 h4
  rw [due_pensioner_with_box3, due_pensioner_with_box3, gepensioneerdeMetBeleggingen,
    gepensioneerdeMetBeleggingen, voordeel_simple_return, voordeel_simple_return]
  have hV : 0 ≤ pct 6 * max 0 (o - 59357) := mul_nonneg (by norm_num [pct]) (le_max_left _ _)
  have hV' : 0 ≤ pct 6 * max 0 (o' - 59357) := mul_nonneg (by norm_num [pct]) (le_max_left _ _)
  rw [max_eq_right (pensioner_box3_levy_nonneg hV' h3),
    max_eq_right (pensioner_box3_levy_nonneg hV h1),
    ahk_phase_out (by linarith) (by linarith), ahk_phase_out (by linarith) (by linarith),
    ouderenkorting_phase_out h1 h2, ouderenkorting_phase_out h3 h4]
  simp only [pct]; ring

/-- For an employee whose verzamelinkomen stays in the algemene heffingskorting phase-out
(€ 29.736 to ≈ € 78.423,09), an extra euro of box 3 income costs 42,398 cents: 36% box 3 tax plus
6,398% less algemene heffingskorting. The arbeidskorting does not move: it depends on the wage.

For wage `x` and overige bezittingen `o`, `o'` with both verzamelinkomens in
[29.736, 250875464/3199]: due(o') − due(o) = (36% + 6,398%) · (voordeel(o') − voordeel(o)).
Art. 2.13, 2.18, 5.2, 8.8, 8.10 lid 2, 8.11 lid 1 (arbeidsinkomen). Box 3 is the deemed return,
without a tegenbewijs (art. 5.25). -/
theorem employee_box3_marginal_rate {x o o' : Euro}
    (h1 : 29736 ≤ verzamelinkomen jaar2026 (werknemerMetBeleggingen x o))
    (h2 : verzamelinkomen jaar2026 (werknemerMetBeleggingen x o) ≤ 250875464 / 3199)
    (h3 : 29736 ≤ verzamelinkomen jaar2026 (werknemerMetBeleggingen x o'))
    (h4 : verzamelinkomen jaar2026 (werknemerMetBeleggingen x o') ≤ 250875464 / 3199) :
    verschuldigd jaar2026 (werknemerMetBeleggingen x o')
        - verschuldigd jaar2026 (werknemerMetBeleggingen x o)
      = (pct 36 + pct 6.398)
        * (voordeelSparenEnBeleggen jaar2026 (werknemerMetBeleggingen x o')
          - voordeelSparenEnBeleggen jaar2026 (werknemerMetBeleggingen x o)) := by
  rw [werknemerMetBeleggingen, verzamelinkomen_simple_return] at h1 h2 h3 h4
  rw [due_employee_with_box3, due_employee_with_box3, werknemerMetBeleggingen,
    werknemerMetBeleggingen, voordeel_simple_return, voordeel_simple_return]
  have hV : 0 ≤ pct 6 * max 0 (o - 59357) := mul_nonneg (by norm_num [pct]) (le_max_left _ _)
  have hV' : 0 ≤ pct 6 * max 0 (o' - 59357) := mul_nonneg (by norm_num [pct]) (le_max_left _ _)
  rw [max_eq_right (employee_box3_levy_nonneg hV' h3),
    max_eq_right (employee_box3_levy_nonneg hV h1),
    ahk_phase_out h1 h2, ahk_phase_out h3 h4]
  simp only [pct]; ring

/-- The hypotheses of `employee_box3_marginal_rate` hold for real people: an employee earning
€ 40.000 with € 110.000 instead of € 100.000 of investments pays € 254,388 more, 42,398% of the
€ 600 extra deemed box 3 income. -/
theorem employee_box3_example :
    verschuldigd jaar2026 (werknemerMetBeleggingen 40000 110000)
        - verschuldigd jaar2026 (werknemerMetBeleggingen 40000 100000)
      = 254388 / 1000 := by
  rw [employee_box3_marginal_rate
      (by rw [werknemerMetBeleggingen, verzamelinkomen_simple_return]; norm_num [pct])
      (by rw [werknemerMetBeleggingen, verzamelinkomen_simple_return]; norm_num [pct])
      (by rw [werknemerMetBeleggingen, verzamelinkomen_simple_return]; norm_num [pct])
      (by rw [werknemerMetBeleggingen, verzamelinkomen_simple_return]; norm_num [pct]),
    werknemerMetBeleggingen, werknemerMetBeleggingen, voordeel_simple_return,
    voordeel_simple_return]
  norm_num [pct]

/-- The hypotheses of `pensioner_box3_marginal_rate` hold for real people: a pensioner with a
€ 30.000 pension and € 410.000 instead of € 400.000 of investments pays 58.123.629/178.750
(≈ € 325,17) more, about 54,19% of the € 600 extra deemed box 3 income. -/
theorem pensioner_box3_example :
    verschuldigd jaar2026 (gepensioneerdeMetBeleggingen 30000 410000)
        - verschuldigd jaar2026 (gepensioneerdeMetBeleggingen 30000 400000)
      = 58123629 / 178750 := by
  rw [pensioner_box3_marginal_rate
      (by rw [gepensioneerdeMetBeleggingen, verzamelinkomen_simple_return]; norm_num [pct])
      (by rw [gepensioneerdeMetBeleggingen, verzamelinkomen_simple_return]; norm_num [pct])
      (by rw [gepensioneerdeMetBeleggingen, verzamelinkomen_simple_return]; norm_num [pct])
      (by rw [gepensioneerdeMetBeleggingen, verzamelinkomen_simple_return]; norm_num [pct]),
    gepensioneerdeMetBeleggingen, gepensioneerdeMetBeleggingen, voordeel_simple_return,
    voordeel_simple_return]
  norm_num [pct]

end NlTax.Theorems.MarginaleDruk
