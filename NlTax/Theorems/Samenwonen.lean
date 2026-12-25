import NlTax.Samenwonen
import NlTax.Theorems.Toeslagen
import NlTax.Theorems.Loon2027

/-!
# What two people gain or lose in tax and toeslagen by living together

`NlTax.Samenwonen` puts two adults apart next to the same two in one home. This file proves what the
step does, under the rules of 2026 and of 2027. Who counts as a partner decides most of it
(`NlTax.Toeslagen.Partnerbegrip`). A parent with a child under 18 and exactly one other adult at the
address, without a marriage, contract, child, pension or home together:
* in 2026 they are partners for the toeslagen and for the income tax;
* in 2027 they are partners for the income tax only (Stb. 2026, 326).

Two adults without children, contract, pension or home together are partners for neither law.

In this file
* One household worked out per rule, in 2026 and in 2027, married and not married, and who pays the
  extra tax.
* For every pair of wages, without rent: partners for the income tax only lose at most the IACK of
  € 2.927; toeslagpartners never gain; a parent with a wage up to € 60.000 loses at least € 3.552
  in 2026. With rent a pair can gain.
* Being toeslagpartners never gives more zorgtoeslag or kindgebonden budget than not being them,
  unless there are savings.
* For the huurtoeslag a partner and a medebewoner count the same.
* Two adults without children, with and without a cohabitation contract.

What every amount here is about
* The households are made up. Both adults have only a wage, the same all year, no savings and no
  paid childcare. The children are under 12.
* What two people save by sharing a home (rent, energy, food) is not counted.
* The awards of the toeslagen are the rounded ones (Awir art. 14).
* The toeslagen were compared with the official calculator of Dienst Toeslagen
  (`NlTax.Tests.Samenwonen`). The income tax was not: that calculator has no income tax.

Left out: what `NlTax.Samenwonen` leaves out. Open legal questions: none of its own.
-/

namespace NlTax.Theorems.Samenwonen

open NlTax NlTax.Samenwonen NlTax.Inkomstenbelasting NlTax.Toeslagen
  NlTax.Toeslagen.Partnerbegrip NlTax.Theorems.MarginaleDruk

/-! ## Helpers: rounding -/

local notation "tk" => Awir.tegemoetkoming

/-- An award is at most 50 cents above the yearly amount. -/
private lemma tk_le {x : ℚ} (h : 0 ≤ x) : ((tk x : ℤ) : ℚ) ≤ x + 1 / 2 := by
  have h1 := Int.floor_le (x + 1 / 2)
  unfold Awir.tegemoetkoming Awir.afgerond heleEuroRekenkundig
  split_ifs <;> push_cast <;> linarith

/-- An award is at most € 23,50 below the yearly amount. -/
private lemma le_tk (x : ℚ) : x - 47 / 2 ≤ ((tk x : ℤ) : ℚ) := by
  rcases le_or_gt (47 / 2) x with h | h
  · have := (abs_le.mp (Toeslagen.afronding_hoogstens_50_cent h)).1
    linarith
  · have : (0 : ℚ) ≤ ((tk x : ℤ) : ℚ) := by
      rcases Awir.tegemoetkoming_nul_of_minstens_24 x with h' | h' <;> exact_mod_cast (by omega)
    linarith

/-- From € 23,50 an award is at most 50 cents below the yearly amount. -/
private lemma le_tk_vanaf {x : ℚ} (h : 47 / 2 ≤ x) : x - 1 / 2 ≤ ((tk x : ℤ) : ℚ) := by
  have := (abs_le.mp (Toeslagen.afronding_hoogstens_50_cent h)).1
  linarith

private lemma tk_nonneg (x : ℚ) : (0 : ℚ) ≤ ((tk x : ℤ) : ℚ) := by
  rcases Awir.tegemoetkoming_nul_of_minstens_24 x with h' | h' <;> exact_mod_cast (by omega)

/-- A whole amount of at least € 24 is awarded as it is. -/
private lemma tk_heel {n : ℕ} (h : 24 ≤ n) : ((tk (n : ℚ) : ℤ) : ℚ) = n := by
  have : ⌊(n : ℚ) + 1 / 2⌋ = (n : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  simp only [Awir.tegemoetkoming, Awir.afgerond, heleEuroRekenkundig, this]
  rw [ite_eq_right (by omega), Int.cast_natCast]

private lemma tk_mono {x y : ℚ} (h : x ≤ y) : ((tk x : ℤ) : ℚ) ≤ ((tk y : ℤ) : ℚ) := by
  exact_mod_cast Awir.tegemoetkoming_monotoon h

/-! ## Helpers: the income tax -/

/-- The return of an employee with only a wage, with or without a right to the IACK. -/
@[modelkeuze "invoer: werknemer met alleen loon, met of zonder recht op de IACK"]
def aangifteLoon (loon : Euro) (iack : Bool) : Aangifte :=
  { overigInkomenWerkEnWoning := loon, arbeidsinkomen := loon, iackRecht := iack }

/-- What the IACK saves an employee with only a wage. It is less than the IACK itself when he has
too little tax left to use it on (Wet IB art. 8.8). -/
@[artikel "Wet IB 2001" "8.8, 8.14a"]
def iackVoordeel (r : Jaarregels) (loon : Euro) : Euro :=
  verschuldigd r.inkomstenbelasting (aangifteLoon loon false)
    - verschuldigd r.inkomstenbelasting (aangifteLoon loon true)

/-- One adult owes what his own return says. -/
lemma belasting_alleen {r : Jaarregels} (hr : r = regels2026 ∨ r = regels2027) (n : ℕ)
    (huur x : Euro) :
    belasting (alleen n huur) x r
      = verschuldigd r.inkomstenbelasting (aangifteLoon x (decide (0 < n))) := by
  have h1 : aangifte (alleen n huur) x = aangifteLoon x (decide (0 < n)) := by
    simp [aangifte, alleen, aangifteLoon]
    rfl
  have h2 : aangiftePartner (alleen n huur) x = aangifteLoon 0 false := by
    simp [aangiftePartner, alleen, aangifteLoon]
  have h3 : verschuldigd r.inkomstenbelasting (aangifteLoon 0 false) = 0 := by
    rcases hr with rfl | rfl <;> decide +kernel
  rw [belasting, h1, h2, h3, add_zero]

/-- Fiscal partners: the IACK is for the one who earns least. -/
lemma belasting_partners (r : Jaarregels) (n : ℕ) (huur a b : Euro) :
    belasting (huishoudenSamen n huur b) a r
      = verschuldigd r.inkomstenbelasting (aangifteLoon a (decide (0 < n) && decide (a < b)))
        + verschuldigd r.inkomstenbelasting
          (aangifteLoon b (decide (0 < n) && decide (b ≤ a))) := by
  have h1 : aangifte (huishoudenSamen n huur b) a
      = aangifteLoon a (decide (0 < n) && decide (a < b)) := by
    simp [aangifte, huishoudenSamen, aangifteLoon]
    rfl
  have h2 : aangiftePartner (huishoudenSamen n huur b) a
      = aangifteLoon b (decide (0 < n) && decide (b ≤ a)) := by
    simp [aangiftePartner, huishoudenSamen, aangifteLoon]
    rfl
  rw [belasting, h1, h2]

/-- For fiscal partners the tax changes only if there are children and the parent does not earn less
than the other: then the IACK moves to the other adult. -/
lemma veranderingBelasting_partners {r : Jaarregels} (hr : r = regels2026 ∨ r = regels2027)
    {s : Samenwoners} (hs : fiscalePartners s = true) (v : Verhuizing) :
    veranderingBelasting r s v = if 0 < v.kinderen ∧ v.loonB ≤ v.loonA then
      iackVoordeel r v.loonB - iackVoordeel r v.loonA else 0 := by
  rw [veranderingBelasting, belastingSamen, ite_eq_left hs, belasting_alleen hr,
    belasting_alleen hr, belasting_partners, iackVoordeel, iackVoordeel]
  rcases Nat.eq_zero_or_pos v.kinderen with hn | hn
  · simp [hn]
  · rcases le_or_gt v.loonB v.loonA with h | h
    · simp [hn, h, not_lt.mpr h]; ring
    · simp [hn, h, not_le.mpr h]

/-- Without fiscal partnership each pays what he paid alone. -/
lemma veranderingBelasting_geen_partners (r : Jaarregels) {s : Samenwoners}
    (hs : fiscalePartners s = false) (v : Verhuizing) : veranderingBelasting r s v = 0 := by
  simp [veranderingBelasting, belastingSamen, hs]

section Jaar2026

local notation "T" => Box1.belastingWerkEnWoning Box1.tarief2026
local notation "AHK" => Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026
local notation "AK" => Heffingskortingen.arbeidskorting Heffingskortingen.p2026

/-- What an employee owes in 2026 before the IACK, not yet cut at nil. -/
@[modelkeuze "afkorting voor de bewijzen"]
private abbrev F26 (w : ℚ) : ℚ := T w + pct 27.65 * min (max 0 w) 38883 - AHK w - AK w

private lemma verschuldigd26 (w : Euro) (b : Bool) :
    verschuldigd regels2026.inkomstenbelasting (aangifteLoon w b)
      = max 0 (F26 w - if b then min (pct 11.45 * max 0 (w - 6239)) 3032 else 0) := by
  have h : verschuldigd regels2026.inkomstenbelasting (aangifteLoon w b) = _ :=
    Toeslagen.verschuldigd_loon w b
  rw [h]
  congr 1
  cases b <;> simp [F26, Heffingskortingen.inkomensafhankelijkeCombinatiekorting,
    voorZoverMeerDan, Heffingskortingen.p2026] <;> ring

private lemma ak26_stukken {w : Euro} (h0 : 0 ≤ w) (h1 : w ≤ 38883) :
    (w ≤ 11965 ∧ AK w = pct 8.324 * w) ∨
    (11965 ≤ w ∧ w ≤ 24900000 / 2081 ∧ AK w = pct 8.324 * w + pct 31.009 * (w - 11965)) ∨
    (24900000 / 2081 ≤ w ∧ w ≤ 801422685 / 31009 ∧ AK w = 996 + pct 31.009 * (w - 11965)) ∨
    (801422685 / 31009 ≤ w ∧ w ≤ 25845 ∧ AK w = 5300) ∨
    (25845 ≤ w ∧ AK w = 5300 + pct 1.950 * (w - 25845)) := by
  rcases le_total w 11965 with h | h
  · exact .inl ⟨h, arbeidskorting_upto_11965 h0 h⟩
  rcases le_total w (24900000 / 2081) with h' | h'
  · exact .inr (.inl ⟨h, h', arbeidskorting_double_build_up h h'⟩)
  rcases le_total w (801422685 / 31009) with h'' | h''
  · exact .inr (.inr (.inl ⟨h', h'', arbeidskorting_b_build_up h' h''⟩))
  rcases le_total w 25845 with h3 | h3
  · exact .inr (.inr (.inr (.inl ⟨h'', h3, arbeidskorting_first_plateau h'' h3⟩)))
  · exact .inr (.inr (.inr (.inr ⟨h3, arbeidskorting_c_build_up h3 (by linarith)⟩)))

/-- In the first row of 2026 more wage lowers what is due by at most 2 cents. -/
private lemma F26_bijna_monotoon {x y : Euro} (h0 : 0 ≤ x) (hxy : x ≤ y) (h1 : y ≤ 38883) :
    F26 x ≤ F26 y + 1 / 50 := by
  have hA : AHK y ≤ AHK x :=
    Awir.afbouw_antitoon (a := 3115) (d := 29736) (by norm_num [pct] : (0 : ℚ) ≤ pct 6.398) hxy
  simp only [F26]
  rw [tariff_first_row h0 (by linarith), tariff_first_row (by linarith) h1,
    max_eq_right h0, max_eq_right (by linarith : (0 : ℚ) ≤ y), min_eq_left h1,
    min_eq_left (by linarith : x ≤ 38883)]
  rcases ak26_stukken h0 (by linarith) with
    ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, h', e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;>
  rcases ak26_stukken (by linarith) h1 with
    ⟨g, f⟩ | ⟨g, g', f⟩ | ⟨g, g', f⟩ | ⟨g, g', f⟩ | ⟨g, f⟩ <;>
  rw [e, f] <;> norm_num [pct] <;> linarith

/-- Above the first row of 2026 more is due than the highest IACK. -/
private lemma F26_hoog {y : Euro} (h : 38883 < y) : 3032 ≤ F26 y := by
  have hT : 3149 ≤ T y := by
    rcases le_or_gt y 78426 with h' | h'
    · rw [tariff_second_row h h']; norm_num [pct]; linarith
    · rw [tariff_third_row h']; norm_num [pct]; linarith
  have h1 := ahk_le y
  have h2 := arbeidskorting_le y
  simp only [F26]
  rw [max_eq_right (by linarith), min_eq_right (by linarith)]
  norm_num [pct]
  linarith

end Jaar2026

section Jaar2027

local notation "T" => Box1.belastingWerkEnWoning Box1.tarief2027
local notation "AHK" => Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2027
local notation "AK" => Heffingskortingen.arbeidskorting Heffingskortingen.p2027

/-- What an employee owes in 2027 before the IACK, not yet cut at nil. -/
@[modelkeuze "afkorting voor de bewijzen"]
private abbrev F27 (w : ℚ) : ℚ := T w + pct 27.65 * min (max 0 w) 39337 - AHK w - AK w

private lemma verschuldigd27 (w : Euro) (b : Bool) :
    verschuldigd regels2027.inkomstenbelasting (aangifteLoon w b)
      = max 0 (F27 w - if b then min (pct 11.45 * max 0 (w - 6336)) 2927 else 0) := by
  have h : verschuldigd regels2027.inkomstenbelasting (aangifteLoon w b) = _ :=
    Loon2027.verschuldigd_loon w b
  rw [h]
  congr 1
  cases b <;> simp [F27, Heffingskortingen.inkomensafhankelijkeCombinatiekorting,
    voorZoverMeerDan, Heffingskortingen.p2027] <;> ring

private lemma ak27_stukken {w : Euro} (h0 : 0 ≤ w) (h1 : w ≤ 39337) :
    (w ≤ 12438 ∧ AK w = pct 8.273 * w) ∨
    (12438 ≤ w ∧ w ≤ 102900000 / 8273 ∧ AK w = pct 8.273 * w + pct 30.297 * (w - 12438)) ∨
    (102900000 / 8273 ≤ w ∧ w ≤ 26865 ∧ AK w = 1029 + pct 30.297 * (w - 12438)) ∨
    (26865 ≤ w ∧ w ≤ 271311362 / 10099 ∧
      AK w = 1029 + pct 30.297 * (w - 12438) + pct 1.869 * (w - 26865)) ∨
    (271311362 / 10099 ≤ w ∧ AK w = 5400 + pct 1.869 * (w - 26865)) := by
  rcases le_total w 12438 with h | h
  · exact .inl ⟨h, Loon2027.ak_deel_a h0 h⟩
  rcases le_total w (102900000 / 8273) with h' | h'
  · exact .inr (.inl ⟨h, h', Loon2027.ak_deel_ab h h'⟩)
  rcases le_total w 26865 with h'' | h''
  · exact .inr (.inr (.inl ⟨h', h'', Loon2027.ak_deel_b h' h''⟩))
  rcases le_total w (271311362 / 10099) with h3 | h3
  · exact .inr (.inr (.inr (.inl ⟨h'', h3, Loon2027.ak_deel_bc h'' h3⟩)))
  · exact .inr (.inr (.inr (.inr ⟨h3, Loon2027.ak_deel_c h3 (by linarith)⟩)))

/-- In the first row of 2027 more wage lowers what is due by at most 2 cents. -/
private lemma F27_bijna_monotoon {x y : Euro} (h0 : 0 ≤ x) (hxy : x ≤ y) (h1 : y ≤ 39337) :
    F27 x ≤ F27 y + 1 / 50 := by
  have hA : AHK y ≤ AHK x :=
    Awir.afbouw_antitoon (a := 3164) (d := 30910) (by norm_num [pct] : (0 : ℚ) ≤ pct 6.340) hxy
  simp only [F27]
  rw [Loon2027.tarief_rij1 h0 (by linarith), Loon2027.tarief_rij1 (by linarith) h1,
    max_eq_right h0, max_eq_right (by linarith : (0 : ℚ) ≤ y), min_eq_left h1,
    min_eq_left (by linarith : x ≤ 39337)]
  rcases ak27_stukken h0 (by linarith) with
    ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, h', e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;>
  rcases ak27_stukken (by linarith) h1 with
    ⟨g, f⟩ | ⟨g, g', f⟩ | ⟨g, g', f⟩ | ⟨g, g', f⟩ | ⟨g, f⟩ <;>
  rw [e, f] <;> norm_num [pct] <;> linarith

/-- Above the first row of 2027 more is due than the highest IACK. -/
private lemma F27_hoog {y : Euro} (h : 39337 < y) : 2927 ≤ F27 y := by
  have hT : 3221 ≤ T y := by
    rcases le_or_gt y 80819 with h' | h'
    · rw [Loon2027.tarief_rij2 h h']; norm_num [pct]; linarith
    · rw [Loon2027.tarief_rij3 h']; norm_num [pct]; linarith
  have h1 : AHK y ≤ 3164 := by
    have : 0 ≤ pct 6.340 * max 0 (y - 30910) :=
      mul_nonneg (by norm_num [pct]) (le_max_left _ _)
    rw [Loon2027.ahk_eq]
    exact max_le (by norm_num) (by linarith)
  have h2 : AK y ≤ 5791 := by
    have : 0 ≤ pct 6.51 * max 0 (y - 47784) := mul_nonneg (by norm_num [pct]) (le_max_left _ _)
    rw [Loon2027.ak_eq]
    exact max_le (by norm_num) (by linarith [min_le_right (min (min (pct 8.273 * y) 1029
      + pct 30.297 * max 0 (y - 12438)) 5400 + pct 1.869 * max 0 (y - 26865)) 5791])
  simp only [F27]
  rw [max_eq_right (by linarith), min_eq_right (by linarith)]
  norm_num [pct]
  linarith

end Jaar2027

/-- What a credit of `i` saves on a tax of `f`: nil at least, and no more than `i`. -/
private lemma voordeel_tussen {f i : ℚ} (hi : 0 ≤ i) :
    0 ≤ max 0 f - max 0 (f - i) ∧ max 0 f - max 0 (f - i) ≤ i := by
  simp only [max_def]
  constructor <;> split_ifs <;> linarith

/-- More tax and more credit save more. -/
private lemma voordeel_mono {f f' i i' e : ℚ} (hi : 0 ≤ i) (hii : i ≤ i') (he : 0 ≤ e)
    (hf : f ≤ f' + e) :
    max 0 f - max 0 (f - i) ≤ max 0 f' - max 0 (f' - i') + e := by
  simp only [max_def]
  split_ifs <;> linarith

/-- A credit that fits within the tax saves all of itself. -/
private lemma voordeel_vol {f i : ℚ} (hi : 0 ≤ i) (h : i ≤ f) :
    max 0 f - max 0 (f - i) = i := by
  rw [max_eq_right (hi.trans h), max_eq_right (by linarith : (0 : ℚ) ≤ f - i)]
  ring

private lemma iack_mono {p g m x y : ℚ} (hp : 0 ≤ p) (h : x ≤ y) :
    min (p * max 0 (x - g)) m ≤ min (p * max 0 (y - g)) m :=
  min_le_min (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) hp) le_rfl

private lemma iack_nonneg {p g m x : ℚ} (hp : 0 ≤ p) (hm : 0 ≤ m) :
    0 ≤ min (p * max 0 (x - g)) m := le_min (mul_nonneg hp (le_max_left _ _)) hm

private lemma iackVoordeel26 (w : Euro) : iackVoordeel regels2026 w
    = max 0 (F26 w) - max 0 (F26 w - min (pct 11.45 * max 0 (w - 6239)) 3032) := by
  rw [iackVoordeel, verschuldigd26, verschuldigd26]
  simp only [↓reduceIte, Bool.false_eq_true, sub_zero]

private lemma iackVoordeel27 (w : Euro) : iackVoordeel regels2027 w
    = max 0 (F27 w) - max 0 (F27 w - min (pct 11.45 * max 0 (w - 6336)) 2927) := by
  rw [iackVoordeel, verschuldigd27, verschuldigd27]
  simp only [↓reduceIte, Bool.false_eq_true, sub_zero]

/-- In 2027 the IACK saves nobody more than € 2.927, and never costs anything. -/
lemma iackVoordeel_2027 (w : Euro) :
    0 ≤ iackVoordeel regels2027 w ∧ iackVoordeel regels2027 w ≤ 2927 := by
  rw [iackVoordeel27]
  obtain ⟨h1, h2⟩ := voordeel_tussen (f := F27 w) (i := min (pct 11.45 * max 0 (w - 6336)) 2927)
    (iack_nonneg (by norm_num [pct]) (by norm_num))
  exact ⟨h1, h2.trans (min_le_right _ _)⟩

/-- More wage never lowers what the IACK saves by more than 2 cents. -/
lemma iackVoordeel_bijna_monotoon {r : Jaarregels} (hr : r = regels2026 ∨ r = regels2027)
    {x y : Euro} (h0 : 0 ≤ x) (hxy : x ≤ y) : iackVoordeel r x ≤ iackVoordeel r y + 1 / 50 := by
  have hp : (0 : ℚ) ≤ pct 11.45 := by norm_num [pct]
  rcases hr with rfl | rfl
  · rw [iackVoordeel26, iackVoordeel26]
    rcases le_or_gt y 38883 with h | h
    · exact voordeel_mono (iack_nonneg hp (by norm_num)) (iack_mono hp hxy) (by norm_num)
        (F26_bijna_monotoon h0 hxy h)
    · have h1 := (voordeel_tussen (f := F26 x) (iack_nonneg (g := 6239) (m := 3032) (x := x) hp
        (by norm_num))).2
      have h2 := iack_mono (g := 6239) (m := 3032) hp hxy
      have h3 := voordeel_vol (f := F26 y) (iack_nonneg (g := 6239) (m := 3032) (x := y) hp
        (by norm_num)) ((min_le_right _ _).trans (F26_hoog h))
      linarith
  · rw [iackVoordeel27, iackVoordeel27]
    rcases le_or_gt y 39337 with h | h
    · exact voordeel_mono (iack_nonneg hp (by norm_num)) (iack_mono hp hxy) (by norm_num)
        (F27_bijna_monotoon h0 hxy h)
    · have h1 := (voordeel_tussen (f := F27 x) (iack_nonneg (g := 6336) (m := 2927) (x := x) hp
        (by norm_num))).2
      have h2 := iack_mono (g := 6336) (m := 2927) hp hxy
      have h3 := voordeel_vol (f := F27 y) (iack_nonneg (g := 6336) (m := 2927) (x := y) hp
        (by norm_num)) ((min_le_right _ _).trans (F27_hoog h))
      linarith

/-- Above a wage of € 39.337 the IACK saves its maximum, so nobody saves more. -/
lemma iackVoordeel_hoog {r : Jaarregels} (hr : r = regels2026 ∨ r = regels2027) {x y : Euro}
    (h : 39337 < y) : iackVoordeel r x ≤ iackVoordeel r y := by
  have hp : (0 : ℚ) ≤ pct 11.45 := by norm_num [pct]
  rcases hr with rfl | rfl
  · rw [iackVoordeel26, iackVoordeel26]
    have h1 := (voordeel_tussen (f := F26 x) (iack_nonneg (g := 6239) (m := 3032) (x := x) hp
      (by norm_num))).2
    have h2 := min_le_right (pct 11.45 * max 0 (x - 6239)) 3032
    have h3 := voordeel_vol (f := F26 y) (iack_nonneg (g := 6239) (m := 3032) (x := y) hp
      (by norm_num)) ((min_le_right _ _).trans (F26_hoog (by linarith)))
    have h4 : min (pct 11.45 * max 0 (y - 6239)) 3032 = 3032 := by
      rw [max_eq_right (by linarith : (0 : ℚ) ≤ y - 6239)]
      exact min_eq_right (by norm_num [pct]; linarith)
    linarith
  · rw [iackVoordeel27, iackVoordeel27]
    have h1 := (voordeel_tussen (f := F27 x) (iack_nonneg (g := 6336) (m := 2927) (x := x) hp
      (by norm_num))).2
    have h2 := min_le_right (pct 11.45 * max 0 (x - 6336)) 2927
    have h3 := voordeel_vol (f := F27 y) (iack_nonneg (g := 6336) (m := 2927) (x := y) hp
      (by norm_num)) ((min_le_right _ _).trans (F27_hoog h))
    have h4 : min (pct 11.45 * max 0 (y - 6336)) 2927 = 2927 := by
      rw [max_eq_right (by linarith : (0 : ℚ) ≤ y - 6336)]
      exact min_eq_right (by norm_num [pct]; linarith)
    linarith

/-- Up to a wage of € 9.405 the IACK saves at most € 400, from € 29.736 at least € 2.000. -/
lemma iackVoordeel_grenzen {r : Jaarregels} (hr : r = regels2026 ∨ r = regels2027) (w : Euro) :
    (w ≤ 9405 → iackVoordeel r w ≤ 400) ∧ (29736 ≤ w → 2000 ≤ iackVoordeel r w) := by
  have hp : (0 : ℚ) ≤ pct 11.45 := by norm_num [pct]
  constructor
  · intro h
    have h5 : pct 11.45 * 3166 ≤ 400 := by norm_num [pct]
    have h3 : ∀ g : ℚ, 6239 ≤ g → pct 11.45 * max 0 (w - g) ≤ pct 11.45 * 3166 := fun g hg =>
      mul_le_mul_of_nonneg_left (max_le (by norm_num) (by linarith)) hp
    rcases hr with rfl | rfl
    · rw [iackVoordeel26]
      linarith [(voordeel_tussen (f := F26 w) (iack_nonneg (g := 6239) (m := 3032) (x := w) hp
        (by norm_num))).2, min_le_left (pct 11.45 * max 0 (w - 6239)) 3032, h3 6239 le_rfl]
    · rw [iackVoordeel27]
      linarith [(voordeel_tussen (f := F27 w) (iack_nonneg (g := 6336) (m := 2927) (x := w) hp
        (by norm_num))).2, min_le_left (pct 11.45 * max 0 (w - 6336)) 2927,
        h3 6336 (by norm_num)]
  · intro h
    have h1 := iackVoordeel_bijna_monotoon hr (by norm_num) h
    have h2 : 2001 ≤ iackVoordeel r 29736 := by rcases hr with rfl | rfl <;> decide +kernel
    linarith

/-! ## Helpers: the toeslagen without savings -/

/-- Without savings the toeslagen look at the wages. -/
lemma toetsingsinkomen_lonen {r : Jaarregels} (hr : r = regels2026 ∨ r = regels2027)
    (h : Werknemershuishouden) (hs : h.spaargeld = 0) (x : Euro) :
    toetsingsinkomen h x r = x + h.partner.getD 0 := by
  rcases hr with rfl | rfl
  · rw [toetsingsinkomen, Toeslagen.aangifte_eq h hs, Toeslagen.aangiftePartner_eq h hs]
    simp only [Toeslagen.verzamelinkomen_loon]
    rcases h.partner with _ | p <;> simp
  · exact Loon2027.toetsingsinkomen_loon h hs x

private lemma zA26 (x : Euro) : zorgtoeslagVoorAfronding (alleen 0 0) x regels2026
    = max 0 (1550.44768 - 0.1373 * max 0 (x - 29736)) := by
  have t := (Toeslagen.vermogenstoetsen (alleen 0 0) rfl x).1
  rw [zorgtoeslagVoorAfronding, t, toetsingsinkomen_lonen (.inl rfl) _ rfl]
  simp only [↓reduceIte, alleen, Option.isSome_none, Option.getD_none, add_zero]
  exact (Zorgtoeslag.jaarbedrag_alleenstaande x).trans (by norm_num [pct])

private lemma zP26 (a b : Euro) : zorgtoeslagVoorAfronding (huishoudenSamen 0 0 b) a regels2026
    = max 0 (2962.62296 - 0.1373 * max 0 (a + b - 29736)) := by
  have t := (Toeslagen.vermogenstoetsen (huishoudenSamen 0 0 b) rfl a).1
  rw [zorgtoeslagVoorAfronding, t, toetsingsinkomen_lonen (.inl rfl) _ rfl]
  simp only [↓reduceIte, huishoudenSamen, Option.isSome_some, Option.getD_some]
  exact (Zorgtoeslag.jaarbedrag_partners _).trans (by norm_num [pct])

private lemma kA26 {n : ℕ} (hn : n ≠ 0) (x : Euro) :
    kindgebondenBudgetVoorAfronding (alleen n 0) x regels2026
      = max 0 (n * 2580 + 3416 - 0.076 * max 0 (x - 29736)) := by
  have t := (Toeslagen.vermogenstoetsen (alleen n 0) rfl x).2.1
  rw [kindgebondenBudgetVoorAfronding, t, toetsingsinkomen_lonen (.inl rfl) _ rfl]
  simp only [↓reduceIte, alleen, Option.isSome_none, Option.getD_none, add_zero]
  exact (KindgebondenBudget.jaarbedrag_alleenstaande n 0 0 hn x).trans (by norm_num [pct])

private lemma kP26 {n : ℕ} (hn : n ≠ 0) (a b : Euro) :
    kindgebondenBudgetVoorAfronding (huishoudenSamen n 0 b) a regels2026
      = max 0 (n * 2580 - 0.076 * max 0 (a + b - 39141)) := by
  have t := (Toeslagen.vermogenstoetsen (huishoudenSamen n 0 b) rfl a).2.1
  rw [kindgebondenBudgetVoorAfronding, t, toetsingsinkomen_lonen (.inl rfl) _ rfl]
  simp only [↓reduceIte, huishoudenSamen, Option.isSome_some, Option.getD_some]
  exact (KindgebondenBudget.jaarbedrag_partners n 0 0 hn _).trans (by norm_num [pct])

private lemma zA27 (x : Euro) : zorgtoeslagVoorAfronding (alleen 0 0) x regels2027
    = max 0 (1689.437 - 0.1376 * max 0 (x - 30910)) := by
  have t := (Loon2027.vermogenstoetsen (alleen 0 0) rfl x).1
  rw [zorgtoeslagVoorAfronding, t, toetsingsinkomen_lonen (.inr rfl) _ rfl]
  simp only [↓reduceIte, alleen, Option.isSome_none, Option.getD_none, add_zero,
    Zorgtoeslag.zorgtoeslagJaarbedrag, Zorgtoeslag.normpremie, voorZoverMeerDan,
    Zorgtoeslag.p2027, Awir.drempelinkomen2027, Bool.false_eq_true, Bool.false_and]
  congr 1
  simp only [pct]
  ring

private lemma zP27 (a b : Euro) : zorgtoeslagVoorAfronding (huishoudenSamen 0 0 b) a regels2027
    = max 0 (3240.7063 - 0.1376 * max 0 (a + b - 30910)) := by
  have t := (Loon2027.vermogenstoetsen (huishoudenSamen 0 0 b) rfl a).1
  rw [zorgtoeslagVoorAfronding, t, toetsingsinkomen_lonen (.inr rfl) _ rfl]
  simp only [↓reduceIte, huishoudenSamen, Option.isSome_some, Option.getD_some,
    Zorgtoeslag.zorgtoeslagJaarbedrag, Zorgtoeslag.normpremie, voorZoverMeerDan,
    Zorgtoeslag.p2027, Awir.drempelinkomen2027, Bool.not_true, Bool.and_false, Bool.false_eq_true]
  congr 1
  simp only [pct]
  ring

private lemma kA27 {n : ℕ} (hn : n ≠ 0) (x : Euro) :
    kindgebondenBudgetVoorAfronding (alleen n 0) x regels2027
      = max 0 (n * 2716 + 3505 - 0.0805 * max 0 (x - 30910)) := by
  have t := (Loon2027.vermogenstoetsen (alleen n 0) rfl x).2.1
  rw [kindgebondenBudgetVoorAfronding, t, toetsingsinkomen_lonen (.inr rfl) _ rfl]
  norm_num [alleen, KindgebondenBudget.kindgebondenBudgetJaarbedrag,
    KindgebondenBudget.somBedragen, verminderdTotNihil, voorZoverMeerDan,
    KindgebondenBudget.p2027, Awir.drempelinkomen2027, hn, pct]

private lemma kP27 {n : ℕ} (hn : n ≠ 0) (a b : Euro) :
    kindgebondenBudgetVoorAfronding (huishoudenSamen n 0 b) a regels2027
      = max 0 (n * 2716 - 0.0805 * max 0 (a + b - 40560)) := by
  have t := (Loon2027.vermogenstoetsen (huishoudenSamen n 0 b) rfl a).2.1
  rw [kindgebondenBudgetVoorAfronding, t, toetsingsinkomen_lonen (.inr rfl) _ rfl]
  norm_num [huishoudenSamen, KindgebondenBudget.kindgebondenBudgetJaarbedrag,
    KindgebondenBudget.somBedragen, verminderdTotNihil, voorZoverMeerDan,
    KindgebondenBudget.p2027, Awir.drempelinkomen2027, hn, pct]

/-- Without children there is no kindgebonden budget. -/
private lemma kgb_nihil (r : Jaarregels) (h : Werknemershuishouden) (hk : h.kinderen = 0)
    (x : Euro) : kindgebondenBudgetVoorAfronding h x r = 0 := by
  simp [kindgebondenBudgetVoorAfronding, KindgebondenBudget.kindgebondenBudgetJaarbedrag, hk]

/-- Without rent there is no huurtoeslag. -/
private lemma huurtoeslag_nihil {r : Jaarregels} (hr : r = regels2026 ∨ r = regels2027)
    (h : Werknemershuishouden) (hh : h.huur = 0) (x : Euro) :
    huurtoeslagVoorAfronding h x r = 0 := by
  have key : ∀ (m : ℕ) (y : Euro),
      Huurtoeslag.huurtoeslagInMaand r.huurtoeslag m false 0 y = 0 := by
    intro m y
    have hb : 0 ≤ Huurtoeslag.basishuur r.huurtoeslag m := by
      unfold Huurtoeslag.basishuur
      rcases hr with rfl | rfl <;> split_ifs <;>
        norm_num [regels2026, regels2027, Huurtoeslag.p2026, Huurtoeslag.p2027]
    have ha : 0 ≤ Huurtoeslag.aftoppingsgrens r.huurtoeslag m := by
      unfold Huurtoeslag.aftoppingsgrens
      rcases hr with rfl | rfl <;> split_ifs <;>
        norm_num [regels2026, regels2027, Huurtoeslag.p2026, Huurtoeslag.p2027]
    have hf : 0 ≤ Huurtoeslag.afbouw r.huurtoeslag m y := by
      unfold Huurtoeslag.afbouw Huurtoeslag.afbouwpercentage voorZoverMeerDan
      apply mul_nonneg (le_max_left _ _)
      rcases hr with rfl | rfl <;> split_ifs <;>
        norm_num [regels2026, regels2027, Huurtoeslag.p2026, Huurtoeslag.p2027, pct]
    have hk : 0 ≤ r.huurtoeslag.kwaliteitskortingsgrens := by
      rcases hr with rfl | rfl <;>
        norm_num [regels2026, regels2027, Huurtoeslag.p2026, Huurtoeslag.p2027]
    have hm : 0 ≤ Huurtoeslag.maximaleHuurgrens r.huurtoeslag false := by
      rcases hr with rfl | rfl <;>
        norm_num [regels2026, regels2027, Huurtoeslag.maximaleHuurgrens, Huurtoeslag.p2026,
          Huurtoeslag.p2027]
    have hv : Huurtoeslag.huurtoeslagVoorInkomen r.huurtoeslag m false 0 = 0 := by
      simp only [Huurtoeslag.huurtoeslagVoorInkomen, Huurtoeslag.deelTussen, voorZoverMeerDan]
      rw [min_eq_left hm, min_eq_left hk, min_eq_left ha, max_eq_left (by linarith),
        max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    rw [Huurtoeslag.huurtoeslagInMaand, hv, verminderdTotNihil, max_eq_left (by linarith)]
  rw [huurtoeslagVoorAfronding, hh, key]
  simp

/-! ## Helpers: together or apart, without savings -/

/-- One joint award of zorgtoeslag is never more than two awards. -/
private lemma zorg_samen_le {r : Jaarregels} (hr : r = regels2026 ∨ r = regels2027) {a b : Euro}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((tk (zorgtoeslagVoorAfronding (huishoudenSamen 0 0 b) a r) : ℤ) : ℚ)
      ≤ tk (zorgtoeslagVoorAfronding (alleen 0 0) a r)
        + tk (zorgtoeslagVoorAfronding (alleen 0 0) b r) := by
  -- before rounding: nil, or at least € 100 less than the two together
  have key : zorgtoeslagVoorAfronding (huishoudenSamen 0 0 b) a r = 0 ∨
      0 ≤ zorgtoeslagVoorAfronding (huishoudenSamen 0 0 b) a r ∧
        zorgtoeslagVoorAfronding (huishoudenSamen 0 0 b) a r + 100
          ≤ zorgtoeslagVoorAfronding (alleen 0 0) a r
            + zorgtoeslagVoorAfronding (alleen 0 0) b r := by
    rcases hr with rfl | rfl
    · rw [zA26, zA26, zP26]
      rcases le_total (2962.62296 - 0.1373 * max 0 (a + b - 29736)) 0 with h | h
      · exact .inl (max_eq_left h)
      right
      rw [max_eq_right h]
      refine ⟨h, ?_⟩
      have h1 := le_max_right 0 (1550.44768 - 0.1373 * max 0 (a - 29736))
      have h2 := le_max_right 0 (1550.44768 - 0.1373 * max 0 (b - 29736))
      have h3 := le_max_left 0 (a + b - 29736)
      have h4 := le_max_right 0 (a + b - 29736)
      rcases max_cases 0 (a - 29736) with ⟨e1, g1⟩ | ⟨e1, g1⟩ <;>
      rcases max_cases 0 (b - 29736) with ⟨e2, g2⟩ | ⟨e2, g2⟩ <;> linarith
    · rw [zA27, zA27, zP27]
      rcases le_total (3240.7063 - 0.1376 * max 0 (a + b - 30910)) 0 with h | h
      · exact .inl (max_eq_left h)
      right
      rw [max_eq_right h]
      refine ⟨h, ?_⟩
      have h1 := le_max_right 0 (1689.437 - 0.1376 * max 0 (a - 30910))
      have h2 := le_max_right 0 (1689.437 - 0.1376 * max 0 (b - 30910))
      have h3 := le_max_left 0 (a + b - 30910)
      have h4 := le_max_right 0 (a + b - 30910)
      rcases max_cases 0 (a - 30910) with ⟨e1, g1⟩ | ⟨e1, g1⟩ <;>
      rcases max_cases 0 (b - 30910) with ⟨e2, g2⟩ | ⟨e2, g2⟩ <;> linarith
  rcases key with h | ⟨h0, h⟩
  · have h1 := tk_nonneg (zorgtoeslagVoorAfronding (alleen 0 0) a r)
    have h2 := tk_nonneg (zorgtoeslagVoorAfronding (alleen 0 0) b r)
    rw [h, show tk 0 = 0 by decide +kernel]
    push_cast
    linarith
  · linarith [tk_le h0, le_tk (zorgtoeslagVoorAfronding (alleen 0 0) a r),
      le_tk (zorgtoeslagVoorAfronding (alleen 0 0) b r)]

/-- The kindgebonden budget of toeslagpartners is never more than that of the parent alone. -/
private lemma kgb_samen_le {r : Jaarregels} (hr : r = regels2026 ∨ r = regels2027) (n : ℕ)
    (a : Euro) {b : Euro} (hb : 0 ≤ b) :
    ((tk (kindgebondenBudgetVoorAfronding (huishoudenSamen n 0 b) a r) : ℤ) : ℚ)
      ≤ tk (kindgebondenBudgetVoorAfronding (alleen n 0) a r) := by
  apply tk_mono
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [kgb_nihil r _ hn, kgb_nihil r _ hn]
  rcases hr with rfl | rfl
  · rw [kA26 hn.ne', kP26 hn.ne']
    refine max_le_max le_rfl ?_
    have h1 := le_max_left 0 (a + b - 39141)
    have h2 := le_max_right 0 (a + b - 39141)
    rcases max_cases 0 (a - 29736) with ⟨e, g⟩ | ⟨e, g⟩ <;> linarith
  · rw [kA27 hn.ne', kP27 hn.ne']
    refine max_le_max le_rfl ?_
    have h1 := le_max_left 0 (a + b - 40560)
    have h2 := le_max_right 0 (a + b - 40560)
    rcases max_cases 0 (a - 30910) with ⟨e, g⟩ | ⟨e, g⟩ <;> linarith

/-- The change without rent, for two who are partners for the income tax and the toeslagen. -/
private lemma verandering_partners {r : Jaarregels} (hr : r = regels2026 ∨ r = regels2027)
    {s : Samenwoners} (hf : fiscalePartners s = true) (ht : r.toeslagpartners s = true) (n : ℕ)
    (a b : Euro) :
    verandering r s { kinderen := n, loonA := a, loonB := b }
      = (if 0 < n ∧ b ≤ a then iackVoordeel r b - iackVoordeel r a else 0)
        + (tk (zorgtoeslagVoorAfronding (huishoudenSamen 0 0 b) a r)
          - (tk (zorgtoeslagVoorAfronding (alleen 0 0) a r)
            + tk (zorgtoeslagVoorAfronding (alleen 0 0) b r)))
        + (tk (kindgebondenBudgetVoorAfronding (huishoudenSamen n 0 b) a r)
          - tk (kindgebondenBudgetVoorAfronding (alleen n 0) a r)) := by
  rw [verandering_per_regel, veranderingBelasting_partners hr hf, veranderingZorgtoeslag,
    veranderingKindgebondenBudget, veranderingHuurtoeslag, zorgtoeslagSamen,
    kindgebondenBudgetSamen, huurtoeslagSamen, ite_eq_left ht, ite_eq_left ht,
    huurtoeslag_nihil hr _ rfl,
    huurtoeslag_nihil hr _ rfl, huurtoeslag_nihil hr _ rfl, show tk 0 = 0 by decide +kernel]
  push_cast
  ring

/-- Toeslagpartners are partners for the income tax too, in both years. -/
private lemma ook_fiscaal {r : Jaarregels} (hr : r = regels2026 ∨ r = regels2027)
    {s : Samenwoners} (hs : r.toeslagpartners s = true) : fiscalePartners s = true := by
  rcases hr with rfl | rfl
  · exact hs
  · have h : toeslagpartners2027 s = true := hs
    simp only [toeslagpartners2027, fiscalePartners, partnersVolgensAwr, Bool.or_eq_true,
      Bool.and_eq_true] at h ⊢
    tauto

/-- What toeslagpartners lose of the zorgtoeslag and the kindgebonden budget in 2026: at least
€ 3.552, unless the parent earns more than € 29.736 and the other less than € 9.405. Then the IACK
that moves makes up the rest. -/
private lemma toeslagen_verlies26 {n : ℕ} (hn : 0 < n) {a b : Euro} (ha : 0 ≤ a)
    (ha' : a ≤ 60000) (hb : 0 ≤ b) {S : ℚ}
    (hS : S = (tk (zorgtoeslagVoorAfronding (huishoudenSamen 0 0 b) a regels2026)
          - (tk (zorgtoeslagVoorAfronding (alleen 0 0) a regels2026)
            + tk (zorgtoeslagVoorAfronding (alleen 0 0) b regels2026)))
        + (tk (kindgebondenBudgetVoorAfronding (huishoudenSamen n 0 b) a regels2026)
          - tk (kindgebondenBudgetVoorAfronding (alleen n 0) a regels2026))) :
    (S ≤ -3552 ∧ (b ≤ a → S ≤ -3552 - 1 / 50)) ∨ (29736 < a ∧ b < 9405 ∧ S ≤ -3552 + 1599) := by
  have hz := zorg_samen_le (.inl rfl) ha hb
  have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have tk0 : ((tk 0 : ℤ) : ℚ) = 0 := by rw [show tk 0 = 0 by decide +kernel]; norm_num
  -- the awards of someone alone up to the drempelinkomen
  have zvol : ∀ x : ℚ, x ≤ 29736 →
      ((tk (zorgtoeslagVoorAfronding (alleen 0 0) x regels2026) : ℤ) : ℚ) = 1550 := by
    intro x hx
    rw [zA26, max_eq_left (by linarith : x - 29736 ≤ 0),
      show tk (max 0 (1550.44768 - 0.1373 * 0)) = 1550 by decide +kernel]
    norm_num
  rcases le_or_gt a 29736 with h | h
  · left
    have k1 : ((tk (kindgebondenBudgetVoorAfronding (alleen n 0) a regels2026) : ℤ) : ℚ)
        = n * 2580 + 3416 := by
      have h1 := tk_heel (n := n * 2580 + 3416) (by omega)
      push_cast at h1
      rw [kA26 hn.ne', max_eq_left (by linarith : a - 29736 ≤ 0), mul_zero, sub_zero,
        max_eq_right (by positivity), h1]
    rcases le_or_gt b 29736 with g | g
    · have k2 : ((tk (kindgebondenBudgetVoorAfronding (huishoudenSamen n 0 b) a regels2026) : ℤ)
          : ℚ) ≤ n * 2580 := by
        have h1 := tk_heel (n := n * 2580) (by omega)
        push_cast at h1
        rw [kP26 hn.ne']
        refine (tk_mono (y := n * 2580) (max_le (by positivity) ?_)).trans h1.le
        linarith [le_max_left 0 (a + b - 39141)]
      have z2 : ((tk (zorgtoeslagVoorAfronding (huishoudenSamen 0 0 b) a regels2026) : ℤ) : ℚ)
          ≤ 2963 := by
        have h1 : ((tk 2962.62296 : ℤ) : ℚ) = 2963 := by
          rw [show tk 2962.62296 = 2963 by decide +kernel]; norm_num
        rw [zP26]
        refine (tk_mono (y := 2962.62296) (max_le (by norm_num) ?_)).trans h1.le
        linarith [le_max_left 0 (a + b - 29736)]
      rw [hS, k1, zvol a h, zvol b g]
      constructor <;> intros <;> linarith
    · refine ⟨?_, fun hba => absurd hba (by linarith)⟩
      have s1 := le_max_right 0 (a + b - 29736)
      have s2 := le_max_right 0 (a + b - 39141)
      have s3 := le_max_left 0 (a + b - 39141)
      rw [hS, k1, zvol a h, zA26, zP26, kP26 hn.ne', max_eq_right (by linarith : 0 ≤ b - 29736)]
      rcases le_or_gt (47 / 2) (1550.44768 - 0.1373 * (b - 29736)) with w | w
      · have h1 : ((tk (max 0 (2962.62296 - 0.1373 * max 0 (a + b - 29736))) : ℤ) : ℚ)
            ≤ tk (1550.44768 - 0.1373 * (b - 29736) + (2962.62296 - 1550.44768)) := by
          refine tk_mono (max_le (by linarith) ?_)
          linarith
        have h2 := tk_le (x := 1550.44768 - 0.1373 * (b - 29736) + (2962.62296 - 1550.44768))
          (by linarith)
        have h3 := le_tk_vanaf w
        have h4 : ((tk (max 0 (n * 2580 - 0.076 * max 0 (a + b - 39141))) : ℤ) : ℚ)
            ≤ n * 2580 := by
          have h1 := tk_heel (n := n * 2580) (by omega)
          push_cast at h1
          refine (tk_mono (y := n * 2580) (max_le (by positivity) ?_)).trans h1.le
          linarith
        rw [max_eq_right (by linarith : 0 ≤ 1550.44768 - 0.1373 * (b - 29736))]
        linarith
      · have h1 : ((tk (max 0 (2962.62296 - 0.1373 * max 0 (a + b - 29736))) : ℤ) : ℚ)
            ≤ tk (47 / 2 + (2962.62296 - 1550.44768)) := by
          refine tk_mono (max_le (by norm_num) ?_)
          linarith
        have h2 := tk_le (x := 47 / 2 + (2962.62296 - 1550.44768)) (by norm_num)
        have h3 := tk_nonneg (max 0 (1550.44768 - 0.1373 * (b - 29736)))
        have h4 : ((tk (max 0 (n * 2580 - 0.076 * max 0 (a + b - 39141))) : ℤ) : ℚ)
            ≤ tk (n * 2580 - 100) := by
          refine tk_mono (max_le (by linarith) ?_)
          linarith
        have h5 := tk_le (x := n * 2580 - 100) (by linarith)
        linarith
  · have k1 : n * 2580 + 3416 - 0.076 * (a - 29736) - 1 / 2
        ≤ ((tk (kindgebondenBudgetVoorAfronding (alleen n 0) a regels2026) : ℤ) : ℚ) := by
      rw [kA26 hn.ne', max_eq_right (by linarith : 0 ≤ a - 29736),
        max_eq_right (by linarith)]
      exact le_tk_vanaf (by linarith)
    have s2 := le_max_right 0 (a + b - 39141)
    have k2 : ((tk (kindgebondenBudgetVoorAfronding (huishoudenSamen n 0 b) a regels2026) : ℤ)
        : ℚ) ≤ 0 ∨ ((tk (kindgebondenBudgetVoorAfronding (huishoudenSamen n 0 b) a regels2026) : ℤ)
        : ℚ) ≤ n * 2580 - 0.076 * (a + b - 39141) + 1 / 2 := by
      rw [kP26 hn.ne']
      rcases le_total (n * 2580 - 0.076 * max 0 (a + b - 39141)) 0 with g | g
      · left; rw [max_eq_left g, tk0]
      · right
        have := tk_le g
        rw [max_eq_right g]
        linarith
    rcases le_or_gt 9405 b with g | g
    · left
      suffices hh : S ≤ -3552 - 1 / 50 from ⟨by linarith, fun _ => hh⟩
      rcases k2 with k2 | k2
      · linarith
      rcases le_or_gt b 29736 with g' | g'
      · have z1 := le_tk (zorgtoeslagVoorAfronding (alleen 0 0) a regels2026)
        have z2 := le_max_right 0 (1550.44768 - 0.1373 * max 0 (a - 29736))
        rw [← zA26, max_eq_right (by linarith : 0 ≤ a - 29736)] at z2
        have z3 : ((tk (zorgtoeslagVoorAfronding (huishoudenSamen 0 0 b) a regels2026) : ℤ) : ℚ)
            ≤ max 0 (2962.62296 - 0.1373 * (a + b - 29736)) + 1 / 2 := by
          rw [zP26, max_eq_right (by linarith : 0 ≤ a + b - 29736)]
          exact tk_le (le_max_left _ _)
        have z4 := zvol b g'
        have z5 := tk_nonneg (zorgtoeslagVoorAfronding (alleen 0 0) a regels2026)
        rcases max_cases 0 (2962.62296 - 0.1373 * (a + b - 29736)) with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith
      · linarith
    · right
      refine ⟨h, g, ?_⟩
      rcases k2 with k2 | k2 <;> linarith

/-- What toeslagpartners lose of the zorgtoeslag and the kindgebonden budget in 2027: at least
€ 3.641, unless the parent earns more than € 30.910 and the other less than € 9.405. Then the IACK
that moves makes up the rest. -/
private lemma toeslagen_verlies27 {n : ℕ} (hn : 0 < n) {a b : Euro} (ha : 0 ≤ a)
    (ha' : a ≤ 60000) (hb : 0 ≤ b) {S : ℚ}
    (hS : S = (tk (zorgtoeslagVoorAfronding (huishoudenSamen 0 0 b) a regels2027)
          - (tk (zorgtoeslagVoorAfronding (alleen 0 0) a regels2027)
            + tk (zorgtoeslagVoorAfronding (alleen 0 0) b regels2027)))
        + (tk (kindgebondenBudgetVoorAfronding (huishoudenSamen n 0 b) a regels2027)
          - tk (kindgebondenBudgetVoorAfronding (alleen n 0) a regels2027))) :
    (S ≤ -3641 ∧ (b ≤ a → S ≤ -3641 - 1 / 50)) ∨ (30910 < a ∧ b < 9405 ∧ S ≤ -3641 + 1599) := by
  have hz := zorg_samen_le (.inr rfl) ha hb
  have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have tk0 : ((tk 0 : ℤ) : ℚ) = 0 := by rw [show tk 0 = 0 by decide +kernel]; norm_num
  -- the awards of someone alone up to the drempelinkomen
  have zvol : ∀ x : ℚ, x ≤ 30910 →
      ((tk (zorgtoeslagVoorAfronding (alleen 0 0) x regels2027) : ℤ) : ℚ) = 1689 := by
    intro x hx
    rw [zA27, max_eq_left (by linarith : x - 30910 ≤ 0),
      show tk (max 0 (1689.437 - 0.1376 * 0)) = 1689 by decide +kernel]
    norm_num
  rcases le_or_gt a 30910 with h | h
  · left
    have k1 : ((tk (kindgebondenBudgetVoorAfronding (alleen n 0) a regels2027) : ℤ) : ℚ)
        = n * 2716 + 3505 := by
      have h1 := tk_heel (n := n * 2716 + 3505) (by omega)
      push_cast at h1
      rw [kA27 hn.ne', max_eq_left (by linarith : a - 30910 ≤ 0), mul_zero, sub_zero,
        max_eq_right (by positivity), h1]
    rcases le_or_gt b 30910 with g | g
    · have k2 : ((tk (kindgebondenBudgetVoorAfronding (huishoudenSamen n 0 b) a regels2027) : ℤ)
          : ℚ) ≤ n * 2716 := by
        have h1 := tk_heel (n := n * 2716) (by omega)
        push_cast at h1
        rw [kP27 hn.ne']
        refine (tk_mono (y := n * 2716) (max_le (by positivity) ?_)).trans h1.le
        linarith [le_max_left 0 (a + b - 40560)]
      have z2 : ((tk (zorgtoeslagVoorAfronding (huishoudenSamen 0 0 b) a regels2027) : ℤ) : ℚ)
          ≤ 3241 := by
        have h1 : ((tk 3240.7063 : ℤ) : ℚ) = 3241 := by
          rw [show tk 3240.7063 = 3241 by decide +kernel]; norm_num
        rw [zP27]
        refine (tk_mono (y := 3240.7063) (max_le (by norm_num) ?_)).trans h1.le
        linarith [le_max_left 0 (a + b - 30910)]
      rw [hS, k1, zvol a h, zvol b g]
      constructor <;> intros <;> linarith
    · refine ⟨?_, fun hba => absurd hba (by linarith)⟩
      have s1 := le_max_right 0 (a + b - 30910)
      have s2 := le_max_right 0 (a + b - 40560)
      have s3 := le_max_left 0 (a + b - 40560)
      rw [hS, k1, zvol a h, zA27, zP27, kP27 hn.ne', max_eq_right (by linarith : 0 ≤ b - 30910)]
      rcases le_or_gt (47 / 2) (1689.437 - 0.1376 * (b - 30910)) with w | w
      · have h1 : ((tk (max 0 (3240.7063 - 0.1376 * max 0 (a + b - 30910))) : ℤ) : ℚ)
            ≤ tk (1689.437 - 0.1376 * (b - 30910) + (3240.7063 - 1689.437)) := by
          refine tk_mono (max_le (by linarith) ?_)
          linarith
        have h2 := tk_le (x := 1689.437 - 0.1376 * (b - 30910) + (3240.7063 - 1689.437))
          (by linarith)
        have h3 := le_tk_vanaf w
        have h4 : ((tk (max 0 (n * 2716 - 0.0805 * max 0 (a + b - 40560))) : ℤ) : ℚ)
            ≤ n * 2716 := by
          have h1 := tk_heel (n := n * 2716) (by omega)
          push_cast at h1
          refine (tk_mono (y := n * 2716) (max_le (by positivity) ?_)).trans h1.le
          linarith
        rw [max_eq_right (by linarith : 0 ≤ 1689.437 - 0.1376 * (b - 30910))]
        linarith
      · have h1 : ((tk (max 0 (3240.7063 - 0.1376 * max 0 (a + b - 30910))) : ℤ) : ℚ)
            ≤ tk (47 / 2 + (3240.7063 - 1689.437)) := by
          refine tk_mono (max_le (by norm_num) ?_)
          linarith
        have h2 := tk_le (x := 47 / 2 + (3240.7063 - 1689.437)) (by norm_num)
        have h3 := tk_nonneg (max 0 (1689.437 - 0.1376 * (b - 30910)))
        have h4 : ((tk (max 0 (n * 2716 - 0.0805 * max 0 (a + b - 40560))) : ℤ) : ℚ)
            ≤ tk (n * 2716 - 100) := by
          refine tk_mono (max_le (by linarith) ?_)
          linarith
        have h5 := tk_le (x := n * 2716 - 100) (by linarith)
        linarith
  · have k1 : n * 2716 + 3505 - 0.0805 * (a - 30910) - 1 / 2
        ≤ ((tk (kindgebondenBudgetVoorAfronding (alleen n 0) a regels2027) : ℤ) : ℚ) := by
      rw [kA27 hn.ne', max_eq_right (by linarith : 0 ≤ a - 30910),
        max_eq_right (by linarith)]
      exact le_tk_vanaf (by linarith)
    have s2 := le_max_right 0 (a + b - 40560)
    have k2 : ((tk (kindgebondenBudgetVoorAfronding (huishoudenSamen n 0 b) a regels2027) : ℤ)
        : ℚ) ≤ 0 ∨ ((tk (kindgebondenBudgetVoorAfronding (huishoudenSamen n 0 b) a regels2027) : ℤ)
        : ℚ) ≤ n * 2716 - 0.0805 * (a + b - 40560) + 1 / 2 := by
      rw [kP27 hn.ne']
      rcases le_total (n * 2716 - 0.0805 * max 0 (a + b - 40560)) 0 with g | g
      · left; rw [max_eq_left g, tk0]
      · right
        have := tk_le g
        rw [max_eq_right g]
        linarith
    rcases le_or_gt 9405 b with g | g
    · left
      suffices hh : S ≤ -3641 - 1 / 50 from ⟨by linarith, fun _ => hh⟩
      rcases k2 with k2 | k2
      · linarith
      rcases le_or_gt b 30910 with g' | g'
      · have z1 := le_tk (zorgtoeslagVoorAfronding (alleen 0 0) a regels2027)
        have z2 := le_max_right 0 (1689.437 - 0.1376 * max 0 (a - 30910))
        rw [← zA27, max_eq_right (by linarith : 0 ≤ a - 30910)] at z2
        have z3 : ((tk (zorgtoeslagVoorAfronding (huishoudenSamen 0 0 b) a regels2027) : ℤ) : ℚ)
            ≤ max 0 (3240.7063 - 0.1376 * (a + b - 30910)) + 1 / 2 := by
          rw [zP27, max_eq_right (by linarith : 0 ≤ a + b - 30910)]
          exact tk_le (le_max_left _ _)
        have z4 := zvol b g'
        have z5 := tk_nonneg (zorgtoeslagVoorAfronding (alleen 0 0) a regels2027)
        rcases max_cases 0 (3240.7063 - 0.1376 * (a + b - 30910)) with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith
      · linarith
    · right
      refine ⟨h, g, ?_⟩
      rcases k2 with k2 | k2 <;> linarith

/-! ## Results: one household, worked out -/

/-- A made-up household. The first adult earns € 30.000, has two children under 12 and rents a home
for € 750 a month. The second earns € 25.000 and has no rented home of his own. Both have only a
wage, no savings and no paid childcare, and nothing changes during the year. -/
@[modelkeuze "voorbeeld: ouder met € 30.000 en twee kinderen, huur € 750; de ander heeft € 25.000"]
def voorbeeld : Verhuizing := { kinderen := 2, loonA := 30000, loonB := 25000, huurA := 750 }

/-- Living together costs a parent on € 30.000 with two children under 12 and a rent of € 750 a
month, and another adult on € 25.000 without a rented home, € 14.296,39 in 2026, married or not:
€ 1.461,39 more tax and premiums, and less zorgtoeslag (€ 3.064), kindgebonden budget (€ 4.601) and
huurtoeslag (€ 5.170). With no third adult in the home, the children make them partners for the
toeslagen and for the income tax (Awir art. 3 lid 2 e, Wet IB art. 1.2 lid 1 e). The parent has the
IACK when they live apart, the other adult when they live together.
A made-up household, a whole year, wages only, no savings, no paid childcare. What they save by
sharing rent and living costs is not counted. -/
theorem voorbeeld_2026 {s : Samenwoners}
    (hs : s = ouderMetHuisgenoot ∨ s = gehuwdeOuderMetHuisgenoot) :
    verandering regels2026 s voorbeeld = -14296.39137 ∧
      veranderingBelasting regels2026 s voorbeeld = -1461.39137 ∧
      veranderingZorgtoeslag regels2026 s voorbeeld = -3064 ∧
      veranderingKindgebondenBudget regels2026 s voorbeeld = -4601 ∧
      veranderingHuurtoeslag regels2026 voorbeeld = -5170 := by
  rcases hs with rfl | rfl <;> decide +kernel

/-- In 2027 living together costs a parent on € 30.000 with two children under 12 and a rent of
€ 750 a month, and another adult on € 25.000 without a rented home, € 14.168,32 if they are married
or have a notarial cohabitation contract, because then they are toeslagpartners (Awir art. 3):
€ 1.168,32 more tax and premiums, and less zorgtoeslag (€ 3.378), kindgebonden budget (€ 4.667) and
huurtoeslag (€ 4.955). The parent has the IACK when they live apart, the other adult when they live
together.
A made-up household, a whole year, wages only, no savings, no paid childcare. What they save by
sharing rent and living costs is not counted. -/
theorem voorbeeld_2027_gehuwd_of_contract {s : Samenwoners}
    (hs : s = gehuwdeOuderMetHuisgenoot ∨
      s = { ouderMetHuisgenoot with notarieelContract := true }) :
    verandering regels2027 s voorbeeld = -14168.31599 ∧
      veranderingBelasting regels2027 s voorbeeld = -1168.31599 ∧
      veranderingZorgtoeslag regels2027 s voorbeeld = -3378 ∧
      veranderingKindgebondenBudget regels2027 s voorbeeld = -4667 ∧
      veranderingHuurtoeslag regels2027 voorbeeld = -4955 := by
  rcases hs with rfl | rfl <;> decide +kernel

/-- In 2027 the same two lose € 6.123,32 by living together if they are not married and have no
notarial contract, child, pension or home together. The children of one of them no longer make them
toeslagpartners (Stb. 2026, 326), so the zorgtoeslag and the kindgebonden budget stay as they were.
They are still partners for the income tax, so the IACK moves from the parent to the other adult:
€ 1.168,32 more tax and premiums. The huurtoeslag falls by € 4.955, because it counts the income of
everyone in the home (Awir art. 7 lid 2).
A made-up household (`voorbeeld`), a whole year, wages only, no savings, no paid childcare. What
they save by sharing rent and living costs is not counted. -/
theorem voorbeeld_2027_ongehuwd :
    verandering regels2027 ouderMetHuisgenoot voorbeeld = -6123.31599 ∧
      veranderingBelasting regels2027 ouderMetHuisgenoot voorbeeld = -1168.31599 ∧
      veranderingZorgtoeslag regels2027 ouderMetHuisgenoot voorbeeld = 0 ∧
      veranderingKindgebondenBudget regels2027 ouderMetHuisgenoot voorbeeld = 0 ∧
      veranderingHuurtoeslag regels2027 voorbeeld = -4955 := by
  decide +kernel

/-- Who pays the extra tax in `voorbeeld`: the parent. Apart, the parent on € 30.000 has the IACK
and owes nothing in 2026 and in 2027. Together the IACK is for the one who earns least (Wet IB
art. 8.14a lid 1 c), so the parent owes € 2.245,87 in 2026 and € 2.129,41 in 2027. The other adult,
on € 25.000, owes € 784,48 in 2026 and € 961,09 in 2027 when they live apart, and nothing with the
IACK. The part of the IACK that is more than his tax is lost (art. 8.8).
A made-up household, a whole year, wages only, no savings. It is the same for every couple who are
partners for the income tax, married or not. -/
theorem voorbeeld_belasting_per_persoon :
    (aangifte (alleen 2 750) 30000).iackRecht = true ∧
      (aangifte (huishoudenSamen 2 750 25000) 30000).iackRecht = false ∧
      (aangiftePartner (huishoudenSamen 2 750 25000) 30000).iackRecht = true ∧
      -- 2026: the parent, then the other adult, alone and together
      verschuldigd jaar2026 (aangifte (alleen 2 750) 30000) = 0 ∧
      verschuldigd jaar2026 (aangifte (huishoudenSamen 2 750 25000) 30000) = 2245.86822 ∧
      verschuldigd jaar2026 (aangifte (alleen 0 0) 25000) = 784.47685 ∧
      verschuldigd jaar2026 (aangiftePartner (huishoudenSamen 2 750 25000) 30000) = 0 ∧
      -- 2027
      verschuldigd jaar2027 (aangifte (alleen 2 750) 30000) = 0 ∧
      verschuldigd jaar2027 (aangifte (huishoudenSamen 2 750 25000) 30000) = 2129.40685 ∧
      verschuldigd jaar2027 (aangifte (alleen 0 0) 25000) = 961.09086 ∧
      verschuldigd jaar2027 (aangiftePartner (huishoudenSamen 2 750 25000) 30000) = 0 := by
  decide +kernel

/-! ## Results: any two wages, without rent -/

/-- Two people who in 2027 are partners for the income tax but not for the toeslagen lose at most
the maximum IACK of € 2.927 a year by living together, whatever they earn and however many children
under 12 the first has. The zorgtoeslag and the kindgebonden budget stay the same. If the parent
earns less than the other adult, the parent keeps the IACK and nothing changes; otherwise the IACK
goes to the other adult. With € 40.000 for the parent and no wage for the other adult the loss is
exactly € 2.927.
A whole year, wages only, no savings, no rent, no paid childcare; shared living costs are not
counted (Wet IB art. 1.2, 8.14a; Awir art. 3; Stb. 2026, 326). -/
theorem alleen_fiscale_partners_verliezen_hoogstens_de_iack {s : Samenwoners}
    (hf : fiscalePartners s = true) (ht : toeslagpartners2027 s = false) (kinderen : ℕ)
    (loonA loonB : Euro) :
    veranderingZorgtoeslag regels2027 s ⟨kinderen, loonA, loonB, 0, 0⟩ = 0 ∧
      veranderingKindgebondenBudget regels2027 s ⟨kinderen, loonA, loonB, 0, 0⟩ = 0 ∧
      -2927 ≤ verandering regels2027 s ⟨kinderen, loonA, loonB, 0, 0⟩ ∧
      (loonA < loonB → verandering regels2027 s ⟨kinderen, loonA, loonB, 0, 0⟩ = 0) ∧
      (0 < kinderen → verandering regels2027 s ⟨kinderen, 40000, 0, 0, 0⟩ = -2927) := by
  have hz : ∀ a b, veranderingZorgtoeslag regels2027 s ⟨kinderen, a, b, 0, 0⟩ = 0 := by
    intro a b
    simp [veranderingZorgtoeslag, zorgtoeslagSamen, ht]
  have hk : ∀ a b, veranderingKindgebondenBudget regels2027 s ⟨kinderen, a, b, 0, 0⟩ = 0 := by
    intro a b
    simp [veranderingKindgebondenBudget, kindgebondenBudgetSamen, ht]
  have hv : ∀ a b, verandering regels2027 s ⟨kinderen, a, b, 0, 0⟩
      = if 0 < kinderen ∧ b ≤ a then iackVoordeel regels2027 b - iackVoordeel regels2027 a
        else 0 := by
    intro a b
    rw [verandering_per_regel, hz, hk, veranderingBelasting_partners (.inr rfl) hf,
      veranderingHuurtoeslag, huurtoeslagSamen, huurtoeslag_nihil (.inr rfl) _ rfl,
      huurtoeslag_nihil (.inr rfl) _ rfl, huurtoeslag_nihil (.inr rfl) _ rfl,
      show tk 0 = 0 by decide +kernel]
    simp
  refine ⟨hz _ _, hk _ _, ?_, fun h => ?_, fun h => ?_⟩
  · rw [hv]
    split_ifs
    · linarith [(iackVoordeel_2027 loonB).1, (iackVoordeel_2027 loonA).2]
    · norm_num
  · rw [hv, ite_eq_right (fun h' => absurd h'.2 (not_le.mpr h))]
  · rw [hv, ite_eq_left ⟨h, by norm_num⟩]
    decide +kernel

/-- Two toeslagpartners never gain by living together, in 2026 or in 2027: for every pair of wages
of nil or more and any number of children under 12 of the first, tax and toeslagen together leave
them the same as apart, or less. In 2026 a parent with a child under 18 and exactly one other adult
at the address are toeslagpartners, a few exceptions aside. In 2027 the two are married, or share a
contract, child, pension or home.
A whole year, wages only, no savings, no rent, no paid childcare; shared living costs are not
counted (Awir art. 3, 7 and 14; Wzt art. 2; Wkb art. 2; Wet IB art. 8.14a). -/
theorem toeslagpartners_winnen_nooit {r : Jaarregels} (hr : r = regels2026 ∨ r = regels2027)
    {s : Samenwoners} (hs : r.toeslagpartners s = true) (kinderen : ℕ) {loonA loonB : Euro}
    (hA : 0 ≤ loonA) (hB : 0 ≤ loonB) :
    verandering r s ⟨kinderen, loonA, loonB, 0, 0⟩ ≤ 0 := by
  rw [verandering_partners hr (ook_fiscaal hr hs) hs]
  have hz := zorg_samen_le hr hA hB
  have hk := kgb_samen_le hr kinderen loonA hB
  split_ifs with h
  · obtain ⟨hn, hba⟩ := h
    rcases le_or_gt loonA 60000 with h6 | h6
    · have h1 := iackVoordeel_bijna_monotoon hr hB hba
      have h2 := (iackVoordeel_grenzen hr loonB).1
      have h3 := (iackVoordeel_grenzen hr loonA).2
      rcases hr with rfl | rfl
      · rcases toeslagen_verlies26 hn hA h6 hB rfl with ⟨-, h4⟩ | ⟨h4, h5, h7⟩
        · linarith [h4 hba]
        · linarith [h2 h5.le, h3 h4.le]
      · rcases toeslagen_verlies27 hn hA h6 hB rfl with ⟨-, h4⟩ | ⟨h4, h5, h7⟩
        · linarith [h4 hba]
        · linarith [h2 h5.le, h3 (by linarith)]
    · linarith [iackVoordeel_hoog hr (x := loonB) (by linarith : 39337 < loonA)]
  · linarith

/-- A single parent with a wage of at most € 60.000 who starts to live with a toeslagpartner loses
at least € 3.552 a year in 2026 and € 3.641 in 2027, counting both adults and whatever the partner
earns. It holds for any number of children under 12, after rounding of the awards. The bound is
within € 1 of the best one (`ouder_verliest_minstens_scherp`). Apart the parent has the IACK,
together the one who earns least. The parent loses the increase of the kindgebonden budget for a
single parent, € 3.416 or € 3.505 (Wkb art. 2 lid 6).
A whole year, wages only, no savings, no rent, no paid childcare; shared living costs are not
counted. -/
theorem ouder_verliest_minstens {s : Samenwoners} {kinderen : ℕ} (hk : 0 < kinderen)
    {loonA loonB : Euro} (hA : 0 ≤ loonA) (hA' : loonA ≤ 60000) (hB : 0 ≤ loonB) :
    (toeslagpartners2026 s = true →
        verandering regels2026 s ⟨kinderen, loonA, loonB, 0, 0⟩ ≤ -3552) ∧
      (toeslagpartners2027 s = true →
        verandering regels2027 s ⟨kinderen, loonA, loonB, 0, 0⟩ ≤ -3641) := by
  constructor
  · intro hs
    have hr : regels2026 = regels2026 ∨ regels2026 = regels2027 := .inl rfl
    rw [verandering_partners hr (ook_fiscaal hr hs) hs]
    have h1 := iackVoordeel_bijna_monotoon hr (x := loonB) (y := loonA) hB
    have h2 := (iackVoordeel_grenzen hr loonB).1
    have h3 := (iackVoordeel_grenzen hr loonA).2
    rcases toeslagen_verlies26 hk hA hA' hB rfl with ⟨h0, h4⟩ | ⟨h4, h5, h7⟩
    · split_ifs with h
      · linarith [h4 h.2, h1 h.2]
      · linarith
    · rw [ite_eq_left ⟨hk, by linarith⟩]
      linarith [h2 h5.le, h3 h4.le]
  · intro hs
    have hr : regels2027 = regels2026 ∨ regels2027 = regels2027 := .inr rfl
    rw [verandering_partners hr (ook_fiscaal hr hs) hs]
    have h1 := iackVoordeel_bijna_monotoon hr (x := loonB) (y := loonA) hB
    have h2 := (iackVoordeel_grenzen hr loonB).1
    have h3 := (iackVoordeel_grenzen hr loonA).2
    rcases toeslagen_verlies27 hk hA hA' hB rfl with ⟨h0, h4⟩ | ⟨h4, h5, h7⟩
    · split_ifs with h
      · linarith [h4 h.2, h1 h.2]
      · linarith
    · rw [ite_eq_left ⟨hk, by linarith⟩]
      linarith [h2 h5.le, h3 (by linarith)]

/-- The bounds of `ouder_verliest_minstens` are within € 1 of the best possible: a parent on
€ 12.500 with one child under 12 who marries and lives with someone on € 15.000 loses € 3.553 in
2026 and € 3.642 in 2027, counting both: the increase for a single parent (€ 3.416 or € 3.505) and
€ 137 of zorgtoeslag. The parent keeps the IACK. Same conditions, made-up household. -/
theorem ouder_verliest_minstens_scherp :
    verandering regels2026 gehuwdeOuderMetHuisgenoot ⟨1, 12500, 15000, 0, 0⟩ = -3553 ∧
      verandering regels2027 gehuwdeOuderMetHuisgenoot ⟨1, 12500, 15000, 0, 0⟩ = -3642 := by
  decide +kernel

/-- With rent, two toeslagpartners can gain, so `toeslagpartners_winnen_nooit` needs its condition.
A made-up single renter without children, with a wage of € 40.000 and a rent of € 750 a month, who
marries and lives with someone without any income, has € 2.489 a year more in 2026 and € 2.508 in
2027: € 2.627 and € 2.646 more huurtoeslag, because a home with two persons has a higher income
threshold (Wht art. 17), and € 138 less zorgtoeslag in both years. Without children there is no
IACK. A whole year, wages only, no savings; the living costs of the second person are not
counted. -/
theorem met_huur_kan_een_paar_winnen {s : Samenwoners}
    (hs : s = { tweeHuisgenoten with gehuwd := true }) :
    verandering regels2026 s ⟨0, 40000, 0, 750, 0⟩ = 2489 ∧
      veranderingHuurtoeslag regels2026 ⟨0, 40000, 0, 750, 0⟩ = 2627 ∧
      veranderingZorgtoeslag regels2026 s ⟨0, 40000, 0, 750, 0⟩ = -138 ∧
      verandering regels2027 s ⟨0, 40000, 0, 750, 0⟩ = 2508 ∧
      veranderingHuurtoeslag regels2027 ⟨0, 40000, 0, 750, 0⟩ = 2646 ∧
      veranderingZorgtoeslag regels2027 s ⟨0, 40000, 0, 750, 0⟩ = -138 := by
  subst hs
  decide +kernel

/-! ## Results: toeslagpartners or not -/

/-- Being toeslagpartners never gives two people who live together more zorgtoeslag or more
kindgebonden budget than not being them, in 2026 and in 2027: for every pair of wages of nil or more
and any number of young children of the first, after rounding, without savings.
The government says so in general terms, «in veruit de meeste gevallen» (Kamerstukken II, 36 932,
nr. 3). Savings can turn it around: `spaargeld_keert_het_om`. -/
theorem toeslagpartners_krijgen_nooit_meer {r : Jaarregels}
    (hr : r = regels2026 ∨ r = regels2027) {s t : Samenwoners}
    (hs : r.toeslagpartners s = true) (ht : r.toeslagpartners t = false) (kinderen : ℕ)
    {loonA loonB : Euro} (hA : 0 ≤ loonA) (hB : 0 ≤ loonB) :
    zorgtoeslagSamen r s loonA loonB ≤ zorgtoeslagSamen r t loonA loonB ∧
      kindgebondenBudgetSamen r s kinderen loonA loonB
        ≤ kindgebondenBudgetSamen r t kinderen loonA loonB := by
  have ht' : ¬ r.toeslagpartners t = true := by simp [ht]
  rw [zorgtoeslagSamen, zorgtoeslagSamen, kindgebondenBudgetSamen, kindgebondenBudgetSamen,
    ite_eq_left hs, ite_eq_left hs, ite_eq_right ht', ite_eq_right ht']
  exact ⟨by exact_mod_cast zorg_samen_le hr hA hB,
    by exact_mod_cast kgb_samen_le hr kinderen loonA hB⟩

/-- With savings, being toeslagpartners can give more. A made-up pair without children, all of 2027:
one has a wage of € 10.000 and € 130.000 in the bank on 1 January, the other a wage of € 15.000 and
no savings. With a notarial contract they are partners: the € 130.000 is under their joint limit of
€ 158.748 and they get € 3.241 of zorgtoeslag. Without it the first is over the limit of € 119.122
for one person and gets nothing, and the other gets € 1.689 (Wzt art. 3 lid 1). -/
theorem spaargeld_keert_het_om :
    Awir.tegemoetkoming (zorgtoeslagVoorAfronding
        { partner := some 15000, spaargeld := 130000 } 10000 regels2027) = 3241 ∧
      Awir.tegemoetkoming (zorgtoeslagVoorAfronding { spaargeld := 130000 } 10000 regels2027)
        = 0 ∧
      Awir.tegemoetkoming (zorgtoeslagVoorAfronding {} 15000 regels2027) = 1689 := by
  decide +kernel

/-! ## Results: partner or medebewoner in the huurtoeslag -/

/-- For the huurtoeslag it makes no difference whether the second adult is a partner or a
medebewoner: with the same income in the same months, and without savings, the award for the year is
the same, whatever the rents, the other persons in the home and the months together.
The income of a medebewoner counts as that of a partner does, and he counts as a person (Awir
art. 7 lid 1 and 2, Wht art. 2, 7 lid 1). The government says the same of couples who stop being
toeslagpartners in 2027 (Kamerstukken II, 36 932, nr. 7). -/
theorem huurtoeslag_partner_of_medebewoner (p : Huurtoeslag.Parameters)
    (hp : 0 ≤ p.awir.vermogensgrens) (hp' : 0 ≤ p.awir.vermogensgrensPartners)
    (inkomenA inkomenB : Euro) (rekenhuur : ℕ → Euro) (samenInMaand : ℕ → Bool)
    (anderen : ℕ → ℕ) :
    Huurtoeslag.huurtoeslag p
        { toetsingsinkomen := inkomenA, toetsingsinkomenPartner := inkomenB,
          partnerInMaand := samenInMaand }
        { rekenhuur := rekenhuur, aantalMedebewoners := anderen }
      = Huurtoeslag.huurtoeslag p
        { toetsingsinkomen := inkomenA,
          inkomenMedebewoners := fun m => if samenInMaand m then inkomenB else 0 }
        { rekenhuur := rekenhuur,
          aantalMedebewoners := fun m => (if samenInMaand m then 1 else 0) + anderen m } := by
  have h1 : ∀ h : Awir.Huishouden, h.rendementsgrondslag = 0 → h.rendementsgrondslagPartner = 0 →
      Awir.vermogenstoets p.awir h = true := by
    intro h e e'
    simp only [Awir.vermogenstoets, Awir.binnenVermogensgrens, e, e', add_zero]
    split_ifs <;> simpa
  simp only [Huurtoeslag.huurtoeslag, h1, Awir.vermogenstoetsMedebewoners, List.all_nil,
    Bool.and_self, ↓reduceIte]
  congr 3
  funext m
  simp only [Huurtoeslag.bedragInMaand, Huurtoeslag.aantalPersonen, Awir.inkomenMetMedebewoners,
    Awir.gezamenlijkInkomen]
  rcases Bool.eq_false_or_eq_true (samenInMaand m) with hm | hm
  · simp [hm, show 1 + (1 + anderen m) = 2 + anderen m by omega]
  · simp [hm]

/-- `huurtoeslagSamen`, which this project uses for partners and for others alike, is the award of
the huurtoeslag rules month by month with the second adult as a medebewoner for the whole year
(2026 and 2027, no savings). -/
theorem huurtoeslagSamen_als_medebewoner {r : Jaarregels} (hr : r = regels2026 ∨ r = regels2027)
    (kinderen : ℕ) (huur loonA loonB : Euro) :
    huurtoeslagSamen r kinderen huur loonA loonB
      = Huurtoeslag.huurtoeslag r.huurtoeslag
        { toetsingsinkomen := loonA, inkomenMedebewoners := fun _ => loonB }
        { rekenhuur := fun _ => huur, aantalMedebewoners := fun _ => 1 + kinderen } := by
  have hw : Awir.vermogenstoets r.huurtoeslag.awir
      (awirHuishouden (huishoudenSamen kinderen huur loonB) loonA r) = true := by
    rcases hr with rfl | rfl
    · exact (Toeslagen.vermogenstoetsen (huishoudenSamen kinderen huur loonB) rfl loonA).2.2
    · exact (Loon2027.vermogenstoetsen (huishoudenSamen kinderen huur loonB) rfl loonA).2.2
  have hp : 0 ≤ r.huurtoeslag.awir.vermogensgrens := by
    rcases hr with rfl | rfl <;>
      norm_num [Huurtoeslag.p2026, Huurtoeslag.p2027, Awir.p2026, Awir.p2027]
  have hn : NlTax.Toeslagen.aantalPersonen (huishoudenSamen kinderen huur loonB)
      = 1 + 0 + (1 + kinderen) := by
    simp only [NlTax.Toeslagen.aantalPersonen, huishoudenSamen, Option.isSome_some, ↓reduceIte]
    omega
  rw [huurtoeslagSamen, huurtoeslagVoorAfronding, ite_eq_left hw,
    toetsingsinkomen_lonen hr _ rfl, hn]
  have hg : Awir.vermogenstoets r.huurtoeslag.awir
      { toetsingsinkomen := loonA, inkomenMedebewoners := fun _ => loonB } = true := by
    simp [Awir.vermogenstoets, Awir.binnenVermogensgrens, Awir.partnerHeleJaar, Awir.maanden, hp]
  simp only [Huurtoeslag.huurtoeslag, hg, Awir.vermogenstoetsMedebewoners, List.all_nil,
    Bool.and_self, ↓reduceIte, Awir.maanden, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Huurtoeslag.bedragInMaand, Huurtoeslag.aantalPersonen,
    Awir.inkomenMetMedebewoners, Awir.gezamenlijkInkomen, Bool.false_eq_true, add_zero,
    huishoudenSamen, Option.getD_some]
  congr 1
  ring

/-! ## Results: two adults without children -/

/-- Two adults without children, who share an address but no contract, pension or home and are not
married, are partners for no rule. So when they start to live together only the huurtoeslag changes,
in 2026 and in 2027, whatever they earn and whatever rent each of them paid. Wages only, no
savings, whole year (Awir art. 3, Wet IB art. 1.2). -/
theorem zonder_contract_alleen_huurtoeslag {r : Jaarregels}
    (hr : r = regels2026 ∨ r = regels2027) (loonA loonB huurA huurB : Euro) :
    veranderingBelasting r tweeHuisgenoten ⟨0, loonA, loonB, huurA, huurB⟩ = 0 ∧
      veranderingZorgtoeslag r tweeHuisgenoten ⟨0, loonA, loonB, huurA, huurB⟩ = 0 ∧
      veranderingKindgebondenBudget r tweeHuisgenoten ⟨0, loonA, loonB, huurA, huurB⟩ = 0 ∧
      verandering r tweeHuisgenoten ⟨0, loonA, loonB, huurA, huurB⟩
        = veranderingHuurtoeslag r ⟨0, loonA, loonB, huurA, huurB⟩ := by
  generalize (⟨0, loonA, loonB, huurA, huurB⟩ : Verhuizing) = v
  have hf : fiscalePartners tweeHuisgenoten = false := by decide +kernel
  have ht : r.toeslagpartners tweeHuisgenoten = false := by
    rcases hr with rfl | rfl <;> decide +kernel
  have h1 := veranderingBelasting_geen_partners r hf v
  have h2 : veranderingZorgtoeslag r tweeHuisgenoten v = 0 := by
    simp [veranderingZorgtoeslag, zorgtoeslagSamen, ht]
  have h3 : veranderingKindgebondenBudget r tweeHuisgenoten v = 0 := by
    simp [veranderingKindgebondenBudget, kindgebondenBudgetSamen, ht]
  exact ⟨h1, h2, h3, by rw [verandering_per_regel, h1, h2, h3]; push_cast; ring⟩

/-- A notarial cohabitation contract or a marriage costs two adults without children zorgtoeslag. A
made-up pair with wages of € 30.000 and € 25.000, where the first rents the home for € 750 a month
and the second had no rented home: living together takes € 3.373 of huurtoeslag a year in 2026 and
€ 3.354 in 2027. As partners they lose € 3.064 and € 3.378 of zorgtoeslag on top of that, € 6.437
and € 6.732 in all. Their tax stays the same: without children there is no IACK.
Whole year, wages only, no savings; shared rent and living costs are not counted. -/
theorem contract_of_huwelijk_kost_zorgtoeslag {s : Samenwoners}
    (hs : s = tweeHuisgenotenMetContract ∨ s = { tweeHuisgenoten with gehuwd := true }) :
    verandering regels2026 tweeHuisgenoten ⟨0, 30000, 25000, 750, 0⟩ = -3373 ∧
      verandering regels2026 s ⟨0, 30000, 25000, 750, 0⟩ = -6437 ∧
      veranderingZorgtoeslag regels2026 s ⟨0, 30000, 25000, 750, 0⟩ = -3064 ∧
      verandering regels2027 tweeHuisgenoten ⟨0, 30000, 25000, 750, 0⟩ = -3354 ∧
      verandering regels2027 s ⟨0, 30000, 25000, 750, 0⟩ = -6732 ∧
      veranderingZorgtoeslag regels2027 s ⟨0, 30000, 25000, 750, 0⟩ = -3378 := by
  rcases hs with rfl | rfl <;> decide +kernel

end NlTax.Theorems.Samenwonen
