import NlTax.Box1.Verliezen
import NlTax.Theorems.MarginaleDruk
import NlTax.Theorems.Tarief

/-!
# Theorems: box 1 losses (afdeling 3.13 Wet IB 2001)

Results about `NlTax.Box1.Verliezen` with the 2026 terms (`p2026`: three years back, nine years
forward). Where tax is computed, the taxpayer is an employee under the AOW age with only a wage
(`werknemerMetVerlies`), in the whole assessment `NlTax.Inkomstenbelasting.verschuldigd`.

In this file
1. When a loss can be used: gone after the ninth year, the earliest year first, carry-back before
   carry-forward even into a year without tax, the persoonsgebonden aftrek before a loss in its
   last year, and every euro of loss used once.
2. What a loss saves: nothing through the credits. So one euro of loss saves less than one euro less
   wage at middle incomes and more at low wages, never over 49,50 cents, and nothing once the levy
   is below the credits.
3. Set-off can cost money, because kolom III is rounded down: less than € 0,523, for everyone born
   in 1946 or later.
4. The loss year itself: the loss lowers the verzamelinkomen, so the credits rise; and what the
   open question on its belastbaar inkomen (negative or nil) changes.

Left out
* Partners: a loss is personal and the module has no partner rules, so there are no partner results.
* The tax effect of carrying a 2026 loss back to 2023 and 2024 or forward to 2027: those tables are
  not in the project. The carry-back example uses 2025 only.
* What `NlTax.Box1.Verliezen` leaves out: te conserveren inkomen, eight years back, death, losses
  of a former bv, non-residents, procedure.
* The minimum arbeidskorting from the wage tax (art. 8.11 lid 2, second sentence), which can change
  the results for wages up to € 45.592.
* Section 3 for people born before 1946: their table drops by up to € 0,963 (`Tarief`).
* Rounding. The law orders none. Rounding the table tax down to whole euros, as the
  Belastingdienst's forms allow, hides the rises of section 3
  (`Tarief.whole_euro_tax_2026_monotone`).

Open legal questions
* The belastbaar inkomen of a loss year, negative or nil (`belastbaarInkomen`):
  `open_vraag_negatief_of_nihil` shows it changes only the correction of art. 2.10 lid 2, and only
  when the grondslagverminderende posten are more than € 78.426. That rests on the model's nil tax
  and premium for an income of nil or less.

Findings (claims that are false, each proved false below)
* "Setting off a loss never raises what is due": false. Set-off is compulsory, and one euro of old
  loss against a wage of € 38.884 raises what is due by € 0,1474 (`verrekening_kan_geld_kosten`).
  `belastingvoordeel_grenzen` in the module holds only when the levy falls.
* "One euro of old loss saves as much as one euro less wage": false in both directions
  (`verlies_minder_waard_dan_loonsverlaging`, `verlies_meer_waard_dan_loonsverlaging`).
* "A box 1 loss leaves the verzamelinkomen alone": true for the set-off, false for the loss year
  itself (`verlies_verhoogt_korting_in_verliesjaar`).
-/

namespace NlTax.Theorems.Verliezen

open NlTax NlTax.Box1.Verliezen NlTax.Inkomstenbelasting

local notation "T" => Box1.belastingWerkEnWoning Box1.tarief2026
local notation "AHK" => Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026
local notation "AK" => Heffingskortingen.arbeidskorting Heffingskortingen.p2026

/-! ## The taxpayer -/

/-- An employee under the AOW age with only a wage `x`, and losses of other years set off against it
for an amount `v` (art. 3.1 lid 1). The law sets off no more than the wage
(`verrekend_is_minimum`). -/
@[modelkeuze "invoer: werknemer onder de AOW-leeftijd met alleen loon en te verrekenen verliezen"]
def werknemerMetVerlies (x v : Euro) : Aangifte :=
  { MarginaleDruk.werknemer x with teVerrekenenVerliezen := v }

/-! ## Helpers -/

/-- What this employee owes: table tax plus 27,65% premium on the wage after the losses, minus the
credits on the wage before the losses, floored at nil (art. 2.7, 2.10, 2.18 a, 8.8). -/
lemma verschuldigd_werknemerMetVerlies (x v : Euro) :
    verschuldigd jaar2026 (werknemerMetVerlies x v) =
      max 0 (T (x - v) + pct 27.65 * min (max 0 (x - v)) 38883 - (AHK x + AK x)) := by
  have hn : (0 : ℚ) ≤ Box1.jaar2026.tarief.percentageTariefsaanpassing := by
    norm_num [Box1.jaar2026, Box1.tarief2026, pct]
  rw [verschuldigd, Heffingskortingen.verschuldigd_eq]
  simp [werknemerMetVerlies, MarginaleDruk.werknemer, MarginaleDruk.eenvoudigeAangifte,
    gecombineerdeInkomensheffing, heffingBox1, belastingSparenEnBeleggen, persoon, verzamelinkomen,
    inkomenWerkEnWoning, belastbaarInkomenWerkEnWoning, persoonsgebondenAftrekBox1,
    saldoEigenWoning, grondslagverminderendePosten, aftrekbareKostenEigenWoning,
    belastbaarInkomenSparenEnBeleggen, voordeelSparenEnBeleggen,
    inkomenAanmerkelijkBelangNaAftrek_of_zero, Box3.belastbaarInkomenSparenEnBeleggen,
    Box3.inkomenVoorPersoonsgebondenAftrek, Box3.belastingBox3, Box1.gecombineerdeHeffingBox1,
    Box1.somGrondslagverminderendePosten, Box1.belastingBox1, Box1.tariefsaanpassing, Box1.tabel,
    jaar2026, verminderdTotNihil, voorZoverMeerDan, MarginaleDruk.box3_voordeel_other_assets]
  rw [min_eq_right (mul_nonneg hn (le_max_left _ _)), add_zero, MarginaleDruk.premium_eq,
    MarginaleDruk.credits_under_aow_age]
  simp only [aowPositie, MarginaleDruk.premium_rate_under_aow_age]
  rfl

/-- The credits are nil or more. -/
lemma kortingen_nonneg (x : Euro) : 0 ≤ AHK x + AK x := by
  have h1 : 0 ≤ AHK x := by
    unfold Heffingskortingen.algemeneHeffingskorting verminderdTotNihil; exact le_max_left _ _
  have h2 : 0 ≤ AK x := by
    unfold Heffingskortingen.arbeidskorting verminderdTotNihil; exact le_max_left _ _
  linarith

/-- The credits are at most € 3.115 plus € 5.685. -/
lemma kortingen_le (x : Euro) : AHK x + AK x ≤ 8800 := by
  linarith [MarginaleDruk.ahk_le x, MarginaleDruk.arbeidskorting_le x]

/-- Tax plus premium in the second bracket: € 13.900,1495 at its start, then 37,56%. -/
lemma heffing_tweede_schijf {y : Euro} (h0 : 38883 < y) (h1 : y ≤ 78426) :
    T y + pct 27.65 * min (max 0 y) 38883 = 13900.1495 + pct 37.56 * (y - 38883) := by
  rw [MarginaleDruk.tariff_second_row h0 h1, max_eq_right (by linarith), min_eq_right h0.le]
  norm_num [pct]; ring

/-- Tax plus premium above € 78.426: € 28.752,1495 at its start, then 49,50%. -/
lemma heffing_derde_schijf {y : Euro} (h0 : 78426 < y) :
    T y + pct 27.65 * min (max 0 y) 38883 = 28752.1495 + pct 49.50 * (y - 78426) := by
  rw [MarginaleDruk.tariff_third_row h0, max_eq_right (by linarith), min_eq_right (by linarith)]
  norm_num [pct]; ring

/-- Tax plus premium in the first bracket: 35,75%. -/
lemma heffing_eerste_schijf {y : Euro} (h0 : 0 ≤ y) (h1 : y ≤ 38883) :
    T y + pct 27.65 * min (max 0 y) 38883 = pct 35.75 * y := by
  rw [MarginaleDruk.tariff_first_row h0 h1, max_eq_right h0, min_eq_left h1]
  norm_num [pct]; ring

/-- The part of a loss that is left after a year that could take `h` more. -/
lemma rest_na_jaar {x g h : Euro} (hh : 0 ≤ h) :
    voorZoverMeerDan x g - min (voorZoverMeerDan x g) h = voorZoverMeerDan x (g + h) := by
  unfold voorZoverMeerDan
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- Flooring two amounts at nil does not make their difference larger than `d ≥ 0`. -/
lemma max_nul_verschil_le {A B K d : ℚ} (h : A - B ≤ d) (hd : 0 ≤ d) :
    max 0 (A - K) - max 0 (B - K) ≤ d := by
  simp only [max_def]
  split_ifs <;> linarith

/-- A list splits into the part a test keeps and the part it drops. -/
lemma som_filter_split (f : Jaarbedrag → Bool) (l : List Jaarbedrag) :
    som l = som (l.filter f) + som (l.filter fun v => !f v) := by
  induction l with
  | nil => simp [som]
  | cons v l ih =>
    rw [som_cons, ih]
    by_cases h : f v
    · rw [List.filter_cons_of_pos h, List.filter_cons_of_neg (by simp [h]), som_cons]; ring
    · rw [List.filter_cons_of_neg h, List.filter_cons_of_pos (by simp [h]), som_cons]; ring

/-! ## 1. When a loss can be used -/

/-- An unused loss can still be set off in full against income of the ninth year after it, and not
at all against income of the tenth: postponing income by one year can cost the whole loss
(art. 3.150 lid 1). -/
theorem verlies_verdampt_na_negen_jaar (L : ℕ) {v x : Euro} (hx : 0 ≤ x) :
    (verrekenJaar p2026 ⟨L + 8, [], [⟨L, v⟩]⟩ x).verrekend = min x v ∧
      (verrekenJaar p2026 ⟨L + 9, [], [⟨L, v⟩]⟩ x).verrekend = 0 := by
  have h1 : binnenTermijn p2026 L (L + 8 + 1) := by simp only [binnenTermijn, p2026]; omega
  have h2 : ¬ binnenTermijn p2026 L (L + 9 + 1) := by simp only [binnenTermijn, p2026]; omega
  simp only [verrekenJaar, hx, ↓reduceIte, Jaarverrekening.verrekend,
    Verliesstand.bruikbareVerliezen, List.filter_cons, List.filter_nil, decide_eq_true h1,
    decide_eq_false h2, Bool.false_eq_true, verrekendPerJaar, som]
  simp

/-- A 2026 loss goes to 2023 first, then to 2024, then to 2025, whatever the rate of each year, and
never to 2022. So 2025 gets only what 2023 and 2024 could not take, and only what is left after 2025
is carried forward (art. 3.150 lid 1 and 5; GHARL:2017:3301, r.o. 4.4). -/
theorem vroegste_jaar_eerst {z a b c verlies : Euro} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hl : 0 < verlies) :
    let r := verrekenJaar p2026
      ⟨2025, [⟨2022, z⟩, ⟨2023, a⟩, ⟨2024, b⟩, ⟨2025, c⟩], []⟩ (-verlies)
    r.achterwaarts = [⟨2023, min verlies a⟩, ⟨2024, min (voorZoverMeerDan verlies a) b⟩,
        ⟨2025, min (voorZoverMeerDan verlies (a + b)) c⟩] ∧
      r.stand.verliezen = [⟨2026, voorZoverMeerDan verlies (a + b + c)⟩] := by
  have hn : ¬ 0 ≤ -verlies := by linarith
  have hv : verliesUitWerkEnWoning (-verlies) = verlies := by
    rw [verliesUitWerkEnWoning, neg_neg, max_eq_right hl.le]
  have e1 := rest_na_jaar (x := verlies) (g := 0) ha
  rw [zero_add, show voorZoverMeerDan verlies 0 = verlies by
    rw [voorZoverMeerDan, sub_zero, max_eq_right hl.le]] at e1
  have e2 := rest_na_jaar (x := verlies) (g := a) hb
  have e3 := rest_na_jaar (x := verlies) (g := a + b) hc
  have hf : Verliesstand.bereikbareInkomens p2026
      ⟨2025, [⟨2022, z⟩, ⟨2023, a⟩, ⟨2024, b⟩, ⟨2025, c⟩], []⟩
      = [⟨2023, a⟩, ⟨2024, b⟩, ⟨2025, c⟩] := by
    simp [Verliesstand.bereikbareInkomens, binnenTermijn, p2026]
  intro r
  simp only [r, verrekenJaar, hn, ↓reduceIte, hv, hf, verrekendPerJaar, e1, e2,
    Verliesstand.bruikbareVerliezen, List.filter_nil, List.nil_append, som_cons, som_nil]
  refine ⟨trivial, ?_⟩
  congr 2
  linarith

/-- A 2026 loss of € 10.000 goes back to a 2025 wage of € 10.000, on which no tax was due after the
credits: it saves nothing, and nothing of it is left for later years. Without that wage the whole
loss would be carried forward (art. 3.150 lid 1 and 5, 8.8; 2025 figures). -/
theorem terug_naar_jaar_zonder_belasting :
    let met := verrekenJaar p2026 ⟨2025, [⟨2025, 10000⟩], []⟩ (-10000)
    let zonder := verrekenJaar p2026 ⟨2025, [⟨2025, 0⟩], []⟩ (-10000)
    som met.achterwaarts = 10000 ∧ som met.stand.verliezen = 0 ∧
      verschuldigd jaar2025 (werknemerMetVerlies 10000 0) = 0 ∧
      verschuldigd jaar2025 (werknemerMetVerlies 10000 (som met.achterwaarts)) = 0 ∧
      som zonder.stand.verliezen = 10000 := by
  decide +kernel

/-- The persoonsgebonden aftrek goes before an old loss, even in the last year of that loss: of a
2017 loss `v`, only what fits in the 2026 income after the aftrek is used, and the rest is gone in
2027 (art. 3.1, 3.150 lid 1, 6.2 lid 1). The aftrek itself has no such term: what box 1 cannot
take goes to box 3, box 2 and later years (art. 6.1 lid 1 b, 6.2 lid 2 and 3; not part of the
claim). -/
theorem aftrek_voor_verlies_in_laatste_jaar {x a v : Euro} (hx : 0 ≤ x) (y : Euro) :
    let inkomen := inkomenWerkEnWoning jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, persoonsgebondenAftrek := a }
    let r := verrekenJaar p2026 ⟨2025, [], [⟨2017, v⟩]⟩ inkomen
    r.verrekend = min (voorZoverMeerDan x a) v ∧
      (verrekenJaar p2026 r.stand y).verrekend = 0 := by
  have hi : inkomenWerkEnWoning jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, persoonsgebondenAftrek := a }
      = voorZoverMeerDan x a := by
    simp only [inkomenWerkEnWoning, saldoEigenWoning, persoonsgebondenAftrekBox1, add_zero,
      max_eq_right hx, voorZoverMeerDan]
    simp only [min_def, max_def]
    split_ifs <;> linarith
  have h0 : 0 ≤ voorZoverMeerDan x a := le_max_left _ _
  have h1 : binnenTermijn p2026 2017 2026 := by decide
  have h2 : ¬ binnenTermijn p2026 2017 (2025 + 1 + 1) := by decide
  intro inkomen r
  have hr : r = verrekenJaar p2026 ⟨2025, [], [⟨2017, v⟩]⟩ (voorZoverMeerDan x a) := by
    simp only [r, inkomen, hi]
  rw [hr]
  simp only [verrekenJaar, h0, ↓reduceIte, Jaarverrekening.verrekend,
    Verliesstand.bruikbareVerliezen, List.filter_cons, List.filter_nil, decide_eq_true h1,
    decide_eq_false h2, Bool.false_eq_true, verrekendPerJaar, restantPerJaar]
  refine ⟨by simp [som], ?_⟩
  split_ifs <;> simp [som]

/-- The losses balance in every year: what was open plus this year's loss equals what is set off
against this year, carried back, still open after the year, and expired this year. With amounts of
nil or more, no loss is used twice or lost in any other way (art. 3.148, 3.150). -/
theorem verlies_eenmaal_gebruikt (p : Parameters) (s : Verliesstand) (inkomen : Euro) :
    som s.verliezen + verliesUitWerkEnWoning inkomen =
      (verrekenJaar p s inkomen).verrekend + som (verrekenJaar p s inkomen).achterwaarts
        + som (verrekenJaar p s inkomen).stand.verliezen
        + som (s.verliezen.filter fun v => !decide (binnenTermijn p v.jaar (s.jaar + 1))) := by
  rw [som_filter_split (fun v => decide (binnenTermijn p v.jaar (s.jaar + 1))) s.verliezen]
  unfold verrekenJaar
  split_ifs with h
  · simp only [Jaarverrekening.verrekend, som_restantPerJaar, som_nil,
      verliesUitWerkEnWoning, max_eq_left (neg_nonpos.mpr h), Verliesstand.bruikbareVerliezen]
    ring
  · simp only [Jaarverrekening.verrekend, som_append, som_cons, som_nil,
      Verliesstand.bruikbareVerliezen]
    ring

/-! ## 2. What a loss saves -/

/-- Setting off losses never changes the credits: everything the credits depend on, such as the
verzamelinkomen and the arbeidsinkomen, stays as it was before the set-off (art. 2.18 a, 8.10 to
8.19). Only the maximum of art. 8.8 can still cut them. -/
theorem verrekening_raakt_kortingen_niet (j : Jaar) (a : Aangifte) (v : Euro) :
    persoon j { a with teVerrekenenVerliezen := v } = persoon j a := rfl

/-- For an employee whose wage is at most ≈ € 78.423,09 and still € 45.592 or more after the loss,
one euro of old loss saves 37,56 cents, while one euro less wage would save 50,468 cents: the loss
does not lower the verzamelinkomen or the arbeidsinkomen, so the algemene heffingskorting and the
arbeidskorting do not rise (art. 2.10 lid 1, 2.18 a, 8.10, 8.11). -/
theorem verlies_minder_waard_dan_loonsverlaging {x v : Euro} (hv : 0 ≤ v) (h0 : 45592 ≤ x - v)
    (h1 : x ≤ 250875464 / 3199) :
    verschuldigd jaar2026 (werknemerMetVerlies x 0)
        - verschuldigd jaar2026 (werknemerMetVerlies x v) = pct 37.56 * v ∧
      verschuldigd jaar2026 (werknemerMetVerlies x 0)
        - verschuldigd jaar2026 (werknemerMetVerlies (x - v) 0)
        = (pct 37.56 + pct 6.398 + pct 6.51) * v := by
  have hx : 45592 ≤ x := by linarith
  have h2 : x ≤ 78426 := by linarith
  have h3 : x ≤ 86530392 / 651 := by linarith
  have kx : AHK x + AK x
      = 8800 - pct 6.398 * (x - 29736) - pct 6.51 * (x - 45592) := by
    rw [MarginaleDruk.ahk_phase_out (by linarith) h1, MarginaleDruk.arbeidskorting_phase_out hx h3]
    ring
  have ky : AHK (x - v) + AK (x - v)
      = 8800 - pct 6.398 * (x - v - 29736) - pct 6.51 * (x - v - 45592) := by
    rw [MarginaleDruk.ahk_phase_out (by linarith) (by linarith),
      MarginaleDruk.arbeidskorting_phase_out h0 (by linarith)]
    ring
  have lx := heffing_tweede_schijf (y := x) (by linarith) h2
  have ly := heffing_tweede_schijf (y := x - v) (by linarith) (by linarith)
  have kk := kortingen_le x
  have kl := kortingen_le (x - v)
  simp only [verschuldigd_werknemerMetVerlies, sub_zero]
  have p1 : 0 ≤ pct 37.56 * (x - 38883) := mul_nonneg (by norm_num [pct]) (by linarith)
  have p2 : 0 ≤ pct 37.56 * (x - v - 38883) := mul_nonneg (by norm_num [pct]) (by linarith)
  rw [lx, ly, max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  constructor
  · ring
  · rw [kx, ky]; ring

/-- Between about € 11.965 and € 25.845 of wage it is the other way round: as long as tax stays due,
one euro of old loss saves 35,75 cents, while one euro less wage saves only 4,741 cents, because
the arbeidskorting falls with the wage but not with the loss. With a wage of € 20.000, a loss of
€ 1.000 saves € 357,50 and a pay cut of € 1.000 € 47,41 (art. 2.10 lid 1, 8.11 lid 2).
Model: without the minimum arbeidskorting from the wage tax (art. 8.11 lid 2, second sentence). -/
theorem verlies_meer_waard_dan_loonsverlaging {x v : Euro} (hv : 0 ≤ v)
    (h0 : 24900000 / 2081 ≤ x - v) (h1 : x ≤ 801422685 / 31009)
    (h2 : AHK x + AK x ≤ pct 35.75 * (x - v)) :
    verschuldigd jaar2026 (werknemerMetVerlies x 0)
        - verschuldigd jaar2026 (werknemerMetVerlies x v) = pct 35.75 * v ∧
      verschuldigd jaar2026 (werknemerMetVerlies x 0)
        - verschuldigd jaar2026 (werknemerMetVerlies (x - v) 0)
        = (pct 35.75 - pct 31.009) * v := by
  have kx : AHK x + AK x = 4111 + pct 31.009 * (x - 11965) := by
    rw [MarginaleDruk.ahk_full (by linarith),
      MarginaleDruk.arbeidskorting_b_build_up (by linarith) h1]
    ring
  have ky : AHK (x - v) + AK (x - v) = 4111 + pct 31.009 * (x - v - 11965) := by
    rw [MarginaleDruk.ahk_full (by linarith),
      MarginaleDruk.arbeidskorting_b_build_up h0 (by linarith)]
    ring
  have p0 : 0 ≤ pct 35.75 * v := mul_nonneg (by norm_num [pct]) hv
  have p1 : 0 ≤ pct 35.75 * (x - v) - (AHK (x - v) + AK (x - v)) := by
    rw [ky]; simp only [pct]; linarith
  simp only [verschuldigd_werknemerMetVerlies, sub_zero]
  rw [heffing_eerste_schijf (y := x) (by linarith) (by linarith),
    heffing_eerste_schijf (y := x - v) (by linarith) (by linarith),
    max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right p1]
  constructor
  · ring
  · rw [kx, ky]; ring

/-- An old loss never saves an employee more than 49,50 cents per euro, the top rate of the table;
when the wage after the loss is above € 78.426 that is exactly what it saves. A pay cut can save up
to 56,01 cents per euro
(`MarginaleDruk.employee_max_marginal_rate_is_56_01`) (art. 2.10 lid 1, 3.150). -/
theorem verlies_hoogstens_49_50 {x v : Euro} (hv : 0 ≤ v) :
    verschuldigd jaar2026 (werknemerMetVerlies x 0)
        - verschuldigd jaar2026 (werknemerMetVerlies x v) ≤ pct 49.50 * v ∧
      (78426 < x - v → verschuldigd jaar2026 (werknemerMetVerlies x 0)
        - verschuldigd jaar2026 (werknemerMetVerlies x v) = pct 49.50 * v) := by
  have hd : 0 ≤ pct 49.50 * v := mul_nonneg (by norm_num [pct]) hv
  have hs : T x + pct 27.65 * min (max 0 x) 38883
      - (T (x - v) + pct 27.65 * min (max 0 (x - v)) 38883) ≤ pct 49.50 * v := by
    have hl : ∀ a b : Euro, a ≤ b → b ≤ 78426 →
        T b + pct 27.65 * min (max 0 b) 38883 - (T a + pct 27.65 * min (max 0 a) 38883)
          ≤ pct 49.50 * (b - a) := by
      intro a b hab hb
      have := MarginaleDruk.tax_and_premium_slope_le_low (pct 27.65) le_rfl hab hb
      simp only [pct] at this ⊢
      linarith
    have hh : ∀ a b : Euro, 78426 ≤ a → a ≤ b →
        T b + pct 27.65 * min (max 0 b) 38883 - (T a + pct 27.65 * min (max 0 a) 38883)
          ≤ pct 49.50 * (b - a) :=
      fun a b ha hab => MarginaleDruk.tax_and_premium_slope_le_high (pct 27.65) ha hab
    have hxv : x - v ≤ x := by linarith
    rcases le_total x 78426 with h | h
    · have := hl (x - v) x hxv h; linarith
    rcases le_total 78426 (x - v) with h2 | h2
    · have := hh (x - v) x h2 hxv; linarith
    · have e1 := hl (x - v) 78426 h2 le_rfl
      have e2 := hh 78426 x le_rfl h
      simp only [pct] at e1 e2 ⊢
      linarith
  simp only [verschuldigd_werknemerMetVerlies, sub_zero]
  refine ⟨max_nul_verschil_le hs hd, fun h => ?_⟩
  · have kk := kortingen_le x
    have p1 : 0 ≤ pct 49.50 * (x - 78426) := mul_nonneg (by norm_num [pct]) (by linarith)
    have p2 : 0 ≤ pct 49.50 * (x - v - 78426) := mul_nonneg (by norm_num [pct]) (by linarith)
    rw [heffing_derde_schijf (y := x) (by linarith), heffing_derde_schijf h,
      max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

/-- Once the losses bring the levy of 35,75% on the remaining income below the credits, nothing is
due, so more loss saves nothing (art. 8.8). The loss is still used up: set-off takes the smaller of
the income and the losses (`verrekend_is_minimum`; GHARL:2017:3301, r.o. 4.6). -/
theorem verlies_zonder_voordeel_onder_kortingen {x v : Euro}
    (h : pct 35.75 * (x - v) ≤ AHK x + AK x) :
    verschuldigd jaar2026 (werknemerMetVerlies x v) = 0 := by
  have hK := kortingen_nonneg x
  have hL := kortingen_le x
  rw [verschuldigd_werknemerMetVerlies]
  refine max_eq_left ?_
  rcases le_or_gt (x - v) 0 with h0 | h0
  · rw [MarginaleDruk.tariff_nonpositive h0, max_eq_left h0, min_eq_left (by norm_num)]
    linarith
  · have h1 : x - v ≤ 38883 := by
      simp only [pct] at h
      linarith
    rw [heffing_eerste_schijf h0.le h1]
    linarith

/-- An employee with a wage of € 40.000 owes nothing once the old losses are 313.283.411/17.875
(≈ € 17.526,34) or more. Larger losses are still used, up to € 40.000, so about € 22.473,66 can be
used up for nothing (art. 3.150, 8.8; 2026 figures). Model: without the minimum arbeidskorting
from the wage tax (art. 8.11 lid 2, second sentence); a higher one would lower the threshold. -/
theorem verlies_bruikbaar_deel_40000 {v : Euro} (hv : 0 ≤ v) :
    verschuldigd jaar2026 (werknemerMetVerlies 40000 v) = 0 ↔ 313283411 / 17875 ≤ v := by
  have hK : AHK 40000 + AK 40000 = 401716589 / 50000 := by
    rw [MarginaleDruk.ahk_phase_out (by norm_num) (by norm_num),
      MarginaleDruk.arbeidskorting_c_build_up (by norm_num) (by norm_num)]
    norm_num [pct]
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    rw [verschuldigd_werknemerMetVerlies, hK, max_eq_left_iff] at h
    rcases le_or_gt (40000 - v) 38883 with h1 | h1
    · rw [heffing_eerste_schijf (by linarith) h1] at h
      simp only [pct] at h
      linarith
    · rw [heffing_tweede_schijf h1 (by linarith)] at h
      have : 0 ≤ pct 37.56 * (40000 - v - 38883) :=
        mul_nonneg (by norm_num [pct]) (by linarith)
      linarith
  · intro h
    apply verlies_zonder_voordeel_onder_kortingen
    rw [hK]
    simp only [pct]
    linarith

/-! ## 3. Set-off can cost money -/

/-- An employee with a wage of € 38.884 and one euro of old loss must set it off, and then pays
€ 0,1474 more: at € 38.883 the tax is higher than just above it, because kolom III is rounded down
(art. 2.10 lid 1, 3.150). Exact amounts, as the law orders no rounding; with the table tax rounded
down to whole euros the rise is gone. -/
theorem verrekening_kan_geld_kosten :
    let r := verrekenJaar p2026 ⟨2025, [], [⟨2024, 1⟩]⟩ 38884
    r.verrekend = 1 ∧
      verschuldigd jaar2026 (werknemerMetVerlies 38884 r.verrekend)
        - verschuldigd jaar2026 (werknemerMetVerlies 38884 0) = 0.1474 := by
  decide +kernel

/-- Losses that bring an employee's income from `x` down to exactly € 38.883 change what is due by
52,3 cents minus 37,56% of the loss. So a loss of less than about € 1,39 that does this costs
money, up to almost 52,3 cents (art. 2.10 lid 1, kolom III). -/
theorem kosten_verrekening_naar_38883 {x : Euro} (h0 : 38883 < x) (h1 : x ≤ 78426) :
    verschuldigd jaar2026 (werknemerMetVerlies x (x - 38883))
        - verschuldigd jaar2026 (werknemerMetVerlies x 0) = 0.523 - pct 37.56 * (x - 38883) := by
  have kk := kortingen_le x
  have p1 : 0 ≤ pct 37.56 * (x - 38883) := mul_nonneg (by norm_num [pct]) (by linarith)
  simp only [verschuldigd_werknemerMetVerlies, sub_zero, sub_sub_cancel]
  rw [heffing_tweede_schijf h0 h1, heffing_eerste_schijf (by norm_num) le_rfl,
    max_eq_right (by norm_num [pct]; linarith), max_eq_right (by linarith)]
  norm_num [pct]
  ring

/-- For everyone born in 1946 or later, whatever the other income, deductions and credits, setting
off more losses raises what is due by less than 52,3 cents (art. 2.10 lid 1, 2.18 a, 3.150,
8.8). -/
theorem verrekening_kost_minder_dan_0_523 (a : Aangifte) (hb : a.geborenVoor1946 = false)
    {v : Euro} (hv : 0 ≤ v) :
    verschuldigd jaar2026 { a with teVerrekenenVerliezen := a.teVerrekenenVerliezen + v }
      < verschuldigd jaar2026 a + 0.523 := by
  set a' : Aangifte := { a with teVerrekenenVerliezen := a.teVerrekenenVerliezen + v }
  -- Only the box 1 levy changes: the credits, box 2 and box 3 do not see the losses.
  have hp : persoon jaar2026 a' = persoon jaar2026 a := rfl
  have h2 : belastingAanmerkelijkBelang jaar2026 a' = belastingAanmerkelijkBelang jaar2026 a := rfl
  have h3 : belastingSparenEnBeleggen jaar2026 a' = belastingSparenEnBeleggen jaar2026 a := rfl
  have hx : belastbaarInkomenWerkEnWoning jaar2026 a'
      ≤ belastbaarInkomenWerkEnWoning jaar2026 a := by
    show inkomenWerkEnWoning jaar2026 a - (a.teVerrekenenVerliezen + v)
      ≤ inkomenWerkEnWoning jaar2026 a - a.teVerrekenenVerliezen
    linarith
  have hB : heffingBox1 jaar2026 a' < heffingBox1 jaar2026 a + 0.523 := by
    have h := Tarief.combined_2026_almost_monotone (aowPositie a.aow)
      (Box1.somGrondslagverminderendePosten (grondslagverminderendePosten jaar2026 a)) hx
    rw [← hb] at h
    exact h
  have hg : gecombineerdeInkomensheffing jaar2026 a'
      < gecombineerdeInkomensheffing jaar2026 a + 0.523 := by
    unfold gecombineerdeInkomensheffing
    linarith
  rw [verschuldigd, verschuldigd, Heffingskortingen.verschuldigd_eq,
    Heffingskortingen.verschuldigd_eq, hp]
  simp only [max_def]
  split_ifs <;> linarith

/-- The bound of `verrekening_kost_minder_dan_0_523` cannot be lower: for every amount below 52,3
cents, some employee with a loss no larger than the wage, which must then be set off in full,
pays more than that extra (art. 2.10 lid 1, kolom III, 3.150). -/
theorem kosten_verrekening_grens_scherp {c : Euro} (hc : c < 0.523) :
    ∃ x v : Euro, 0 < v ∧ v ≤ x ∧ c < verschuldigd jaar2026 (werknemerMetVerlies x v)
      - verschuldigd jaar2026 (werknemerMetVerlies x 0) := by
  rcases lt_or_ge c 0.1474 with h | h
  · refine ⟨38884, 1, by norm_num, by norm_num, ?_⟩
    have := kosten_verrekening_naar_38883 (x := 38884) (by norm_num) (by norm_num)
    rw [show (38884 : Euro) - 38883 = 1 by norm_num] at this
    rw [this]
    simp only [pct]
    linarith
  · refine ⟨38883 + (0.523 - c), 0.523 - c, by linarith, by linarith, ?_⟩
    have := kosten_verrekening_naar_38883 (x := 38883 + (0.523 - c)) (by linarith)
      (by linarith)
    rw [add_sub_cancel_left] at this
    rw [this]
    simp only [pct]
    linarith

/-! ## 4. The loss year itself -/

/-- A box 1 loss lowers the verzamelinkomen of its own year, so it can raise the credits that year,
and the whole loss is still there to set off in other years. With € 1.000.000 of investments in
box 3, a loss of € 20.000 saves € 1.279,60 at once (6,398% of it, through the algemene
heffingskorting), and the whole € 20.000 is still a loss to set off (art. 2.18 a, 3.148 lid 1,
8.10). The Belastingdienst's «Een box 1-verlies heeft daardoor bijvoorbeeld geen invloed op uw
toeslagen» ("Box 1: uitleg en tarieven") follows a sentence on the set-off, not on the loss year. -/
theorem verlies_verhoogt_korting_in_verliesjaar :
    let zonder : Aangifte :=
      { overigInkomenWerkEnWoning := 0, arbeidsinkomen := 0, vermogen := ⟨0, 1000000, 0⟩ }
    let met : Aangifte := { zonder with overigInkomenWerkEnWoning := -20000 }
    verliesUitWerkEnWoning (inkomenWerkEnWoning jaar2026 met) = 20000 ∧
      verzamelinkomen jaar2026 zonder - verzamelinkomen jaar2026 met = 20000 ∧
      verschuldigd jaar2026 zonder - verschuldigd jaar2026 met = 1279.6 := by
  decide +kernel

/-- Whether the belastbaar inkomen of a loss year is negative (the model) or nil changes only the
correction of art. 2.10 lid 2, and only when the grondslagverminderende posten `g` are more than
€ 78.426. The levy is then lower with the negative amount, by at most 11,94% of the loss: with a
loss of € 8.250 and € 110.000 of mortgage interest the correction is € 2.784,89, and € 3.769,94
with nil (art. 2.10 lid 2 and 3, 3.1 lid 1). It holds at any age and for both tables.
Model: table tax and premium are nil on an income of nil or less (the law is silent there). -/
theorem open_vraag_negatief_of_nihil (a : Box1.AowPositie) (b : Bool) {x g : Euro} (hx : x ≤ 0)
    (hg : 0 ≤ g) :
    let verschil := Box1.gecombineerdeHeffingBox1 Box1.jaar2026 a b 0 g
      - Box1.gecombineerdeHeffingBox1 Box1.jaar2026 a b x g
    verschil = pct 11.94 * (voorZoverMeerDan g 78426 - voorZoverMeerDan (x + g) 78426) ∧
      verschil ≤ pct 11.94 * (-x) ∧ (g ≤ 78426 → verschil = 0) := by
  have hT : ∀ y : Euro, y ≤ 0 →
      Box1.belastingWerkEnWoning (Box1.tabel Box1.jaar2026 b) y = 0 := fun y hy => by
    simp [Box1.belastingWerkEnWoning, hy]
  have hP : ∀ y : Euro, y ≤ 0 → Box1.premieVolksverzekeringen Box1.jaar2026 a b y = 0 := by
    intro y hy
    have h0 : 0 ≤ Box1.maximumPremieInkomen Box1.jaar2026 b := by
      cases b <;> norm_num [Box1.maximumPremieInkomen, Box1.jaar2026, Box1.tarief2026,
        Box1.tarief2026Voor1946]
    rw [Box1.premieVolksverzekeringen, Box1.premieInkomen, max_eq_left hy, min_eq_left h0,
      mul_zero]
  have hC : ∀ y : Euro, y ≤ 0 → Box1.tariefsaanpassing (Box1.tabel Box1.jaar2026 b) y g
      = pct 11.94 * voorZoverMeerDan (y + g) 78426 := by
    intro y hy
    have h1 : voorZoverMeerDan (y + g) 78426 ≤ g := max_le hg (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num [pct] : (0 : ℚ) ≤ pct 11.94)
    cases b <;> exact min_eq_left h2
  intro verschil
  have hv : verschil
      = pct 11.94 * (voorZoverMeerDan g 78426 - voorZoverMeerDan (x + g) 78426) := by
    simp only [verschil, Box1.gecombineerdeHeffingBox1, Box1.belastingBox1, hT x hx, hT 0 le_rfl,
      hP x hx, hP 0 le_rfl, hC x hx, hC 0 le_rfl, zero_add]
    ring
  refine ⟨hv, ?_, fun h => ?_⟩
  · rw [hv]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num [pct])
    unfold voorZoverMeerDan
    simp only [max_def]
    split_ifs <;> linarith
  · rw [hv, show voorZoverMeerDan g 78426 = 0 from max_eq_left (by linarith),
      show voorZoverMeerDan (x + g) 78426 = 0 from max_eq_left (by linarith), sub_zero, mul_zero]

end NlTax.Theorems.Verliezen
