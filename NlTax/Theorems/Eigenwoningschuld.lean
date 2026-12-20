import NlTax.Box1.EigenWoning

/-!
# Theorems: the home debt over the years (tax year 2026)

Results about the repayment schedules, the yearly test and the eigenwoningreserve of
`NlTax.Box1.EigenWoning`.

In this file
1. The repayment curve can be restarted at any moment without changing it (art. 3.119c).
2. So a rate change or a refinancing at the same rate changes nothing, except that extra repayment
   is then fixed (art. 3.119c lid 2, 3 and 6).
3. A sale followed by a period without a home does not lose the remaining months (art. 3.119d).
4. The cliff on 31 December: one euro too much debt, two years in a row, costs the whole deduction
   (art. 3.119e).
5. Every euro of a new debt gets exactly one schedule (art. 3.119c, 3.119d).
6. The eigenwoningreserve and its three-year limit (art. 3.119aa).
7. When costs count for the Hillen deduction (art. 3.123a lid 4), and the joint debt of partners
   (art. 3.119a lid 10).

Left out
* What `NlTax.Box1.EigenWoning` leaves out. For section 4 this matters: the law lets a debt that
  dropped out count again once it meets the conditions again. The model does not follow that.

Open legal questions: those of `NlTax.Box1.EigenWoning`. Section 6 rests on one of them, that a
decrease of the reserve uses the oldest part first.

All amounts are exact.
-/

namespace NlTax.Theorems.Eigenwoningschuld

open NlTax NlTax.EigenWoning

/-! ## Helpers -/

/-! ### The curve and the schedules -/

/-- The curve is proportional to the start amount. -/
lemma maximaleEigenwoningschuld_evenredig (k b0 i : ℚ) (n x : ℕ) :
    maximaleEigenwoningschuld (k * b0) i n x = k * maximaleEigenwoningschuld b0 i n x := by
  unfold maximaleEigenwoningschuld
  split_ifs <;> ring

/-- A debt on or above its curve counts for the curve, with the remaining months. -/
private lemma schulddeelOpToetsmoment_boven (s : Aflossingsschema) (x : ℕ) (schuld : Euro)
    (hs : s.maximaleSchuld x ≤ schuld) :
    schulddeelOpToetsmoment s x schuld = ⟨s.maximaleSchuld x, s.looptijd - x⟩ := by
  simp [schulddeelOpToetsmoment, eigenwoningschuldTotDeCurve, min_eq_right hs]

/-- A new debt against one old debt and no aflossingsstand, written out. -/
private lemma nieuweEigenwoningschuld_een_oude_schuld (c N : Euro) (m : ℕ) (i : ℚ) (v : Bool) :
    nieuweEigenwoningschuld [⟨c, m⟩] [] v N i =
      ([(⟨min (max 0 N) c, i, m⟩ : Aflossingsschema),
          ⟨N - min (max 0 N) c, i, maximaleLooptijd⟩].filter (fun s => s.startbedrag ≠ 0),
        if v then [(⟨c - min (max 0 N) c, m⟩ : Schulddeel)].filter (fun d => d.bedrag ≠ 0)
        else []) := by
  cases v <;> simp [nieuweEigenwoningschuld, kortsteLooptijdEerst, schuldToerekenen,
    schulddelenTotaal]

/-- A new debt against an aflossingsstand of one part and no old debt, written out. -/
private lemma nieuweEigenwoningschuld_een_stand (c N : Euro) (m : ℕ) (i : ℚ) (v : Bool) :
    nieuweEigenwoningschuld [] [⟨c, m⟩] v N i =
      ([(⟨min (max 0 N) c, i, m⟩ : Aflossingsschema),
          ⟨N - min (max 0 N) c, i, maximaleLooptijd⟩].filter (fun s => s.startbedrag ≠ 0),
        [(⟨c - min (max 0 N) c, m⟩ : Schulddeel)].filter (fun d => d.bedrag ≠ 0)) := by
  cases v <;> simp [nieuweEigenwoningschuld, kortsteLooptijdEerst, schuldToerekenen,
    schulddelenTotaal]

/-! ### The yearly test -/

/-- A year that starts on schedule counts in full: arrears found at its end only change later
years. -/
private lemma aftrekbareRentePerJaar_opSchema (t : Eindejaarstoets) (r : Euro)
    (rest : List (Eindejaarstoets × Euro)) :
    aftrekbareRentePerJaar .opSchema ((t, r) :: rest) =
      r :: aftrekbareRentePerJaar (aflossingstoetsEindeJaar .opSchema t).2 rest := by
  have h : (aflossingstoetsEindeJaar .opSchema t).1 = true := by
    by_cases hc : t.schuld ≤ t.maximaleSchuld <;> cases hv : t.vakerDanIncidenteel <;>
      simp [aflossingstoetsEindeJaar, hc, hv]
  simp [aftrekbareRentePerJaar, h]

/-- Once a debt has dropped out, the model counts no interest on it in any later year. -/
lemma aftrekbareRentePerJaar_geenEigenwoningschuld (l : List (Eindejaarstoets × Euro)) :
    aftrekbareRentePerJaar .geenEigenwoningschuld l = l.map (fun _ => 0) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [aftrekbareRentePerJaar, aflossingstoetsEindeJaar, ih]

private lemma opSchema_boven (D M : Euro) (h : M < D) :
    aflossingstoetsEindeJaar .opSchema { schuld := D, maximaleSchuld := M } =
      (true, .inhaaljaar) := by
  simp [aflossingstoetsEindeJaar, not_le.mpr h]

private lemma inhaaljaar_boven (D M : Euro) (h : M < D) :
    aflossingstoetsEindeJaar .inhaaljaar { schuld := D, maximaleSchuld := M } =
      (true, .geenEigenwoningschuld) := by
  simp [aflossingstoetsEindeJaar, not_le.mpr h]

private lemma inhaaljaar_ingehaald (D M : Euro) (h : D ≤ M) :
    aflossingstoetsEindeJaar .inhaaljaar { schuld := D, maximaleSchuld := M } =
      (true, .opSchema) := by
  simp [aflossingstoetsEindeJaar, h]

/-- Above the curve on two 31 Decembers in a row, by any amounts `ε₁` and `ε₂`, without an excuse:
the interest of those two years is deductible, and in the model none after that. The general form
of `een_euro_boven_curve_klif`. -/
lemma achterstand_twee_jaar_hele_schuld_weg (M₁ M₂ ε₁ ε₂ r₁ r₂ : Euro) (h₁ : 0 < ε₁)
    (h₂ : 0 < ε₂) (rest : List (Eindejaarstoets × Euro)) :
    aftrekbareRentePerJaar .opSchema
        (({ schuld := M₁ + ε₁, maximaleSchuld := M₁ }, r₁) ::
          ({ schuld := M₂ + ε₂, maximaleSchuld := M₂ }, r₂) :: rest) =
      r₁ :: r₂ :: rest.map (fun _ => 0) := by
  rw [aftrekbareRentePerJaar_opSchema, opSchema_boven _ _ (by linarith)]
  simp [aftrekbareRentePerJaar, inhaaljaar_boven _ _ (lt_add_of_pos_right M₂ h₂),
    aftrekbareRentePerJaar_geenEigenwoningschuld]

/-! ### Totals of lists -/

private lemma schulddelenTotaal_nonneg (ds : List Schulddeel) (h : ∀ d ∈ ds, 0 ≤ d.bedrag) :
    0 ≤ schulddelenTotaal ds :=
  List.sum_nonneg (by simpa [schulddelenTotaal] using h)

/-- Sorting the debt parts changes neither their total nor their signs. -/
private lemma kortsteLooptijdEerst_totaal (ds : List Schulddeel) :
    schulddelenTotaal (kortsteLooptijdEerst ds) = schulddelenTotaal ds :=
  ((List.perm_insertionSort _ ds).map _).sum_eq

private lemma kortsteLooptijdEerst_nonneg (ds : List Schulddeel) (h : ∀ d ∈ ds, 0 ≤ d.bedrag) :
    ∀ d ∈ kortsteLooptijdEerst ds, 0 ≤ d.bedrag :=
  fun d hd => h d ((List.perm_insertionSort _ ds).mem_iff.mp hd)

/-- The parts used and the parts left add up to the parts there were. -/
private lemma schuldToerekenen_som (ds : List Schulddeel) (b : Euro) :
    schulddelenTotaal (schuldToerekenen ds b).1 + schulddelenTotaal (schuldToerekenen ds b).2 =
      schulddelenTotaal ds := by
  induction ds generalizing b with
  | nil => simp [schuldToerekenen, schulddelenTotaal]
  | cons d ds ih =>
    have := ih (b - min (max 0 b) d.bedrag)
    simp only [schuldToerekenen, schulddelenTotaal, List.map_cons, List.sum_cons] at this ⊢
    linarith

/-- The parts used take the amount `b`, up to the total of the parts. -/
private lemma schuldToerekenen_gebruikt (ds : List Schulddeel) (b : Euro)
    (h : ∀ d ∈ ds, 0 ≤ d.bedrag) :
    schulddelenTotaal (schuldToerekenen ds b).1 = min (max 0 b) (schulddelenTotaal ds) := by
  induction ds generalizing b with
  | nil => simp [schuldToerekenen, schulddelenTotaal]
  | cons d ds ih =>
    have hd : 0 ≤ d.bedrag := h d (List.mem_cons_self ..)
    have hS := schulddelenTotaal_nonneg ds (fun e he => h e (List.mem_cons_of_mem _ he))
    have ih' := ih (b - min (max 0 b) d.bedrag) (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [schuldToerekenen, schulddelenTotaal, List.map_cons, List.sum_cons] at ih' hS ⊢
    rw [ih']
    simp only [min_def, max_def]
    split_ifs <;> linarith

/-- Dropping entries of 0 does not change a sum. -/
private lemma som_zonder_nullen {α : Type*} (f : α → ℚ) (l : List α) :
    ((l.filter (fun a => f a ≠ 0)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : f a = 0 <;> simp_all

/-- The positive layers together are at least the whole reserve, and not negative. -/
private lemma positieveLagen_ge (lagen : List Reservelaag) :
    reservelagenTotaal lagen ≤ (lagen.map (fun l => max 0 l.bedrag)).sum ∧
      0 ≤ (lagen.map (fun l => max 0 l.bedrag)).sum :=
  ⟨List.sum_le_sum fun _ _ => le_max_right _ _, List.sum_nonneg (by simp)⟩

/-- A decrease no larger than the positive layers lowers the total by exactly that amount. -/
private lemma reservelagenAfboeken_totaal (lagen : List Reservelaag) (a : Euro) (h0 : 0 ≤ a)
    (ha : a ≤ (lagen.map (fun l => max 0 l.bedrag)).sum) :
    reservelagenTotaal (reservelagenAfboeken lagen a) = reservelagenTotaal lagen - a := by
  induction lagen generalizing a with
  | nil => simp_all [reservelagenAfboeken, reservelagenTotaal, le_antisymm_iff]
  | cons l lagen ih =>
    simp only [List.map_cons, List.sum_cons] at ha
    have hS := (positieveLagen_ge lagen).2
    have := ih (a - min (max 0 a) (max 0 l.bedrag))
      (by rw [max_eq_right h0]; linarith [min_le_left a (max 0 l.bedrag)])
      (by rw [max_eq_right h0]; rcases min_cases a (max 0 l.bedrag) with h | h <;> linarith)
    simp only [reservelagenAfboeken, reservelagenTotaal, List.map_cons, List.sum_cons] at this ⊢
    linarith

/-! ## 1. Restarting the repayment curve (art. 3.119c lid 1 and 2) -/

/-- Restarting the repayment curve halfway, at the same rate and for the months that are left, gives
back the same curve.

For every rate `i` above −100%, start amount `b0`, `x < n` months passed and `y` more months:
`maximaleEigenwoningschuld (maximaleEigenwoningschuld b0 i n x) i (n − x) y =
maximaleEigenwoningschuld b0 i n (x + y)`. Art. 3.119c lid 2 and 3 restart the curve this way after
a rate change or a refinancing. -/
theorem maximaleEigenwoningschuld_samenstelling (b0 i : ℚ) (n x y : ℕ) (hi : -1 < i)
    (hx : x < n) :
    maximaleEigenwoningschuld (maximaleEigenwoningschuld b0 i n x) i (n - x) y =
      maximaleEigenwoningschuld b0 i n (x + y) := by
  simp only [maximaleEigenwoningschuld_meetkundig]
  have hq : 0 < 1 + i := by linarith
  obtain ⟨m, rfl⟩ : ∃ m, n = x + m := ⟨n - x, by omega⟩
  have hB := geom_sum_rate_pos i hi m (by omega)
  rw [Nat.add_sub_cancel_left, Finset.sum_range_add, Finset.sum_range_add]
  simp only [pow_add, ← Finset.mul_sum]
  have hA : 0 ≤ ∑ j ∈ Finset.range x, (1 + i) ^ j :=
    Finset.sum_nonneg (fun j _ => (pow_pos hq j).le)
  have hQ : 0 < (1 + i) ^ x := pow_pos hq x
  have hD : 0 < ∑ j ∈ Finset.range x, (1 + i) ^ j +
      (1 + i) ^ x * ∑ j ∈ Finset.range m, (1 + i) ^ j := by positivity
  field_simp
  ring

/-! ## 2. Rate change and refinancing (art. 3.119c lid 2, 3 and 6, art. 3.119e lid 5) -/

/-- A new fixed-rate period at the same rate leaves the repayment curve exactly where it was, if the
debt was on or above the curve at that moment.

For a schedule `s` with a rate above −100%, `x < s.looptijd` months passed and a debt
`schuld ≥ s.maximaleSchuld x`: the curve of `aflossingsschemaNaRentewijziging` after `y` more months
is `s.maximaleSchuld (x + y)` (art. 3.119c lid 2, with the cut of art. 3.119e lid 5). -/
theorem rentewijziging_zelfde_rente_zelfde_curve (s : Aflossingsschema) (x y : ℕ) (schuld : Euro)
    (hi : -1 < s.rentevoet) (hx : x < s.looptijd) (hs : s.maximaleSchuld x ≤ schuld) :
    (aflossingsschemaNaRentewijziging s x schuld s.rentevoet).maximaleSchuld y =
      s.maximaleSchuld (x + y) := by
  rw [aflossingsschemaNaRentewijziging, eigenwoningschuldTotDeCurve, min_eq_right hs]
  exact maximaleEigenwoningschuld_samenstelling _ _ _ _ _ hi hx

/-- Who has repaid more than required loses that lead when the rate is reset: from then on the
repayment curve starts from the lower debt and stays lower in the same proportion.

For a debt `schuld ≤ c`, where `c = s.maximaleSchuld x` is the curve and not 0, at an unchanged
rate: the new curve after `y` more months is `(schuld / c) × s.maximaleSchuld (x + y)` (art. 3.119c
lid 2 a: «de omvang van de schuld op het moment direct voorafgaand aan de wijziging»). -/
theorem rentewijziging_onder_curve_evenredig (s : Aflossingsschema) (x y : ℕ) (schuld : Euro)
    (hi : -1 < s.rentevoet) (hx : x < s.looptijd) (hs : schuld ≤ s.maximaleSchuld x)
    (hc : s.maximaleSchuld x ≠ 0) :
    (aflossingsschemaNaRentewijziging s x schuld s.rentevoet).maximaleSchuld y =
      schuld / s.maximaleSchuld x * s.maximaleSchuld (x + y) := by
  have h : schuld = schuld / s.maximaleSchuld x * s.maximaleSchuld x := by field_simp
  rw [aflossingsschemaNaRentewijziging, eigenwoningschuldTotDeCurve, min_eq_left hs]
  show maximaleEigenwoningschuld schuld s.rentevoet (s.looptijd - x) y = _
  conv_lhs => rw [h]
  rw [maximaleEigenwoningschuld_evenredig]
  exact congrArg _ (maximaleEigenwoningschuld_samenstelling _ _ _ _ _ hi hx)

/-- Who refinances a home loan for the same amount or more keeps the old end date for the old
amount; only the extra part gets a fresh 30 years.

For one old debt of `c > 0` with `m` months left, no aflossingsstand and a new debt `N ≥ c` at rate
`i`: the schedules are `c` over `m` months (art. 3.119c lid 3) and, if `N > c`, `N − c` over 360
months (lid 6). No aflossingsstand is left. -/
theorem nieuweEigenwoningschuld_een_deel_hoger (c N : Euro) (m : ℕ) (i : ℚ) (v : Bool)
    (hc : 0 < c) (hN : c ≤ N) :
    nieuweEigenwoningschuld [⟨c, m⟩] [] v N i =
      ((⟨c, i, m⟩ : Aflossingsschema) ::
        (if N - c = 0 then [] else [(⟨N - c, i, maximaleLooptijd⟩ : Aflossingsschema)]), []) := by
  rw [nieuweEigenwoningschuld_een_oude_schuld, max_eq_right (hc.le.trans hN), min_eq_right hN]
  by_cases h : N - c = 0 <;> simp [h, hc.ne']

/-- Who refinances a home loan for a smaller amount keeps the old end date. After a move the rest of
the old debt stays available as aflossingsstand; without a move it is gone.

For one old debt of `c` with `m` months left, no aflossingsstand and a new debt `0 < N < c`: one
schedule of `N` over `m` months (art. 3.119c lid 3 a: «dan wel indien het bedrag van de nieuwe
schuld lager is, dit lagere bedrag»), and after a sale (`v`) an aflossingsstand of `c − N` with `m`
months (art. 3.119d lid 1). -/
theorem nieuweEigenwoningschuld_een_deel_lager (c N : Euro) (m : ℕ) (i : ℚ) (v : Bool)
    (hN0 : 0 < N) (hN : N < c) :
    nieuweEigenwoningschuld [⟨c, m⟩] [] v N i =
      ([⟨N, i, m⟩], if v then [⟨c - N, m⟩] else []) := by
  rw [nieuweEigenwoningschuld_een_oude_schuld, max_eq_right hN0.le, min_eq_left hN.le]
  simp [hN0.ne', (sub_pos.mpr hN).ne']

/-- Refinancing a home loan for the same amount at the same rate changes nothing: the new loan is
tested against the very curve the old one was on.

For a schedule `s` with a rate above −100%, `x < s.looptijd` months passed and a debt on or above
the curve `c = s.maximaleSchuld x > 0`: the old debt counts for `c` with `s.looptijd − x` months
left (art. 3.119c lid 7 d, art. 3.119e lid 5), a new debt of `c` gets exactly that schedule
(art. 3.119c lid 3), and its curve after `y` more months is `s.maximaleSchuld (x + y)`. -/
theorem oversluiten_zelfde_rente_zelfde_curve (s : Aflossingsschema) (x : ℕ) (schuld : Euro)
    (hi : -1 < s.rentevoet) (hx : x < s.looptijd) (hs : s.maximaleSchuld x ≤ schuld)
    (hc : 0 < s.maximaleSchuld x) :
    schulddeelOpToetsmoment s x schuld = ⟨s.maximaleSchuld x, s.looptijd - x⟩ ∧
    nieuweEigenwoningschuld [schulddeelOpToetsmoment s x schuld] [] false (s.maximaleSchuld x)
        s.rentevoet = ([⟨s.maximaleSchuld x, s.rentevoet, s.looptijd - x⟩], []) ∧
    ∀ y, (⟨s.maximaleSchuld x, s.rentevoet, s.looptijd - x⟩ : Aflossingsschema).maximaleSchuld y =
      s.maximaleSchuld (x + y) := by
  have hd := schulddeelOpToetsmoment_boven s x schuld hs
  refine ⟨hd, ?_, fun y => maximaleEigenwoningschuld_samenstelling _ _ _ _ _ hi hx⟩
  rw [hd, nieuweEigenwoningschuld_een_deel_hoger _ _ _ _ _ hc le_rfl]
  simp

/-! ## 3. Between two homes: the aflossingsstand (art. 3.119d) -/

/-- Splitting a home debt in two parts with the same rate and months changes nothing: the two curves
add up to the curve of the whole (art. 3.119c lid 1). So nothing is lost when a new debt takes over
only part of an aflossingsstand (art. 3.119d lid 3). -/
theorem maximaleEigenwoningschuld_optelbaar (a b i : ℚ) (n x : ℕ) :
    maximaleEigenwoningschuld a i n x + maximaleEigenwoningschuld b i n x =
      maximaleEigenwoningschuld (a + b) i n x := by
  unfold maximaleEigenwoningschuld
  split_ifs <;> ring

/-- Who sells a home and does not buy another keeps the old home debt and its remaining months as
aflossingsstand.

For an old debt of `c > 0` with `m` months left (art. 3.119d lid 1: «het bedrag en de stand van de
resterende looptijd in maanden (de aflossingsstand) behouden»). -/
theorem aflossingsstand_na_verkoop (c : Euro) (m : ℕ) (i : ℚ) (hc : 0 < c) :
    nieuweEigenwoningschuld [⟨c, m⟩] [] true 0 i = ([], [⟨c, m⟩]) := by
  rw [nieuweEigenwoningschuld_een_oude_schuld]
  simp [hc.le, hc.ne']

/-- Who later takes on at least as much home debt as the aflossingsstand continues the old term for
that amount, and gets a fresh 30 years only for the rest.

For an aflossingsstand of `c > 0` with `m` months and a new debt `N ≥ c`: `c` over `m` months
(art. 3.119d lid 2) and, if `N > c`, `N − c` over 360 months (art. 3.119c lid 6). The
aflossingsstand is then used up (art. 3.119d lid 3). -/
theorem aflossingsstand_hergebruik_geheel (c N : Euro) (m : ℕ) (i : ℚ) (v : Bool)
    (hc : 0 < c) (hN : c ≤ N) :
    nieuweEigenwoningschuld [] [⟨c, m⟩] v N i =
      ((⟨c, i, m⟩ : Aflossingsschema) ::
        (if N - c = 0 then [] else [(⟨N - c, i, maximaleLooptijd⟩ : Aflossingsschema)]), []) := by
  rw [nieuweEigenwoningschuld_een_stand, max_eq_right (hc.le.trans hN), min_eq_right hN]
  by_cases h : N - c = 0 <;> simp [h, hc.ne']

/-- Who later takes on less home debt than the aflossingsstand continues the old term, and the rest
of the aflossingsstand stays.

For an aflossingsstand of `c` with `m` months and a new debt `0 < N < c`: `N` over `m` months, and
`c − N` with `m` months is kept (art. 3.119d lid 3: «blijft de aflossingsstand behouden voor het
resterende bedrag»). -/
theorem aflossingsstand_hergebruik_gedeeltelijk (c N : Euro) (m : ℕ) (i : ℚ) (v : Bool)
    (hN0 : 0 < N) (hN : N < c) :
    nieuweEigenwoningschuld [] [⟨c, m⟩] v N i = ([⟨N, i, m⟩], [⟨c - N, m⟩]) := by
  rw [nieuweEigenwoningschuld_een_stand, max_eq_right hN0.le, min_eq_left hN.le]
  simp [hN0.ne', (sub_pos.mpr hN).ne']

/-- Sell your home, rent for as long as you like, and buy again with at least the same debt at the
same rate: the repayment curve continues exactly where it stopped at the sale.

For a schedule `s` with a rate above −100% and a sale after `x < s.looptijd` months with a debt on
or above the curve `c = s.maximaleSchuld x > 0`: without a new debt, `c` with `s.looptijd − x`
months is kept (art. 3.119d lid 1); a later debt `N ≥ c` at the rate of `s` gets that as its first
schedule and uses up the aflossingsstand (lid 2 and 3); and its curve after `y` months is
`s.maximaleSchuld (x + y)`. No date enters, because the months do not run on in between. -/
theorem aflossingsstand_blijft_behouden (s : Aflossingsschema) (x : ℕ) (schuld N : Euro) (i' : ℚ)
    (hi : -1 < s.rentevoet) (hx : x < s.looptijd) (hs : s.maximaleSchuld x ≤ schuld)
    (hc : 0 < s.maximaleSchuld x) (hN : s.maximaleSchuld x ≤ N) :
    nieuweEigenwoningschuld [schulddeelOpToetsmoment s x schuld] [] true 0 i' =
        ([], [⟨s.maximaleSchuld x, s.looptijd - x⟩]) ∧
    (nieuweEigenwoningschuld [] [⟨s.maximaleSchuld x, s.looptijd - x⟩] false N
        s.rentevoet).1.head? = some ⟨s.maximaleSchuld x, s.rentevoet, s.looptijd - x⟩ ∧
    (nieuweEigenwoningschuld [] [⟨s.maximaleSchuld x, s.looptijd - x⟩] false N
        s.rentevoet).2 = [] ∧
    ∀ y, (⟨s.maximaleSchuld x, s.rentevoet, s.looptijd - x⟩ : Aflossingsschema).maximaleSchuld y =
      s.maximaleSchuld (x + y) := by
  rw [schulddeelOpToetsmoment_boven s x schuld hs, aflossingsstand_na_verkoop _ _ _ hc,
    aflossingsstand_hergebruik_geheel _ _ _ _ _ hc hN]
  exact ⟨rfl, rfl, rfl, fun y => maximaleEigenwoningschuld_samenstelling _ _ _ _ _ hi hx⟩

/-! ## 4. The cliff on 31 December (art. 3.119e lid 1 to 4) -/

/-- One euro above the repayment curve on two 31 Decembers in a row, without an excuse, costs the
deduction of all interest on that home loan in the third year. Being exactly on the curve on the
second 31 December costs nothing.

For any curve amounts `M₁`, `M₂` and interest `r₁`, `r₂`, `r₃`, starting on schedule, and whatever
the facts `t₃` of the third year: debts `M₁ + 1` and `M₂ + 1` give deductible interest `r₁, r₂, 0`
(art. 3.119e lid 4); debts `M₁ + 1` and `M₂` give `r₁, r₂, r₃` (lid 1). Any other excess does the
same (`achterstand_twee_jaar_hele_schuld_weg`).

This is about loans under the rules since 2013. The model keeps the debt out from then on. By law it
can count again, as a new debt, from the moment it meets the conditions again (art. 3.119c lid 8).
-/
theorem een_euro_boven_curve_klif (M₁ M₂ r₁ r₂ r₃ : Euro) (t₃ : Eindejaarstoets)
    (rest : List (Eindejaarstoets × Euro)) :
    aftrekbareRentePerJaar .opSchema
        (({ schuld := M₁ + 1, maximaleSchuld := M₁ }, r₁) ::
          ({ schuld := M₂ + 1, maximaleSchuld := M₂ }, r₂) :: (t₃, r₃) :: rest) =
      r₁ :: r₂ :: 0 :: rest.map (fun _ => 0) ∧
    aftrekbareRentePerJaar .opSchema
        (({ schuld := M₁ + 1, maximaleSchuld := M₁ }, r₁) ::
          ({ schuld := M₂, maximaleSchuld := M₂ }, r₂) :: (t₃, r₃) :: rest) =
      r₁ :: r₂ :: r₃ :: aftrekbareRentePerJaar (aflossingstoetsEindeJaar .opSchema t₃).2 rest := by
  refine ⟨achterstand_twee_jaar_hele_schuld_weg _ _ _ _ _ _ one_pos one_pos _, ?_⟩
  rw [aftrekbareRentePerJaar_opSchema, opSchema_boven _ _ (by linarith), aftrekbareRentePerJaar,
    inhaaljaar_ingehaald _ _ le_rfl, aftrekbareRentePerJaar_opSchema]
  rfl

/-- When the home is sold, the rate changes or the loan is refinanced, one euro above the repayment
curve costs only the interest on that one euro.

For a curve amount `M > 0` and interest `r` on a debt of `M + 1` after that moment: `M` still counts
as eigenwoningschuld (art. 3.119e lid 5), and the deductible interest, split in proportion to the
debt (`renteEigenwoningschuld`), falls by `r / (M + 1)`. Compare `een_euro_boven_curve_klif`. -/
theorem achterstand_bij_verkoop_alleen_het_meerdere (M r : Euro) (hM : 0 < M) :
    eigenwoningschuldTotDeCurve (M + 1) M = M ∧
    r - renteEigenwoningschuld r (M + 1) (eigenwoningschuldTotDeCurve (M + 1) M) =
      r / (M + 1) := by
  have h : eigenwoningschuldTotDeCurve (M + 1) M = M := by simp [eigenwoningschuldTotDeCurve]
  have : M + 1 ≠ 0 := by linarith
  refine ⟨h, ?_⟩
  rw [h, renteEigenwoningschuld]
  field_simp
  ring

/-- Being behind on one 31 December costs nothing if you have caught up by the next one.

With the debt above the curve on the first 31 December and on or below it on the second, the
interest of both years and of the year after is deductible, whatever happens in that last year
(art. 3.119e lid 1). -/
theorem achterstand_een_jaar_ingehaald (M₁ M₂ ε D₂ r₁ r₂ r₃ : Euro) (t₃ : Eindejaarstoets)
    (hε : 0 < ε) (hD : D₂ ≤ M₂) (rest : List (Eindejaarstoets × Euro)) :
    (aftrekbareRentePerJaar .opSchema
        (({ schuld := M₁ + ε, maximaleSchuld := M₁ }, r₁) ::
          ({ schuld := D₂, maximaleSchuld := M₂ }, r₂) :: (t₃, r₃) :: rest)).take 3 =
      [r₁, r₂, r₃] := by
  rw [aftrekbareRentePerJaar_opSchema, opSchema_boven _ _ (by linarith), aftrekbareRentePerJaar,
    inhaaljaar_ingehaald _ _ hD, aftrekbareRentePerJaar_opSchema]
  rfl

/-- If the only loan on a home drops out because of that one euro, box 1 income in 2026 goes up by
the year's interest minus 71,867% of the eigenwoningforfait.

For interest `r₃` of at least the forfait: the home adds `forfait − r₃` to box 1 income while the
loan counts, and `forfait × (1 − 71,867%)` when it does not, because the Hillen deduction then
applies (art. 3.123a). For one main home without other costs, and interest paid in the year it
belongs to. The debt moves to box 3, which is left out here. -/
theorem een_euro_boven_curve_saldo_2026 (woz r₃ : Euro)
    (h : eigenwoningforfait p2026 woz ≤ r₃) :
    saldoEigenWoning p2026 woz r₃ = eigenwoningforfait p2026 woz - r₃ ∧
    saldoEigenWoning p2026 woz 0 = eigenwoningforfait p2026 woz * (1 - 71.867 / 100) ∧
    saldoEigenWoning p2026 woz 0 - saldoEigenWoning p2026 woz r₃ =
      r₃ - 71.867 / 100 * eigenwoningforfait p2026 woz := by
  have h1 := saldo_above_forfait_param p2026 woz r₃ h
  have h2 : saldoEigenWoning p2026 woz 0 = eigenwoningforfait p2026 woz * (1 - 71.867 / 100) := by
    rw [saldo_hillen_zone_param p2026 woz 0 (forfait_nonneg woz)]
    norm_num [p2026, pct]; ring
  exact ⟨h1, h2, by rw [h1, h2]; ring⟩

/-! ## 5. A new debt is covered exactly once (art. 3.119c lid 3, 5 and 6, art. 3.119d) -/

/-- Every euro of a new home debt gets exactly one repayment schedule, and an aflossingsstand
changes only by what the new debt uses and what a sale adds.

For a new debt `schuld ≥ 0`, old debts with total `V` and an aflossingsstand with total `S`, none of
them negative:
* the start amounts of the new schedules add up to `schuld`;
* the new aflossingsstand is `S` minus what the new debt uses of it, which is the part above the old
  debts and at most `S`; after a sale the unused part of the old debts, `V − min(schuld, V)`, is
  added.

Art. 3.119c lid 3, 5 and 6, art. 3.119d lid 1 to 3. -/
theorem nieuweEigenwoningschuld_som (voorgaand : List Schulddeel) (stand : Aflossingsstand)
    (v : Bool) (schuld : Euro) (i : ℚ) (h0 : 0 ≤ schuld) (hv : ∀ d ∈ voorgaand, 0 ≤ d.bedrag)
    (hs : ∀ d ∈ stand, 0 ≤ d.bedrag) :
    ((nieuweEigenwoningschuld voorgaand stand v schuld i).1.map Aflossingsschema.startbedrag).sum =
      schuld ∧
    schulddelenTotaal (nieuweEigenwoningschuld voorgaand stand v schuld i).2 =
      schulddelenTotaal stand -
        min (schuld - min schuld (schulddelenTotaal voorgaand)) (schulddelenTotaal stand) +
        (if v then schulddelenTotaal voorgaand - min schuld (schulddelenTotaal voorgaand)
          else 0) := by
  -- what the new debt uses of the old debts, and what is left of them
  have gv := schuldToerekenen_gebruikt _ schuld (kortsteLooptijdEerst_nonneg voorgaand hv)
  rw [kortsteLooptijdEerst_totaal, max_eq_right h0] at gv
  have rv := schuldToerekenen_som (kortsteLooptijdEerst voorgaand) schuld
  rw [kortsteLooptijdEerst_totaal, gv] at rv
  -- the same for the aflossingsstand, with the part of the new debt above the old debts
  have hverh : 0 ≤ schuld - min schuld (schulddelenTotaal voorgaand) :=
    sub_nonneg.mpr (min_le_left _ _)
  have gs := schuldToerekenen_gebruikt _ (schuld - min schuld (schulddelenTotaal voorgaand))
    (kortsteLooptijdEerst_nonneg stand hs)
  rw [kortsteLooptijdEerst_totaal, max_eq_right hverh] at gs
  have rs := schuldToerekenen_som (kortsteLooptijdEerst stand)
    (schuld - min schuld (schulddelenTotaal voorgaand))
  rw [kortsteLooptijdEerst_totaal, gs] at rs
  have hmap : ∀ l : List Schulddeel, ((l.map (fun d => (⟨d.bedrag, i, d.resterendeLooptijd⟩ :
      Aflossingsschema))).map Aflossingsschema.startbedrag).sum = schulddelenTotaal l := by
    intro l; simp [schulddelenTotaal, Function.comp_def]
  constructor
  · simp only [nieuweEigenwoningschuld, som_zonder_nullen, List.map_append, List.sum_append, hmap,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gv, gs]
    ring
  · simp only [nieuweEigenwoningschuld, gv]
    rw [schulddelenTotaal, som_zonder_nullen]
    cases v <;> simp [schulddelenTotaal] at rv rs ⊢ <;> linarith

/-! ## 6. The eigenwoningreserve (art. 3.119aa) -/

/-- Keeping the eigenwoningreserve by date of sale does not change its size: after any decrease the
parts add up to what the rule for the reserve as one number gives.

For any layers, losses included, and any decrease of art. 3.119aa lid 2. Which layer is used first
(a model choice) only decides what lapses later. -/
theorem reservelagenNeemtAf_totaal (lagen : List Reservelaag) (afname : Euro) :
    reservelagenTotaal (reservelagenNeemtAf lagen afname) =
      eigenwoningreserveNeemtAf (reservelagenTotaal lagen) afname := by
  obtain ⟨hP, hP0⟩ := positieveLagen_ge lagen
  rw [reservelagenNeemtAf, reservelagenAfboeken_totaal _ _ (by positivity)
    ((min_le_right _ _).trans (max_le hP0 hP))]
  simp only [eigenwoningreserveNeemtAf, verminderdTotNihil, min_def, max_def]
  split_ifs <;> linarith

/-- The gain on a home counts in full up to the day before the third anniversary of the sale, and
not at all from that day on.

For one gain `bedrag` added on date `d` and any date `p` (art. 3.119aa lid 3: «dat drie jaar geleden
is toegevoegd»). `volgnummer` writes a date as year-month-day, so 30000 more is three years later.
-/
theorem reservelaag_drie_jaar (d p : Kalenderdatum) (bedrag : Euro) :
    reservelagenTotaal (reservelagenNaVerval p (reservelagenNaVervreemding [] d bedrag)) =
      if p.volgnummer < d.volgnummer + 30000 then bedrag else 0 := by
  by_cases h : p.volgnummer < d.volgnummer + 30000 <;>
    simp [reservelagenNaVervreemding, reservelagenNaVerval, reservelagenTotaal, h]

/-- Buying a new home one day before the third anniversary of selling the old one, instead of on it,
lowers the loan with deductible interest by the whole gain on the old home.

For an old home sold on `d` with a gain `R > 0`, no home bought in between, and a new home bought on
`p` for `K ≥ R` with a loan of `K`: before the third anniversary `K − R` can count as
eigenwoningschuld, from that day on `K` (art. 3.119a lid 2 and 3, art. 3.119aa lid 3). -/
theorem reserve_verval_klif (d p : Kalenderdatum) (R K : Euro) (hR : 0 < R) (hK : R ≤ K) :
    let schuldOp := fun p : Kalenderdatum =>
      schuldInVerbandMetEigenWoning K K 0 0
        (reservelagenTotaal (reservelagenNaVerval p (reservelagenNaVervreemding [] d R))) 0
    (d.volgnummer ≤ p.volgnummer ∧ p.volgnummer < d.volgnummer + 30000 → schuldOp p = K - R) ∧
    (d.volgnummer + 30000 ≤ p.volgnummer → schuldOp p = K) := by
  have hK0 : 0 ≤ K := hR.le.trans hK
  refine ⟨fun ⟨_, h⟩ => ?_, fun h => ?_⟩
  · simp [reservelaag_drie_jaar, h, schuldInVerbandMetEigenWoning, verminderdTotNihil, hR.le, hK]
  · simp [reservelaag_drie_jaar, not_lt.mpr h, schuldInVerbandMetEigenWoning, verminderdTotNihil,
      hK0]

/-! ## 7. Costs by year (art. 3.123a lid 4) and the joint debt (art. 3.119a lid 10) -/

/-- Paying mortgage interest early or late does not change the Hillen deduction: the costs that
count for a year do not depend on when they were paid.

For any payment except a closing commission within the maximum of art. 3.120 lid 5, which counts in
the year it is paid (art. 3.123a lid 4). -/
theorem toerekening_onafhankelijk_van_betaaljaar (k : Kostenpost) (b : Bool)
    (h : k.afsluitprovisieBinnenMaximum = false) :
    kostenToegerekendAanJaar { k with betaaldInJaar := b } = kostenToegerekendAanJaar k := by
  simp [kostenToegerekendAanJaar, h]

/-- The rule for a joint loan of partners fills the room the couple has, but never goes past it.

`E` and `P` are the eigenwoningschuld of the two partners before art. 3.119a lid 10, `N` the part of
the first one's share that fell out because of his own reserve, and `K` what they could have
together. Applied to the first partner, the couple ends with at most the larger of `K` and `E + P`.
-/
theorem gezamenlijkeSchuld_binnen_ruimte (E P N K : Euro) :
    eigenwoningschuldMetGezamenlijkeSchuld E N K (E + P) + P ≤ max K (E + P) := by
  have := min_le_right (max 0 N) (max 0 (K - (E + P)))
  simp only [eigenwoningschuldMetGezamenlijkeSchuld, voorZoverMeerDan]
  rcases max_cases K (E + P) with h | h <;> rcases max_cases 0 (K - (E + P)) with h2 | h2 <;>
    linarith

end NlTax.Theorems.Eigenwoningschuld
