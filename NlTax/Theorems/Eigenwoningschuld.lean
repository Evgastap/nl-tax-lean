import NlTax.Box1.EigenWoning

/-!
# Theorems: the eigenwoningschuld over the years (tax year 2026)

Statements about the definitions of `NlTax.Box1.EigenWoning` for art. 3.119a lid 2 c and 10,
3.119aa, 3.119c lid 2 to 6, 3.119d, 3.119e lid 1 to 5 and 3.123a lid 4:

1. The repayment formula composes: restarting the curve from its own value for the remaining months
   gives back the same curve, at every rate above −100%.
2. So a rate change or a refinancing at the same rate leaves the maximum debt unchanged when the
   debt is on or above its curve; below the curve, extra repayment is locked in.
3. The aflossingsstand: a sale without a new home keeps the amount and the remaining term, and a
   later new debt continues the old curve where it stopped.
4. The 31 December cliff of art. 3.119e: one euro above the curve two years running moves the whole
   debt out of box 1, while one euro above the curve at a sale moves only that euro.
5. A new debt gets exactly its own amount in schedules, and the aflossingsstand keeps its total.
6. The eigenwoningreserve in dated layers: same total as the one-number rule, and the three-year
   expiry cliff.
7. Allocated costs do not depend on when they were paid, and the joint-debt rule of art. 3.119a
   lid 10 stays within the couple's joint room.

All amounts are exact; nothing rounds.
-/

namespace NlTax.Theorems.Eigenwoningschuld

open NlTax NlTax.EigenWoning

/-! ## 1. The repayment formula composes (art. 3.119c lid 1 and 2) -/

/-- The maximum debt of art. 3.119c lid 1 written with geometric sums, at every rate (the zero
rate included, where the module uses the linear schedule).

`maximaleEigenwoningschuld b0 i n x = b0 × (1 − S_x / S_n)` with `S_m = ∑_{j<m} (1 + i)^j`. -/
theorem maximaleEigenwoningschuld_meetkundig (b0 i : ℚ) (n x : ℕ) :
    maximaleEigenwoningschuld b0 i n x =
      b0 * (1 - (∑ j ∈ Finset.range x, (1 + i) ^ j) / (∑ j ∈ Finset.range n, (1 + i) ^ j)) := by
  unfold maximaleEigenwoningschuld
  split_ifs with h
  · subst h; simp
  · rw [← geom_sum_mul (1 + i) x, ← geom_sum_mul (1 + i) n, add_sub_cancel_left,
      mul_div_mul_right _ _ h]

/-- Restarting the repayment curve from its own value, at the same rate, for the months that are
left, gives back the original curve: the formula of art. 3.119c lid 1 composes.

For every rate `i > −1` (zero and negative rates included), every start amount `b0` and
`x < n`: `maximaleEigenwoningschuld (maximaleEigenwoningschuld b0 i n x) i (n − x) y =
maximaleEigenwoningschuld b0 i n (x + y)` for all `y`. This is what art. 3.119c lid 2 and 3
(B0 = the debt then, n = the months left) do to a debt that is exactly on its curve. -/
theorem maximaleEigenwoningschuld_samenstelling (b0 i : ℚ) (n x y : ℕ) (hi : -1 < i)
    (hx : x < n) :
    maximaleEigenwoningschuld (maximaleEigenwoningschuld b0 i n x) i (n - x) y =
      maximaleEigenwoningschuld b0 i n (x + y) := by
  simp only [maximaleEigenwoningschuld_meetkundig]
  have hq : 0 < 1 + i := by linarith
  obtain ⟨m, rfl⟩ : ∃ m, n = x + m := ⟨n - x, by omega⟩
  have hm : m ≠ 0 := by omega
  rw [Nat.add_sub_cancel_left, Finset.sum_range_add, Finset.sum_range_add]
  simp only [pow_add, ← Finset.mul_sum]
  have hB : 0 < ∑ j ∈ Finset.range m, (1 + i) ^ j :=
    Finset.sum_pos (fun j _ => pow_pos hq j) (Finset.nonempty_range_iff.mpr hm)
  have hA : 0 ≤ ∑ j ∈ Finset.range x, (1 + i) ^ j :=
    Finset.sum_nonneg (fun j _ => (pow_pos hq j).le)
  have hQ : 0 < (1 + i) ^ x := pow_pos hq x
  have hD : 0 < ∑ j ∈ Finset.range x, (1 + i) ^ j +
      (1 + i) ^ x * ∑ j ∈ Finset.range m, (1 + i) ^ j := by positivity
  field_simp
  ring

/-- The maximum debt is proportional to the start amount: `B(k × b0) = k × B(b0)` at every rate,
term and month (art. 3.119c lid 1). -/
theorem maximaleEigenwoningschuld_evenredig (k b0 i : ℚ) (n x : ℕ) :
    maximaleEigenwoningschuld (k * b0) i n x = k * maximaleEigenwoningschuld b0 i n x := by
  unfold maximaleEigenwoningschuld
  split_ifs <;> ring

/-! ## 2. Rate change and refinancing (art. 3.119c lid 2, 3 and 6, art. 3.119e lid 5) -/

/-- A rate change that keeps the same rate leaves the repayment curve exactly where it was, as long
as the debt was on or above the curve at that moment.

For a schedule `s` with rate above −100%, `x < s.looptijd` elapsed months and a debt
`schuld ≥ s.maximaleSchuld x`: after `aflossingsschemaNaRentewijziging s x schuld s.rentevoet`
(art. 3.119c lid 2, with the cut of art. 3.119e lid 5 at that test moment) the maximum debt `y`
months later is `s.maximaleSchuld (x + y)`, for every `y`. -/
theorem rentewijziging_zelfde_rente_zelfde_curve (s : Aflossingsschema) (x y : ℕ) (schuld : Euro)
    (hi : -1 < s.rentevoet) (hx : x < s.looptijd) (hs : s.maximaleSchuld x ≤ schuld) :
    (aflossingsschemaNaRentewijziging s x schuld s.rentevoet).maximaleSchuld y =
      s.maximaleSchuld (x + y) := by
  rw [aflossingsschemaNaRentewijziging, eigenwoningschuldOpToetsmomentBTotD, min_eq_right hs]
  exact maximaleEigenwoningschuld_samenstelling _ _ _ _ _ hi hx

/-- Extra repayment is locked in at a rate change: a debt below the curve restarts the curve from
the lower amount, and the new curve is the old one scaled down by the same ratio, for good.

For `schuld ≤ c` with `c = s.maximaleSchuld x ≠ 0`, the same rate and `x < s.looptijd`: the new
maximum debt `y` months later is `(schuld / c) × s.maximaleSchuld (x + y)` (art. 3.119c lid 2 a:
«de omvang van de schuld op het moment direct voorafgaand aan de wijziging»). -/
theorem rentewijziging_onder_curve_evenredig (s : Aflossingsschema) (x y : ℕ) (schuld : Euro)
    (hi : -1 < s.rentevoet) (hx : x < s.looptijd) (hs : schuld ≤ s.maximaleSchuld x)
    (hc : s.maximaleSchuld x ≠ 0) :
    (aflossingsschemaNaRentewijziging s x schuld s.rentevoet).maximaleSchuld y =
      schuld / s.maximaleSchuld x * s.maximaleSchuld (x + y) := by
  rw [aflossingsschemaNaRentewijziging, eigenwoningschuldOpToetsmomentBTotD, min_eq_left hs]
  have h : schuld = schuld / s.maximaleSchuld x * s.maximaleSchuld x := by field_simp
  show maximaleEigenwoningschuld schuld s.rentevoet (s.looptijd - x) y = _
  conv_lhs => rw [h]
  rw [maximaleEigenwoningschuld_evenredig]
  simp only [Aflossingsschema.maximaleSchuld]
  rw [maximaleEigenwoningschuld_samenstelling _ _ _ _ _ hi hx]

/-- `kortsteLooptijdEerst` of one part is that part. -/
private theorem kortsteLooptijdEerst_een (d : Schulddeel) : kortsteLooptijdEerst [d] = [d] := by
  simp [kortsteLooptijdEerst]

/-- `kortsteLooptijdEerst` of no parts is no parts. -/
private theorem kortsteLooptijdEerst_nil : kortsteLooptijdEerst [] = [] := rfl

/-- The new eigenwoningschuld when one old debt part `⟨c, m⟩` (c > 0) last existed, there is no
aflossingsstand, and the new debt `N` is at least `c`: the first `c` keeps the old remaining term
`m` (art. 3.119c lid 3), the rest `N − c` gets a fresh 360-month schedule (lid 6), and no
aflossingsstand arises (art. 3.119d lid 1 needs a smaller new debt). -/
theorem nieuweEigenwoningschuld_een_deel_hoger (c N : Euro) (m : ℕ) (i : ℚ) (v : Bool)
    (hc : 0 < c) (hN : c ≤ N) :
    nieuweEigenwoningschuld [⟨c, m⟩] [] v N i =
      ((⟨c, i, m⟩ : Aflossingsschema) ::
        (if N - c = 0 then [] else [(⟨N - c, i, maximaleLooptijd⟩ : Aflossingsschema)]), []) := by
  have h0 : (0 : ℚ) ≤ N := by linarith
  have hmin : min (max 0 N) c = c := by rw [max_eq_right h0, min_eq_right hN]
  simp only [nieuweEigenwoningschuld, kortsteLooptijdEerst_een, schuldToerekenen, hmin,
    schulddelenTotaal]
  simp only [kortsteLooptijdEerst, List.insertionSort_nil, schuldToerekenen, List.map_nil,
    List.sum_nil, List.map_cons, List.sum_cons, add_zero, sub_zero, List.nil_append,
    List.append_nil, List.cons_append, sub_self]
  refine Prod.ext ?_ ?_
  · by_cases h : N - c = 0 <;> simp [h, hc.ne']
  · cases v <;> simp

/-- The new eigenwoningschuld when one old debt part `⟨c, m⟩` last existed, there is no
aflossingsstand, and the new debt `N` is smaller (0 < N < c): the new debt keeps the old remaining
term `m` (art. 3.119c lid 3 a: «dan wel indien het bedrag van de nieuwe schuld lager is, dit lagere
bedrag»). On a disposal the rest `c − N` becomes the aflossingsstand with the same remaining term
(art. 3.119d lid 1); without a disposal it is gone. -/
theorem nieuweEigenwoningschuld_een_deel_lager (c N : Euro) (m : ℕ) (i : ℚ) (v : Bool)
    (hN0 : 0 < N) (hN : N < c) :
    nieuweEigenwoningschuld [⟨c, m⟩] [] v N i =
      ([⟨N, i, m⟩], if v then [⟨c - N, m⟩] else []) := by
  have hmin : min (max 0 N) c = N := by rw [max_eq_right hN0.le, min_eq_left hN.le]
  have hcN : c - N ≠ 0 := by linarith
  simp only [nieuweEigenwoningschuld, kortsteLooptijdEerst_een, schuldToerekenen, hmin,
    schulddelenTotaal]
  simp only [kortsteLooptijdEerst, List.insertionSort_nil, schuldToerekenen, List.map_nil,
    List.sum_nil, List.map_cons, List.sum_cons, add_zero, List.nil_append,
    List.append_nil, List.cons_append, sub_self]
  refine Prod.ext ?_ ?_
  · simp [hN0.ne']
  · cases v <;> simp [hcN]

/-- Refinancing a debt for the same amount at the same rate leaves the repayment curve unchanged:
the refinanced debt is tested against the very curve the old one was on.

For a schedule `s` (rate above −100%), `x < s.looptijd` elapsed months and a debt on or above the
curve with a positive curve value `c = s.maximaleSchuld x`: the old debt counts as `⟨c, n − x⟩`
(`schulddeelOpToetsmoment`, art. 3.119c lid 7 d with 3.119e lid 5), and a new debt of `c` at the
same rate gets exactly one schedule, `⟨c, i, n − x⟩` (art. 3.119c lid 3), whose maximum debt `y`
months later is `s.maximaleSchuld (x + y)`. -/
theorem oversluiten_zelfde_rente_zelfde_curve (s : Aflossingsschema) (x : ℕ) (schuld : Euro)
    (hi : -1 < s.rentevoet) (hx : x < s.looptijd) (hs : s.maximaleSchuld x ≤ schuld)
    (hc : 0 < s.maximaleSchuld x) :
    schulddeelOpToetsmoment s x schuld = ⟨s.maximaleSchuld x, s.looptijd - x⟩ ∧
    nieuweEigenwoningschuld [schulddeelOpToetsmoment s x schuld] [] false (s.maximaleSchuld x)
        s.rentevoet = ([⟨s.maximaleSchuld x, s.rentevoet, s.looptijd - x⟩], []) ∧
    ∀ y, (⟨s.maximaleSchuld x, s.rentevoet, s.looptijd - x⟩ : Aflossingsschema).maximaleSchuld y =
      s.maximaleSchuld (x + y) := by
  have hd : schulddeelOpToetsmoment s x schuld = ⟨s.maximaleSchuld x, s.looptijd - x⟩ := by
    simp [schulddeelOpToetsmoment, eigenwoningschuldOpToetsmomentBTotD, min_eq_right hs]
  refine ⟨hd, ?_, fun y => ?_⟩
  · rw [hd, nieuweEigenwoningschuld_een_deel_hoger _ _ _ _ _ hc le_rfl]
    simp
  · simp only [Aflossingsschema.maximaleSchuld]
    exact maximaleEigenwoningschuld_samenstelling _ _ _ _ _ hi hx

/-! ## 3. The aflossingsstand carries over (art. 3.119d) -/

/-- The repayment formula adds up over a split of the start amount: two parts on the same rate and
term have curves that sum to the curve of the whole (art. 3.119c lid 1). So splitting an
aflossingsstand between a new debt and a kept rest (art. 3.119d lid 2 and 3) loses nothing. -/
theorem maximaleEigenwoningschuld_optelbaar (a b i : ℚ) (n x : ℕ) :
    maximaleEigenwoningschuld a i n x + maximaleEigenwoningschuld b i n x =
      maximaleEigenwoningschuld (a + b) i n x := by
  unfold maximaleEigenwoningschuld
  split_ifs <;> ring

/-- On a sale without a new home (no new eigenwoningschuld), the whole eigenwoningschuld becomes the
aflossingsstand, with its amount and its remaining term (art. 3.119d lid 1: «indien na de
vervreemding een eigenwoningschuld ontbreekt, blijven van […] de eigenwoningschuld direct
voorafgaand aan die vervreemding, het bedrag en de stand van de resterende looptijd in maanden (de
aflossingsstand) behouden»). For a part `⟨c, m⟩` with `c > 0` and any rate. -/
theorem aflossingsstand_na_verkoop (c : Euro) (m : ℕ) (i : ℚ) (hc : 0 < c) :
    nieuweEigenwoningschuld [⟨c, m⟩] [] true 0 i = ([], [⟨c, m⟩]) := by
  have hmin : min (max 0 (0 : ℚ)) c = 0 := by simp [hc.le]
  simp only [nieuweEigenwoningschuld, kortsteLooptijdEerst_een, schuldToerekenen, hmin,
    schulddelenTotaal]
  simp [kortsteLooptijdEerst, schuldToerekenen, hc.ne']

/-- A later eigenwoningschuld of at least the aflossingsstand uses all of it: the first `c` gets
the kept remaining term `m` (art. 3.119d lid 2: «a. onder B0 wordt verstaan: het bedrag van de
aflossingsstand […] b. onder n wordt verstaan: de resterende looptijd in maanden van de
aflossingsstand»), the rest a fresh 360 months (art. 3.119c lid 6), and the stand lapses (art.
3.119d lid 3: «De aflossingsstand […] vervallen indien de aflossingsstand geheel is toegepast»). -/
theorem aflossingsstand_hergebruik_geheel (c N : Euro) (m : ℕ) (i : ℚ) (v : Bool)
    (hc : 0 < c) (hN : c ≤ N) :
    nieuweEigenwoningschuld [] [⟨c, m⟩] v N i =
      ((⟨c, i, m⟩ : Aflossingsschema) ::
        (if N - c = 0 then [] else [(⟨N - c, i, maximaleLooptijd⟩ : Aflossingsschema)]), []) := by
  have h0 : (0 : ℚ) ≤ N := by linarith
  have hmin : min (max 0 N) c = c := by rw [max_eq_right h0, min_eq_right hN]
  simp only [nieuweEigenwoningschuld, kortsteLooptijdEerst_nil, kortsteLooptijdEerst_een,
    schuldToerekenen, schulddelenTotaal, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons,
    sub_zero, add_zero, hmin]
  refine Prod.ext ?_ ?_
  · by_cases h : N - c = 0 <;> simp [h, hc.ne']
  · cases v <;> simp

/-- A later, smaller eigenwoningschuld uses part of the aflossingsstand, on the kept remaining term,
and the rest of the stand stays with the same remaining term (art. 3.119d lid 3: «Indien er sprake
is van een gedeeltelijke toepassing van het bedrag van de aflossingsstand, blijft de
aflossingsstand behouden voor het resterende bedrag»). For `0 < N < c`. -/
theorem aflossingsstand_hergebruik_gedeeltelijk (c N : Euro) (m : ℕ) (i : ℚ) (v : Bool)
    (hN0 : 0 < N) (hN : N < c) :
    nieuweEigenwoningschuld [] [⟨c, m⟩] v N i = ([⟨N, i, m⟩], [⟨c - N, m⟩]) := by
  have hmin : min (max 0 N) c = N := by rw [max_eq_right hN0.le, min_eq_left hN.le]
  have hcN : c - N ≠ 0 := by linarith
  simp only [nieuweEigenwoningschuld, kortsteLooptijdEerst_nil, kortsteLooptijdEerst_een,
    schuldToerekenen, schulddelenTotaal, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons,
    sub_zero, add_zero, hmin]
  refine Prod.ext ?_ ?_
  · simp [hN0.ne']
  · cases v <;> simp [hcN]

/-- The aflossingsstand carries the repayment curve over a period without a home: sell the home,
rent for as long as you like, buy again with at least the same debt at the same rate, and the
repayment curve continues exactly where it stopped at the sale.

For a schedule `s` (rate above −100%), a sale after `x < s.looptijd` elapsed months with a debt on
or above the curve, `c = s.maximaleSchuld x > 0`:
1. with no new eigenwoningschuld the aflossingsstand is `[⟨c, s.looptijd − x⟩]` (art. 3.119d lid 1;
   the sale is a test moment, art. 3.119c lid 7 b, so any excess left by art. 3.119e lid 5);
2. a later new debt `N ≥ c` at the rate `s.rentevoet` gets as its first schedule
   `⟨c, s.rentevoet, s.looptijd − x⟩` and the stand lapses (art. 3.119d lid 2 and 3);
3. that schedule's maximum debt `y` months after the new debt is `s.maximaleSchuld (x + y)`.
No date enters: the stand does not run down while it is kept, however long that is. -/
theorem aflossingsstand_blijft_behouden (s : Aflossingsschema) (x : ℕ) (schuld N : Euro) (i' : ℚ)
    (hi : -1 < s.rentevoet) (hx : x < s.looptijd) (hs : s.maximaleSchuld x ≤ schuld)
    (hc : 0 < s.maximaleSchuld x) (hN : s.maximaleSchuld x ≤ N) :
    nieuweEigenwoningschuld [schulddeelOpToetsmoment s x schuld] [] true 0 i' =
        ([], [⟨s.maximaleSchuld x, s.looptijd - x⟩]) ∧
    (nieuweEigenwoningschuld [] [⟨s.maximaleSchuld x, s.looptijd - x⟩] false N s.rentevoet).1.head? =
        some ⟨s.maximaleSchuld x, s.rentevoet, s.looptijd - x⟩ ∧
    (nieuweEigenwoningschuld [] [⟨s.maximaleSchuld x, s.looptijd - x⟩] false N s.rentevoet).2 = [] ∧
    ∀ y, (⟨s.maximaleSchuld x, s.rentevoet, s.looptijd - x⟩ : Aflossingsschema).maximaleSchuld y =
      s.maximaleSchuld (x + y) := by
  have hd : schulddeelOpToetsmoment s x schuld = ⟨s.maximaleSchuld x, s.looptijd - x⟩ := by
    simp [schulddeelOpToetsmoment, eigenwoningschuldOpToetsmomentBTotD, min_eq_right hs]
  rw [hd, aflossingsstand_na_verkoop _ _ _ hc, aflossingsstand_hergebruik_geheel _ _ _ _ _ hc hN]
  refine ⟨rfl, rfl, rfl, fun y => ?_⟩
  simp only [Aflossingsschema.maximaleSchuld]
  exact maximaleEigenwoningschuld_samenstelling _ _ _ _ _ hi hx

/-! ## 4. The 31 December cliff (art. 3.119e lid 1 to 4) -/

/-- A year that starts on schedule always counts in full: arrears found at its end only change the
years after it (art. 3.119e lid 1 and 4). -/
private theorem aftrekbareRentePerJaar_opSchema (t : Eindejaarstoets) (r : Euro)
    (rest : List (Eindejaarstoets × Euro)) :
    aftrekbareRentePerJaar .opSchema ((t, r) :: rest) =
      r :: aftrekbareRentePerJaar (aflossingstoetsEindeJaar .opSchema t).2 rest := by
  have h : (aflossingstoetsEindeJaar .opSchema t).1 = true := by
    unfold aflossingstoetsEindeJaar; split_ifs <;> rfl
  simp [aftrekbareRentePerJaar, h]

private theorem opSchema_boven (D M : Euro) (h : M < D) :
    aflossingstoetsEindeJaar .opSchema { schuld := D, maximaleSchuld := M } = (true, .inhaaljaar) := by
  simp [aflossingstoetsEindeJaar, not_le.mpr h]

private theorem inhaaljaar_boven (D M : Euro) (h : M < D) :
    aflossingstoetsEindeJaar .inhaaljaar { schuld := D, maximaleSchuld := M } =
      (true, .geenEigenwoningschuld) := by
  simp [aflossingstoetsEindeJaar, not_le.mpr h]

private theorem inhaaljaar_ingehaald (D M : Euro) (h : D ≤ M) :
    aflossingstoetsEindeJaar .inhaaljaar { schuld := D, maximaleSchuld := M } = (true, .opSchema) := by
  simp [aflossingstoetsEindeJaar, h]

private theorem aftrekbareRentePerJaar_cons (status : Aflossingsstatus) (t : Eindejaarstoets)
    (r : Euro) (rest : List (Eindejaarstoets × Euro)) :
    aftrekbareRentePerJaar status ((t, r) :: rest) =
      (if (aflossingstoetsEindeJaar status t).1 then r else 0) ::
        aftrekbareRentePerJaar (aflossingstoetsEindeJaar status t).2 rest := rfl

/-- Once a debt has left the eigenwoningschuld, no interest on it is deductible in any later year
of the run. -/
theorem aftrekbareRentePerJaar_geenEigenwoningschuld (l : List (Eindejaarstoets × Euro)) :
    aftrekbareRentePerJaar .geenEigenwoningschuld l = l.map (fun _ => 0) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨t, r⟩ := a
    simp [aftrekbareRentePerJaar, aflossingstoetsEindeJaar, ih]

/-- Two 31 Decembers in a row above the repayment curve, by any amount, without an excuse: the
interest of those two years stays deductible, and from the third year on none of the interest on
that debt is, in every later year, however small the excess and however large the debt.

For any curve amounts `M₁`, `M₂`, excesses `ε₁ > 0`, `ε₂ > 0`, interest `r₁`, `r₂` and any later
years `rest`: starting from a debt on schedule, `aftrekbareRentePerJaar` gives
`r₁ :: r₂ :: (0 for every later year)` (art. 3.119e lid 1 and 4: the whole debt leaves «per 1
januari van het tweede kalenderjaar volgend op het kalenderjaar waarin de aflossingsachterstand is
ontstaan»; art. 3.120 lid 1 a). The exit on 1 January of the third year is the law; that it lasts
for every later year is the model's choice in `aflossingstoetsEindeJaar` (the Belastingdienst lets
the debt count again once it meets the repayment conditions again, as a new debt under art. 3.119c
lid 8). -/
theorem achterstand_twee_jaar_hele_schuld_weg (M₁ M₂ ε₁ ε₂ r₁ r₂ : Euro) (h₁ : 0 < ε₁)
    (h₂ : 0 < ε₂) (rest : List (Eindejaarstoets × Euro)) :
    aftrekbareRentePerJaar .opSchema
        (({ schuld := M₁ + ε₁, maximaleSchuld := M₁ }, r₁) ::
          ({ schuld := M₂ + ε₂, maximaleSchuld := M₂ }, r₂) :: rest) =
      r₁ :: r₂ :: rest.map (fun _ => 0) := by
  rw [aftrekbareRentePerJaar_opSchema, opSchema_boven _ _ (by linarith),
    aftrekbareRentePerJaar_cons, inhaaljaar_boven _ _ (by linarith),
    aftrekbareRentePerJaar_geenEigenwoningschuld]
  rfl

/-- The 31 December cliff of art. 3.119e, with the exact jump: one euro above the repayment curve
on two consecutive 31 Decembers, without an excuse, costs the whole interest on that debt in the
third year, while being exactly on the curve on the second 31 December costs nothing.

For any curve amounts `M₁`, `M₂`, interest `r₁`, `r₂`, `r₃`, any facts `t₃` for the third year and
any later years `rest`, starting on schedule:
* debt `M₁ + 1` and then `M₂ + 1`: deductible interest `r₁, r₂, 0, 0, …` (the whole debt leaves
  the eigenwoningschuld on 1 January of the third year, lid 4);
* debt `M₁ + 1` and then `M₂`: deductible interest `r₁, r₂, r₃, …` (lid 1: back on the curve, the
  debt stays), whatever happens in the third year.
So the one euro at the second 31 December moves `r₃`, all of the third year's interest on that
debt, out of the deduction in the model. Under the law the debt leaves on 1 January of the third
year (lid 4); `r₃` is the whole loss only if it does not qualify again during that year as a new
debt (art. 3.119c lid 8), which the model never lets it do and the Belastingdienst allows once the
repayment conditions are met again. Compare `achterstand_bij_verkoop_alleen_het_meerdere`. -/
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
  refine ⟨?_, ?_⟩
  · rw [achterstand_twee_jaar_hele_schuld_weg _ _ _ _ _ _ one_pos one_pos]
    rfl
  · rw [aftrekbareRentePerJaar_opSchema, opSchema_boven _ _ (by linarith),
      aftrekbareRentePerJaar_cons, inhaaljaar_ingehaald _ _ le_rfl, ite_eq_left rfl,
      aftrekbareRentePerJaar_opSchema]

/-- The contrast of art. 3.119e lid 5: at a sale, a rate change or a refinancing the same one euro
above the curve takes only that euro out of the eigenwoningschuld, and only its share of the
interest out of the deduction.

For a curve value `M > 0` and interest `r` on a debt of `M + 1` over a period after that test moment
(after a rate change or a refinancing; after a sale the debt is usually repaid): the
eigenwoningschuld at that test moment is `M` (`eigenwoningschuldOpToetsmomentBTotD`), and the
deductible interest, split by debt as the Belastingdienst does (`renteEigenwoningschuld`, a model
choice), falls by `r / (M + 1)`. -/
theorem achterstand_bij_verkoop_alleen_het_meerdere (M r : Euro) (hM : 0 < M) :
    eigenwoningschuldOpToetsmomentBTotD (M + 1) M = M ∧
    r - renteEigenwoningschuld r (M + 1) (eigenwoningschuldOpToetsmomentBTotD (M + 1) M) =
      r / (M + 1) := by
  have h : eigenwoningschuldOpToetsmomentBTotD (M + 1) M = M := by
    simp [eigenwoningschuldOpToetsmomentBTotD]
  refine ⟨h, ?_⟩
  rw [h, renteEigenwoningschuld]
  have : M + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Arrears on one 31 December that are made up on the next cost nothing: the grace year of art.
3.119e lid 1. For any curve amounts and interest, with the debt above the curve on the first
31 December and on or below it on the second, the interest of both years and of the next year is
deductible, whatever the facts of that next year. -/
theorem achterstand_een_jaar_ingehaald (M₁ M₂ ε D₂ r₁ r₂ r₃ : Euro) (t₃ : Eindejaarstoets)
    (hε : 0 < ε) (hD : D₂ ≤ M₂) (rest : List (Eindejaarstoets × Euro)) :
    (aftrekbareRentePerJaar .opSchema
        (({ schuld := M₁ + ε, maximaleSchuld := M₁ }, r₁) ::
          ({ schuld := D₂, maximaleSchuld := M₂ }, r₂) :: (t₃, r₃) :: rest)).take 3 =
      [r₁, r₂, r₃] := by
  rw [aftrekbareRentePerJaar_opSchema, opSchema_boven _ _ (by linarith),
    aftrekbareRentePerJaar_cons, inhaaljaar_ingehaald _ _ hD, ite_eq_left rfl,
    aftrekbareRentePerJaar_opSchema]
  rfl

/-- The consequence in box 1 for a home with only this debt, 2026: in the third year the saldo of
the own home (art. 3.1 lid 2 e minus h) is `forfait − r₃` when the debt is on the curve on the
second 31 December, and `forfait × (1 − 71,867%)` when it is one euro above: the interest `r₃` is
lost, and the Hillen deduction of art. 3.123a takes back 71,867% of the forfait. So the whole jump
is `r₃ − 71,867% × forfait`, for interest at least the forfait (`r₃ ≥ forfait`). One main home, no
other costs, costs paid equal costs allocated (as `saldoEigenWoning` assumes), and the debt out for
the whole third year (see `een_euro_boven_curve_klif`); box 3, where the debt goes, is left out. -/
theorem een_euro_boven_curve_saldo_2026 (woz r₃ : Euro)
    (h : eigenwoningforfait p2026 woz ≤ r₃) :
    saldoEigenWoning p2026 woz r₃ = eigenwoningforfait p2026 woz - r₃ ∧
    saldoEigenWoning p2026 woz 0 = eigenwoningforfait p2026 woz * (1 - 71.867 / 100) ∧
    saldoEigenWoning p2026 woz 0 - saldoEigenWoning p2026 woz r₃ =
      r₃ - 71.867 / 100 * eigenwoningforfait p2026 woz := by
  have hf : 0 ≤ eigenwoningforfait p2026 woz := by
    unfold eigenwoningforfait
    split_ifs <;> norm_num [p2026, pct, voorZoverMeerDan] at * <;>
      linarith [le_max_left (0 : ℚ) (woz - 1350000)]
  have h1 : saldoEigenWoning p2026 woz r₃ = eigenwoningforfait p2026 woz - r₃ := by
    simp only [saldoEigenWoning, belastbareInkomstenEigenWoning, belastbareInkomsten,
      aftrekGeenOfGeringeEigenwoningschuld, voorZoverMeerDan, max_eq_left (sub_nonpos.mpr h)]
    ring
  have h2 : saldoEigenWoning p2026 woz 0 = eigenwoningforfait p2026 woz * (1 - 71.867 / 100) := by
    simp only [saldoEigenWoning, belastbareInkomstenEigenWoning, belastbareInkomsten,
      aftrekGeenOfGeringeEigenwoningschuld, voorZoverMeerDan, sub_zero, max_eq_right hf]
    simp only [p2026, pct]
    ring
  exact ⟨h1, h2, by rw [h1, h2]; ring⟩

/-! ## 5. A new debt is fully covered, and the aflossingsstand loses nothing (art. 3.119c lid 3, 5
and 6, art. 3.119d) -/

private theorem schulddelenTotaal_nonneg (ds : List Schulddeel) (h : ∀ d ∈ ds, 0 ≤ d.bedrag) :
    0 ≤ schulddelenTotaal ds := by
  refine List.sum_nonneg ?_
  simpa [schulddelenTotaal] using h

private theorem schuldToerekenen_som (ds : List Schulddeel) (b : Euro) :
    schulddelenTotaal (schuldToerekenen ds b).1 + schulddelenTotaal (schuldToerekenen ds b).2 =
      schulddelenTotaal ds := by
  induction ds generalizing b with
  | nil => simp [schuldToerekenen, schulddelenTotaal]
  | cons d ds ih =>
    have := ih (b - min (max 0 b) d.bedrag)
    simp only [schuldToerekenen, schulddelenTotaal, List.map_cons, List.sum_cons] at this ⊢
    linarith

private theorem schuldToerekenen_gebruikt (ds : List Schulddeel) (b : Euro)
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

private theorem schulddelenTotaal_perm {l₁ l₂ : List Schulddeel} (h : l₁.Perm l₂) :
    schulddelenTotaal l₁ = schulddelenTotaal l₂ :=
  (h.map _).sum_eq

private theorem som_filter_schemas (l : List Aflossingsschema) :
    ((l.filter (fun s => s.startbedrag ≠ 0)).map Aflossingsschema.startbedrag).sum =
      (l.map Aflossingsschema.startbedrag).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : a.startbedrag = 0 <;> simp_all

private theorem som_filter_delen (l : List Schulddeel) :
    schulddelenTotaal (l.filter (fun d => d.bedrag ≠ 0)) = schulddelenTotaal l := by
  simp only [schulddelenTotaal]
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : a.bedrag = 0 <;> simp_all

/-- Every euro of a new eigenwoningschuld gets exactly one schedule, and the aflossingsstand only
changes by what the new debt uses and what a sale adds.

For a new debt `schuld ≥ 0` and non-negative old debts and aflossingsstand:
* the start amounts of the schedules add up to `schuld` (art. 3.119c lid 3, 5 and 6 and 3.119d lid
  2 together cover the whole new debt, nothing twice);
* with `V` the total of the old debts and `S` the total of the aflossingsstand, the new stand is
  `S − min(schuld − min(schuld, V), S)` (the stand is used only for the part of the new debt above
  the old debts, art. 3.119d lid 2 and 3), plus, on a disposal, `V − min(schuld, V)` (the unused
  part of the old debts, art. 3.119d lid 1). -/
theorem nieuweEigenwoningschuld_som (voorgaand : List Schulddeel) (stand : Aflossingsstand)
    (v : Bool) (schuld : Euro) (i : ℚ) (h0 : 0 ≤ schuld) (hv : ∀ d ∈ voorgaand, 0 ≤ d.bedrag)
    (hs : ∀ d ∈ stand, 0 ≤ d.bedrag) :
    ((nieuweEigenwoningschuld voorgaand stand v schuld i).1.map Aflossingsschema.startbedrag).sum =
      schuld ∧
    schulddelenTotaal (nieuweEigenwoningschuld voorgaand stand v schuld i).2 =
      schulddelenTotaal stand -
        min (schuld - min schuld (schulddelenTotaal voorgaand)) (schulddelenTotaal stand) +
        (if v then schulddelenTotaal voorgaand - min schuld (schulddelenTotaal voorgaand) else 0) := by
  have pv := List.perm_insertionSort
    (fun a b : Schulddeel => a.resterendeLooptijd ≤ b.resterendeLooptijd) voorgaand
  have ps := List.perm_insertionSort
    (fun a b : Schulddeel => a.resterendeLooptijd ≤ b.resterendeLooptijd) stand
  have hv' : ∀ d ∈ kortsteLooptijdEerst voorgaand, 0 ≤ d.bedrag := fun d hd => hv d (pv.mem_iff.mp hd)
  have hs' : ∀ d ∈ kortsteLooptijdEerst stand, 0 ≤ d.bedrag := fun d hd => hs d (ps.mem_iff.mp hd)
  have tv : schulddelenTotaal (kortsteLooptijdEerst voorgaand) = schulddelenTotaal voorgaand :=
    schulddelenTotaal_perm pv
  have ts : schulddelenTotaal (kortsteLooptijdEerst stand) = schulddelenTotaal stand :=
    schulddelenTotaal_perm ps
  have hV := schulddelenTotaal_nonneg voorgaand hv
  have hS := schulddelenTotaal_nonneg stand hs
  have gv := schuldToerekenen_gebruikt (kortsteLooptijdEerst voorgaand) schuld hv'
  rw [tv, max_eq_right h0] at gv
  have rv := schuldToerekenen_som (kortsteLooptijdEerst voorgaand) schuld
  rw [tv, gv] at rv
  have hverh : 0 ≤ schuld - min schuld (schulddelenTotaal voorgaand) := by
    have := min_le_left schuld (schulddelenTotaal voorgaand); linarith
  have gs := schuldToerekenen_gebruikt (kortsteLooptijdEerst stand)
    (schuld - min schuld (schulddelenTotaal voorgaand)) hs'
  rw [ts, max_eq_right hverh] at gs
  have rs := schuldToerekenen_som (kortsteLooptijdEerst stand)
    (schuld - min schuld (schulddelenTotaal voorgaand))
  rw [ts, gs] at rs
  have hmap : ∀ l : List Schulddeel, ((l.map (fun d => (⟨d.bedrag, i, d.resterendeLooptijd⟩ :
      Aflossingsschema))).map Aflossingsschema.startbedrag).sum = schulddelenTotaal l := by
    intro l; simp [schulddelenTotaal, Function.comp_def]
  refine ⟨?_, ?_⟩
  · simp only [nieuweEigenwoningschuld, som_filter_schemas, List.map_append, List.sum_append, hmap,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gv, gs]
    ring
  · simp only [nieuweEigenwoningschuld, gv]
    rw [som_filter_delen]
    cases v
    · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      linarith
    · simp only [↓reduceIte, schulddelenTotaal, List.map_append, List.sum_append] at rv rs ⊢
      linarith

/-! ## 6. The eigenwoningreserve (art. 3.119aa) -/

/-- The decrease of art. 3.119aa lid 2 onderdeel a, as the module already models it, is the common
rule of lid 2 applied to the acquisition costs minus the eigenwoningschuld. -/
theorem eigenwoningreserveNaVerwerving_eq_neemtAf (reserve kosten schuld : Euro) :
    eigenwoningreserveNaVerwerving reserve kosten schuld =
      eigenwoningreserveNeemtAf reserve (voorZoverMeerDan kosten schuld) := rfl

private theorem positieveLagen_ge (lagen : List Reservelaag) :
    reservelagenTotaal lagen ≤ (lagen.map (fun l => max 0 l.bedrag)).sum ∧
      0 ≤ (lagen.map (fun l => max 0 l.bedrag)).sum := by
  induction lagen with
  | nil => simp [reservelagenTotaal]
  | cons l lagen ih =>
    simp only [reservelagenTotaal, List.map_cons, List.sum_cons] at ih ⊢
    have h1 := le_max_right 0 l.bedrag
    have h2 := le_max_left 0 l.bedrag
    constructor <;> linarith [ih.1, ih.2]

private theorem reservelagenAfboeken_totaal (lagen : List Reservelaag) (a : Euro) (h0 : 0 ≤ a)
    (ha : a ≤ (lagen.map (fun l => max 0 l.bedrag)).sum) :
    reservelagenTotaal (reservelagenAfboeken lagen a) = reservelagenTotaal lagen - a := by
  induction lagen generalizing a with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at ha
    have : a = 0 := le_antisymm ha h0
    subst this; simp [reservelagenAfboeken, reservelagenTotaal]
  | cons l lagen ih =>
    simp only [List.map_cons, List.sum_cons] at ha
    have hS := (positieveLagen_ge lagen).2
    have hp := le_max_left 0 l.bedrag
    set p := max 0 l.bedrag with hpdef
    have hdeel0 : 0 ≤ a - min (max 0 a) p := by
      rw [max_eq_right h0]; linarith [min_le_left a p]
    have hdeelS : a - min (max 0 a) p ≤ (lagen.map (fun l => max 0 l.bedrag)).sum := by
      rw [max_eq_right h0]; rcases min_cases a p with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
    have := ih (a - min (max 0 a) p) hdeel0 hdeelS
    simp only [reservelagenAfboeken, reservelagenTotaal, List.map_cons, List.sum_cons] at this ⊢
    rw [← hpdef, this]
    ring

/-- Keeping the eigenwoningreserve as dated layers changes nothing about its size: after any
decrease of art. 3.119aa lid 2 the layers add up to exactly what the one-number rule gives («neemt
af, doch niet verder dan tot nihil»). The order in which layers are used (a model choice) only
decides what later expires under lid 3. For any layers (negative ones included) and any decrease. -/
theorem reservelagenNeemtAf_totaal (lagen : List Reservelaag) (afname : Euro) :
    reservelagenTotaal (reservelagenNeemtAf lagen afname) =
      eigenwoningreserveNeemtAf (reservelagenTotaal lagen) afname := by
  obtain ⟨hP, hP0⟩ := positieveLagen_ge lagen
  set T := reservelagenTotaal lagen with hT
  rw [reservelagenNeemtAf, reservelagenAfboeken_totaal _ _ (by positivity) ?_, ← hT]
  · simp only [eigenwoningreserveNeemtAf, verminderdTotNihil, min_def, max_def]
    split_ifs <;> linarith
  · rw [← hT]
    rcases min_cases (max 0 afname) (max 0 T) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · exact le_trans (by assumption) (max_le hP0 hP)
    · exact max_le hP0 hP

/-- A reserve layer is worth its full amount up to the day before the third anniversary of the
sale and nothing from that anniversary on (art. 3.119aa lid 3: «dat drie jaar geleden is
toegevoegd»). For one layer of `bedrag` added on `d` (a valid calendar date) and any date `p`. -/
theorem reservelaag_drie_jaar (d p : Kalenderdatum) (bedrag : Euro) :
    reservelagenTotaal (reservelagenNaVerval p (reservelagenNaVervreemding [] d bedrag)) =
      if p.volgnummer < d.volgnummer + 30000 then bedrag else 0 := by
  by_cases h : p.volgnummer < d.volgnummer + 30000 <;>
    simp [reservelagenNaVervreemding, reservelagenNaVerval, reservelagenTotaal, h]

/-- The cliff of the three-year expiry: buying a new home on the day before the third anniversary
of the sale, instead of on the anniversary, costs eigenwoningschuld worth the whole reserve.

Old home sold on `d` with a positive balance `R`, no purchase in between, and a new home bought on
`p` with costs `K ≥ R` financed fully by a loan of `K`: on any date from the sale up to the day
before the same day and month three years later the qualifying debt (art. 3.119a lid 2 and 3) is
`K − R`; from that date on it is `K`. The jump is exactly `R` (art. 3.119aa lid 3; date comparisons
as in `Kalenderdatum`). -/
theorem reserve_verval_klif (d p : Kalenderdatum) (R K : Euro) (hR : 0 < R) (hK : R ≤ K) :
    let schuldOp := fun p : Kalenderdatum =>
      schuldInVerbandMetEigenWoning K K 0 0
        (reservelagenTotaal (reservelagenNaVerval p (reservelagenNaVervreemding [] d R))) 0
    (d.volgnummer ≤ p.volgnummer ∧ p.volgnummer < d.volgnummer + 30000 → schuldOp p = K - R) ∧
    (d.volgnummer + 30000 ≤ p.volgnummer → schuldOp p = K) := by
  refine ⟨fun ⟨_, h⟩ => ?_, fun h => ?_⟩
  · simp only [reservelaag_drie_jaar, ite_eq_left h, schuldInVerbandMetEigenWoning,
      verminderdTotNihil, max_eq_right hR.le, min_self, add_zero]
    rw [max_eq_right (by linarith), min_eq_right (by linarith)]
  · simp only [reservelaag_drie_jaar, ite_eq_right (not_lt.mpr h), schuldInVerbandMetEigenWoning,
      verminderdTotNihil, max_self, min_self, add_zero, sub_zero]
    rw [max_eq_right (by linarith), min_self]

/-! ## 7. Allocation of costs (art. 3.123a lid 4) and the joint debt (art. 3.119a lid 10) -/

/-- Paying interest early or late cannot create (or destroy) the Hillen deduction: the costs
allocated to a year under art. 3.123a lid 4 do not depend on the year in which they were paid.

For any payment that is not closing commission within the maximum of art. 3.120 lid 5 («De eerste
volzin is niet van toepassing op afsluitprovisies die niet meer belopen dan het maximum»). -/
theorem toerekening_onafhankelijk_van_betaaljaar (k : Kostenpost) (b : Bool)
    (h : k.afsluitprovisieBinnenMaximum = false) :
    kostenToegerekendAanJaar { k with betaaldInJaar := b } = kostenToegerekendAanJaar k := by
  simp [kostenToegerekendAanJaar, h]

/-- Art. 3.119a lid 10 fills the couple's joint room but never goes beyond it: after lid 10 for
the partner whose part of the joint debt fell outside because of his own reserve, the couple
together has at most the larger of what it already had and what it could have together. `E` and `P`
are the two partners' eigenwoningschuld before lid 10, `N` the part outside, `K` the joint room. -/
theorem gezamenlijkeSchuld_binnen_ruimte (E P N K : Euro) :
    eigenwoningschuldMetGezamenlijkeSchuld E N K (E + P) + P ≤ max K (E + P) := by
  simp only [eigenwoningschuldMetGezamenlijkeSchuld, voorZoverMeerDan]
  have := min_le_right (max 0 N) (max 0 (K - (E + P)))
  rcases max_cases K (E + P) with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rcases max_cases 0 (K - (E + P)) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h] <;> linarith

end NlTax.Theorems.Eigenwoningschuld
