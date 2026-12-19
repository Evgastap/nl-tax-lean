import NlTax.Box1.Inkomensvoorzieningen

/-!
# Theorems: lijfrente, reserveringsruimte, surrender and revisierente in 2026

Results about `NlTax.Inkomensvoorzieningen` (Wet IB 2001 art. 3.107a, 3.124 to 3.133, 3.137, 10a.25;
AWR art. 30i) with the 2026 figures (`p2026`, `ruimte2026`). `J x v` in a docstring is the
jaarruimte 2026 for last year's income `x` and a pension reduction `v`.

In this file
1. Jaarruimte: what a euro more income adds, why 2026 gives less than 2025, what pension build-up
   costs, and why an age-dependent premium costs more below 50.
2. Reserveringsruimte: the highest deduction, the ten-year limit and the order of use.
3. Entrepreneurs who stop: the age steps and the Belastingdienst's reading of the maximum.
4. Premiums that were not deducted: the € 2.269 per year and the tax paid twice above it.
5. Surrender and revisierente: the € 5.513 cliff in what is left after tax, other broken
   conditions, the counter-proof and its ten-year limit, long-term disability, and a pension
   catch-up premium paid later.

Left out
* Partners: nothing here is shared between partners (art. 2.17 lid 5), so there are no partner
  results.
* Heffingskortingen and premiums volksverzekeringen; `netto_afkoop_2026` is about the income tax of
  the box 1 table only (in the top bracket the premiums do not change).

Open legal questions the results rest on (model choices of the module)
* The counter-proof looks at calendar years: a contract of 2016 passes in 2026, also one made on
  1 January 2016 (`revisierenteMetTegenbewijs`, used in `tegenbewijs_klif_na_tien_jaar`).
* Interest per quarter, as in the official tool; UR AWR art. 31 counts days (`renteTotEindjaar`,
  used in the three counter-proof results).
* Premiums of before 2001 count up to € 2.269 (`nietAfgetrokkenInAanmerking`).
* The belastingrente of 2027 and later years stays at 5% (`belastingrentepercentage`). No result
  depends on it: the 2027 example of `tegenbewijs_klif_na_tien_jaar` is 20% whatever the interest.
* A year with income below the franchise counts at that income in the disability limit
  (`grensAfkoopArbeidsongeschikt`, used in `arbeidsongeschikt_geen_klif`).
* The return on the excess premium stays out when a pension is improved afterwards
  (`negatieveUitgavenBijPensioenverbetering`, used in `inhaalpremie_terugname`).

Findings
* "Surrendering a larger lijfrente always leaves more": false just above € 5.513. In the top
  bracket, with the 20% revisierente, a surrender of any value between € 5.513 and about € 9.128
  leaves less than one of € 5.513 (`netto_afkoop_2026`).
* "Fiscale informatie 2026" par. 15.2.3 takes earlier provisions off the staking profit instead of
  the maximum. That allows too much when the profit is above the maximum and above the provisions,
  and too little when both are below the maximum (`staking_lezing_fiscale_informatie`).
* "The counter-proof always helps": false for an old lijfrente without growth
  (`tegenbewijs_bovengrens`).
-/

namespace NlTax.Theorems.Inkomensvoorzieningen

open NlTax NlTax.Box1 NlTax.Inkomensvoorzieningen

/-! ## Helpers -/

/-- The jaarruimte with its definition written out, for a taxpayer below the age limit. -/
lemma jaarruimte_uitgeschreven (r : Ruimteparameters) (x v : Euro) :
    jaarruimte r true x v =
      max 0 (r.percentage * max 0 (min x r.maximumInkomen - r.franchise) - v) := by
  simp [jaarruimte, premiegrondslag, verminderdTotNihil]

/-- Every maximum premium percentage of Wet LB 1964 art. 38r is above nil. -/
lemma maximumpercentage_positief (leeftijd : ℕ) : 0 < maximumpercentagePremie leeftijd := by
  unfold maximumpercentagePremie pct
  split_ifs <;> norm_num

/-- The maximum premium percentage is below 30% exactly for ages below 50. -/
lemma maximumpercentage_onder_30 (leeftijd : ℕ) :
    maximumpercentagePremie leeftijd < pct 30 ↔ leeftijd < 50 := by
  unfold maximumpercentagePremie pct
  split_ifs <;> constructor <;> intro h <;>
    first | omega | (norm_num at h; done) | norm_num

/-- The reduction of an age-dependent premium: 30% over the maximum percentage for the age, per euro
of premium. -/
lemma vermindering_leeftijdspremie (r : Ruimteparameters) (leeftijd : ℕ) {grondslag : Euro}
    (hg : grondslag ≠ 0) (premie : Euro) :
    verminderingRegeling r (.leeftijdsafhankelijkePremie leeftijd grondslag premie) =
      pct 30 / maximumpercentagePremie leeftijd * premie := by
  have h := (maximumpercentage_positief leeftijd).ne'
  simp only [verminderingRegeling, premiepercentagePensioen]
  field_simp
  ring

/-- Box 1 tax in the top bracket of 2026 (art. 2.10 lid 1, third row). -/
lemma belasting_topschijf {x : Euro} (h : 78426 < x) :
    belastingWerkEnWoning tarief2026 x = 18001 + pct 49.50 * (x - 78426) := by
  unfold belastingWerkEnWoning
  split_ifs <;> norm_num [tarief2026, pct] at * <;> linarith

/-- The interest up to the end of 2026 is at most 45,0025% for any premium of 2016 or later
(AWR art. 30fc lid 2, 30hb). -/
lemma rente_tot_2026 {premiejaar : ℕ} (h : 2016 ≤ premiejaar) :
    renteTotEindjaar premiejaar 2026 ≤ pct 45.0025 := by
  rcases le_or_gt 2026 premiejaar with h1 | h1
  · simp [renteTotEindjaar, h1]; norm_num [pct]
  · interval_cases premiejaar <;> decide +kernel

/-- A lijfrente of at most € 5.513, alone at its provider and not yet paying: a surrender is an
ordinary payment, without negatieve uitgaven (art. 3.133 lid 2 d). -/
lemma afkoop_klein {v : Euro} (h : v ≤ 5513) :
    Afkoop.termijn p2026 { waarde := v } = max 0 v ∧
      Afkoop.negatieveUitgaven p2026 { waarde := v } = 0 := by
  have hk : Afkoop.isKlein p2026 { waarde := v } := ⟨rfl, h⟩
  unfold Afkoop.termijn Afkoop.negatieveUitgaven
  rw [ite_eq_left hk, ite_eq_left hk]
  simp [belasteTermijn, verminderdTotNihil]

/-- Above € 5.513 at the provider: negatieve uitgaven over the whole value, nothing as an ordinary
payment (art. 3.133 lid 2 d, 3.137). -/
lemma afkoop_groot {v totaal : Euro} (h : 5513 < totaal) :
    Afkoop.termijn p2026 { waarde := v, waardeBijAanbieder := totaal } = 0 ∧
      Afkoop.negatieveUitgaven p2026 { waarde := v, waardeBijAanbieder := totaal } = max 0 v := by
  have hk : ¬ Afkoop.isKlein p2026 { waarde := v, waardeBijAanbieder := totaal } :=
    fun h' => absurd h'.2 (not_le.mpr h)
  unfold Afkoop.termijn Afkoop.negatieveUitgaven
  rw [ite_eq_right hk, ite_eq_right hk]
  simp [verminderdTotNihil]

/-- What a taxpayer keeps of the surrender of one lijfrente: its value, minus the extra box 1 tax
on top of other box 1 income `inkomen`, minus the revisierente of 20% (no counter-proof). -/
@[modelkeuze "hulpfunctie: netto na box 1-tabel en 20% revisierente, zonder kortingen, tegenbewijs"]
def nettoAfkoop (inkomen : Euro) (a : Afkoop) : Euro :=
  a.waarde
    - (belastingWerkEnWoning tarief2026
        (inkomen + (a.termijn p2026 + a.negatieveUitgaven p2026))
      - belastingWerkEnWoning tarief2026 inkomen)
    - revisierente (a.negatieveUitgaven p2026)

/-- The room for a stakingslijfrente as «Fiscale informatie 2026» par. 15.2.3 describes it: «Van de
omgezette stakingswinst moet u de volgende bedragen aftrekken», «Het bedrag dat overblijft mag u
aftrekken», «Hiervoor geldt wel een maximum». So the provisions come off the profit, and the maximum
applies to what is left. -/
@[modelkeuze "lezing van Fiscale informatie 2026 par. 15.2.3, alleen ter vergelijking met de wet"]
def ruimteVolgensFiscaleInformatie (p : Parameters) (s : Staking)
    (stakingswinst voorzieningen : Euro) : Euro :=
  min (max 0 (stakingswinst - voorzieningen)) (maximumStakingslijfrente p s)

/-! ## Jaarruimte -/

/-- A euro more income last year never costs jaarruimte and adds at most 30 cents; there is no
cliff. Between € 19.172 and € 137.800 it adds exactly 30 cents if there is no pension build-up.
For `x ≤ y`: `0 ≤ J y v − J x v ≤ 30% · (y − x)`, with equality on the right for
`19.172 ≤ x ≤ y ≤ 137.800` and `v = 0` (art. 3.127 lid 1 and 3). -/
theorem jaarruimte_per_euro_inkomen :
    (∀ x y v : Euro, x ≤ y →
      0 ≤ jaarruimte ruimte2026 true y v - jaarruimte ruimte2026 true x v ∧
        jaarruimte ruimte2026 true y v - jaarruimte ruimte2026 true x v ≤ pct 30 * (y - x)) ∧
    ∀ x y : Euro, 19172 ≤ x → x ≤ y → y ≤ 137800 →
      jaarruimte ruimte2026 true y 0 - jaarruimte ruimte2026 true x 0 = pct 30 * (y - x) := by
  simp only [jaarruimte_uitgeschreven, ruimte2026, pct]
  constructor
  · intro x y v h
    simp only [max_def, min_def]
    split_ifs <;> constructor <;> norm_num at * <;> linarith
  · intro x y hx hxy hy
    rw [min_eq_left hy, min_eq_left (hxy.trans hy),
      max_eq_right (by linarith : (0 : ℚ) ≤ y - 19172),
      max_eq_right (by linarith : (0 : ℚ) ≤ x - 19172), max_eq_right (by norm_num; linarith),
      max_eq_right (by norm_num; linarith)]
    ring

/-- With the same income and pension, everyone who has any jaarruimte in 2026 has € 209,10 less
than under the 2025 figures: the maximum income stayed € 137.800 while the franchise rose by € 697.
Nobody has more: for every income `x` and reduction `v ≥ 0` the 2025 figures give 0 to € 209,10
more, and exactly € 209,10 more when `J x v > 0` (art. 3.127 lid 3). -/
theorem jaarruimte_2026_lager_dan_2025 (onderLeeftijdsgrens : Bool) (x : Euro) {v : Euro}
    (hv : 0 ≤ v) :
    (0 ≤ jaarruimte ruimte2025 onderLeeftijdsgrens x v
        - jaarruimte ruimte2026 onderLeeftijdsgrens x v ∧
      jaarruimte ruimte2025 onderLeeftijdsgrens x v
        - jaarruimte ruimte2026 onderLeeftijdsgrens x v ≤ 209.1) ∧
    (0 < jaarruimte ruimte2026 onderLeeftijdsgrens x v →
      jaarruimte ruimte2025 onderLeeftijdsgrens x v
        - jaarruimte ruimte2026 onderLeeftijdsgrens x v = 209.1) := by
  cases onderLeeftijdsgrens
  · simp [jaarruimte]; norm_num
  · simp only [jaarruimte_uitgeschreven, ruimte2025, ruimte2026, pct, max_def, min_def]
    split_ifs <;> constructor <;> (try constructor) <;> norm_num at * <;> intros <;> linarith

/-- Not every euro of pension build-up costs a euro of jaarruimte: a euro of premium in a new scheme
costs € 1, a euro of yearly pension growth (factor A) in an old scheme € 6,27, and a euro of
nettopensioen premium almost € 2 (art. 3.127 lid 4, 10a.25 lid 1, 5.16 lid 4). -/
theorem prijs_pensioenopbouw (premie aangroei nettopremie : Euro) :
    verminderingPensioenopbouw ruimte2026 [.vlakkePremie premie, .oudeRegeling aangroei] nettopremie
      = premie + 6.27 * aangroei + 200 / 101 * nettopremie := by
  simp only [verminderingPensioenopbouw, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    verminderingRegeling, ruimte2026, tarief2026, pct]
  norm_num
  ring

/-- In a scheme with an age-dependent premium, below age 50 every euro of pension premium costs more
than one euro of jaarruimte, and from 50 on less. The size of the pensioengrondslag does not matter.
Per euro of premium the reduction is 30% divided by the maximum percentage for the age (for example
150/143 at 45 to 49 and 30/31 at 50 to 54), for any pensioengrondslag above nil (art. 10a.25 lid 2,
Wet LB 1964 art. 38r lid 1). -/
theorem leeftijdspremie_per_euro (r : Ruimteparameters) (leeftijd : ℕ) {grondslag premie : Euro}
    (hg : grondslag ≠ 0) (hp : 0 < premie) :
    verminderingRegeling r (.leeftijdsafhankelijkePremie leeftijd grondslag premie)
        = pct 30 / maximumpercentagePremie leeftijd * premie ∧
      (premie < verminderingRegeling r (.leeftijdsafhankelijkePremie leeftijd grondslag premie) ↔
        leeftijd < 50) := by
  rw [vermindering_leeftijdspremie r leeftijd hg, ← maximumpercentage_onder_30]
  have h := maximumpercentage_positief leeftijd
  refine ⟨rfl, ?_⟩
  rw [div_mul_eq_mul_div, lt_div_iff₀ h, mul_comm (pct 30)]
  exact mul_lt_mul_iff_right₀ hp

/-! ## Reserveringsruimte -/

/-- Nobody can deduct more than € 78.341,40 of ordinary lijfrente premium in 2026, however much
unused ruimte there is: at most € 35.588,40 of jaarruimte and € 42.753 of reserveringsruimte. With
an income of € 137.800, no pension and enough unused ruimte this maximum is reached (art. 3.127
lid 1 to 3). -/
theorem hoogste_lijfrenteaftrek_2026 :
    (∀ (premie x v : Euro) (b : Bool) (onbenut : BedragPerJaar), 0 ≤ v →
      aftrekbareLijfrentepremie premie (jaarruimte ruimte2026 b x v)
        (reserveringsruimte p2026 2026 onbenut) ≤ 78341.4) ∧
    aftrekbareLijfrentepremie 78341.4 (jaarruimte ruimte2026 true 137800 0)
      (reserveringsruimte p2026 2026 [(2024, 20000), (2025, 22753)]) = 78341.4 := by
  constructor
  · intro premie x v b onbenut hv
    have h1 := maximale_jaarruimte.1 b x v hv
    have h2 : reserveringsruimte p2026 2026 onbenut ≤ 42753 := min_le_left _ _
    refine (min_le_right _ _).trans ?_
    norm_num at h1 ⊢
    linarith
  · decide +kernel

/-- Unused jaarruimte can be used for ten years and is then lost: that of 2016 counts in 2026 and is
gone in 2027.
Unused ruimte `x` of year `y` gives `min 42.753 x` in year `y + 10` and nil in year `y + 11`
(art. 3.127 lid 2; the 2026 maximum is used for every year). -/
theorem onbenutte_ruimte_vervalt (y : ℕ) (x : Euro) :
    reserveringsruimte p2026 (y + 10) [(y, x)] = min 42753 x ∧
      reserveringsruimte p2026 (y + 11) [(y, x)] = 0 := by
  constructor
  · simp [reserveringsruimte, binnenTienJaar, som, p2026]
  · simp [reserveringsruimte, binnenTienJaar, som, p2026]

/-- Using this year's jaarruimte before an old reserve can throw ruimte away. With `x` unused since
2016, a jaarruimte of `x` and a premium of `x` in 2026, taking the reserve first leaves ruimte `x`
for 2027, and taking the jaarruimte first leaves nothing; the deduction in 2026 is the same. For
`0 ≤ x ≤ 42.753`, with the 2026 maximum in 2027 (art. 3.127 lid 2). -/
theorem jaarruimte_eerst_verliest {x : Euro} (h0 : 0 ≤ x) (h1 : x ≤ 42753) :
    let onbenut : BedragPerJaar := [(2016, x)]
    let reserve := reserveringsruimte p2026 2026 onbenut
    let aftrek := aftrekbareLijfrentepremie x x reserve
    let ruimte2027 (uitReserve : Euro) := reserveringsruimte p2026 2027
      (onbenutVolgendJaar 2026 onbenut uitReserve (onbenutteJaarruimte x aftrek uitReserve))
    aftrek = x ∧ ruimte2027 (uitReserveringsruimte x reserve) = x ∧ ruimte2027 0 = 0 := by
  have hr : reserveringsruimte p2026 2026 [(2016, x)] = x := by
    simp [reserveringsruimte, binnenTienJaar, som, p2026, h1]
  have ha : aftrekbareLijfrentepremie x x x = x := by
    simp [aftrekbareLijfrentepremie, h0]
  simp only [hr, ha]
  refine ⟨trivial, ?_, ?_⟩
  · simp [uitReserveringsruimte, onbenutteJaarruimte, verminderdTotNihil, onbenutVolgendJaar,
      gebruikOudsteEerst, binnenTienJaar, reserveringsruimte, som, p2026, h0, h1]
  · simp [onbenutteJaarruimte, verminderdTotNihil, onbenutVolgendJaar, gebruikOudsteEerst,
      binnenTienJaar, reserveringsruimte, som, p2026, h0]

/-! ## Entrepreneurs who stop -/

/-- With an AOW age of 67, the most staking profit an entrepreneur can turn into a lijfrente rises
by € 143.713 when he turns 52 and by € 287.422 when he turns 62. Payments that start at once give
the middle maximum at any age below 62.
Maxima 2026: € 143.732 below 52, € 287.445 from 52, € 574.867 from 62 (art. 3.129 lid 2; ages in
months, no disability, no death). -/
theorem staking_leeftijdssprong (s : Staking) (haow : s.aowLeeftijd = 67 * 12)
    (ha : s.arbeidsongeschikt = false) (ho : s.overlijden = false) :
    (s.dadelijkIngaand = false →
      maximumStakingslijfrente p2026 s =
        if s.leeftijd < 52 * 12 then 143732 else if s.leeftijd < 62 * 12 then 287445 else 574867) ∧
    (s.dadelijkIngaand = true → s.leeftijd < 62 * 12 →
      maximumStakingslijfrente p2026 s = 287445) := by
  constructor
  · intro hd
    simp only [maximumStakingslijfrente, haow, ha, ho, hd, p2026, or_false, Bool.false_eq_true]
    split_ifs <;> first | rfl | omega
  · intro hd hl
    simp only [maximumStakingslijfrente, haow, ha, ho, hd, p2026, or_false, or_true, ite_true,
      Bool.false_eq_true]
    rw [ite_eq_right (by omega)]

/-- FINDING: following «Fiscale informatie 2026» par. 15.2.3, an entrepreneur with earlier
provisions deducts too much exactly when the staking profit is above the maximum and above those
provisions, by at most the provisions, and too little exactly when a profit above nil and the
provisions are both below the maximum. Under the law the provisions cost nothing while profit and
provisions together stay within the maximum.
For profit `w ≥ 0` and provisions `v ≥ 0`, with `M` the maximum of art. 3.129 lid 2 (art. 3.129
lid 1 and 3). -/
theorem staking_lezing_fiscale_informatie (s : Staking) {w v : Euro} (hw : 0 ≤ w) (hv : 0 ≤ v) :
    let M := maximumStakingslijfrente p2026 s
    (w + v ≤ M → ruimteStakingslijfrente p2026 s w v = w) ∧
      (ruimteStakingslijfrente p2026 s w v < ruimteVolgensFiscaleInformatie p2026 s w v ↔
        0 < v ∧ M < w ∧ v < w) ∧
      ruimteVolgensFiscaleInformatie p2026 s w v ≤ ruimteStakingslijfrente p2026 s w v + v ∧
      (ruimteVolgensFiscaleInformatie p2026 s w v < ruimteStakingslijfrente p2026 s w v ↔
        0 < v ∧ 0 < w ∧ w < M ∧ v < M) := by
  intro M
  have hM : 0 < M := by
    show 0 < maximumStakingslijfrente p2026 s
    unfold maximumStakingslijfrente
    split_ifs <;> norm_num [p2026]
  simp only [ruimteStakingslijfrente, ruimteVolgensFiscaleInformatie, ← show M =
    maximumStakingslijfrente p2026 s from rfl]
  refine ⟨fun h => ?_, ⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩, ?_,
    ⟨fun h => ?_, fun ⟨h1, h2, h3, h4⟩ => ?_⟩⟩
  · rw [min_eq_left (by linarith), max_eq_right hw]
  · refine ⟨?_, ?_, ?_⟩ <;> by_contra hc <;> push Not at hc <;>
      simp only [max_def, min_def] at h <;> split_ifs at h <;> linarith
  · simp only [max_def, min_def]
    split_ifs <;> linarith
  · simp only [max_def, min_def]
    split_ifs <;> linarith
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc <;> push Not at hc <;>
      simp only [max_def, min_def] at h <;> split_ifs at h <;> linarith
  · simp only [max_def, min_def]
    split_ifs <;> linarith

/-! ## Premiums that were not deducted -/

/-- Not deducted premiums are worth more when spread over more years, because the € 2.269 limit is
per year: € 4.538 paid in one year counts for € 2.269, the same amount split over two years for all
€ 4.538.
For premium years from 2010 and `a, b ≥ 0`: the saldo of `a + b` in one year is at most that of `a`
and `b` in two years (art. 3.107a lid 2). -/
theorem saldo_spreiden {jaar jaar1 jaar2 : ℕ} (h : 2010 ≤ jaar) (h1 : 2010 ≤ jaar1)
    (h2 : 2010 ≤ jaar2) {a b : Euro} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    nietAfgetrokkenInAanmerking jaar (a + b)
        ≤ nietAfgetrokkenInAanmerking jaar1 a + nietAfgetrokkenInAanmerking jaar2 b ∧
      saldoNietAfgetrokken [(2024, 4538)] = 2269 ∧
      saldoNietAfgetrokken [(2024, 2269), (2025, 2269)] = 4538 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  simp only [nietAfgetrokkenInAanmerking, maximumNietAfgetrokken,
    show ¬ (2001 ≤ jaar ∧ jaar ≤ 2009) by omega, show ¬ (2001 ≤ jaar1 ∧ jaar1 ≤ 2009) by omega,
    show ¬ (2001 ≤ jaar2 ∧ jaar2 ≤ 2009) by omega, ite_false]
  simp only [min_def]
  split_ifs <;> linarith

/-- A premium that was not deducted counts in full when it was paid in 2009, but only up to € 2.269
when it was paid in 2010. Of € 10.000, € 7.731 more is taxed later if it was paid in 2010. Paid in
2000 it also counts only up to € 2.269, by the model's reading of the text.
For `x ≥ 2.269`: the 2009 amount is the 2010 amount plus `x − 2.269` (art. 3.107a lid 2, 10a.6
lid 1). -/
theorem saldo_klif_2010 :
    (∀ x : Euro, 2269 ≤ x →
      nietAfgetrokkenInAanmerking 2009 x = nietAfgetrokkenInAanmerking 2010 x + (x - 2269)) ∧
    nietAfgetrokkenInAanmerking 2009 10000 - nietAfgetrokkenInAanmerking 2010 10000 = 7731 ∧
    nietAfgetrokkenInAanmerking 2000 10000 = 2269 := by
  refine ⟨fun x hx => ?_, by decide +kernel, by decide +kernel⟩
  simp [nietAfgetrokkenInAanmerking, maximumNietAfgetrokken, min_eq_right hx]

/-- The part of a premium above your room that is more than € 2.269 in a year is taxed twice: it was
not deducted, and it is taxed again when it is paid out.
A premium `P` paid in 2010 or later with `R` of jaarruimte and reserveringsruimte together, paid out
later in payments that add up to `P` (no return): the taxed payments are the deduction plus
`max 0 (P − R − 2.269)` (art. 3.107a, 3.124 lid 1 a, 3.127). -/
theorem dubbele_belasting_boven_ruimte {jaar : ℕ} (hj : 2010 ≤ jaar) {premie ruimte reserve : Euro}
    (hp : 0 ≤ premie) (hr : 0 ≤ ruimte + reserve) (termijnen : List Euro)
    (ht : ∀ t ∈ termijnen, 0 ≤ t) (hs : termijnen.sum = premie) :
    let aftrek := aftrekbareLijfrentepremie premie ruimte reserve
    (belasteTermijnen (saldoNietAfgetrokken [(jaar, premie - aftrek)]) termijnen).sum
      = aftrek + max 0 (premie - (ruimte + reserve) - 2269) := by
  intro aftrek
  have haftrek : aftrek = min premie (ruimte + reserve) := rfl
  have hnul : 0 ≤ premie - aftrek := by
    rw [haftrek]; linarith [min_le_left premie (ruimte + reserve)]
  have hsaldo : saldoNietAfgetrokken [(jaar, premie - aftrek)] = min (premie - aftrek) 2269 := by
    simp [saldoNietAfgetrokken, nietAfgetrokkenInAanmerking, maximumNietAfgetrokken,
      show ¬ (2001 ≤ jaar ∧ jaar ≤ 2009) by omega]
  rw [hsaldo, totaal_belaste_termijnen termijnen _ ht (le_min hnul (by norm_num)), hs, haftrek]
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-! ## Surrender and revisierente -/

/-- FINDING: in the top bracket a surrender of just over € 5.513 leaves you less than one of
€ 5.513, and that stays so until about € 9.128.
With other box 1 income above € 78.426, one lijfrente, no payment yet and everything deducted: up to
€ 5.513 you keep 50,5% of the value, above it 30,5% of all of it (49,5% income tax and 20%
revisierente). So for `v > 5.513` you keep less than at € 5.513 exactly when `v < 556.813/61`
(≈ 9.128,08). Before credits, and without the counter-proof, which can lower the 20% for a contract
of 2016 or later (art. 3.133 lid 2 d, 2.10 lid 1; AWR art. 30i lid 2). -/
theorem netto_afkoop_2026 {inkomen : Euro} (hi : 78426 < inkomen) :
    (∀ v : Euro, 0 ≤ v → v ≤ 5513 → nettoAfkoop inkomen { waarde := v } = pct 50.5 * v) ∧
    (∀ v : Euro, 5513 < v → nettoAfkoop inkomen { waarde := v } = pct 30.5 * v) ∧
    ∀ v : Euro, 5513 < v →
      (nettoAfkoop inkomen { waarde := v } < nettoAfkoop inkomen { waarde := 5513 } ↔
        v < 556813 / 61) := by
  have klein : ∀ v : Euro, 0 ≤ v → v ≤ 5513 →
      nettoAfkoop inkomen { waarde := v } = pct 50.5 * v := by
    intro v h0 h1
    simp only [nettoAfkoop, (afkoop_klein h1).1, (afkoop_klein h1).2, max_eq_right h0, add_zero,
      revisierente, mul_zero]
    rw [belasting_topschijf (by linarith), belasting_topschijf hi]
    norm_num [pct]; ring
  have groot : ∀ v : Euro, 5513 < v → nettoAfkoop inkomen { waarde := v } = pct 30.5 * v := by
    intro v h1
    simp only [nettoAfkoop, (afkoop_groot (v := v) h1).1, (afkoop_groot (v := v) h1).2,
      max_eq_right (by linarith : (0 : ℚ) ≤ v), zero_add, revisierente]
    rw [belasting_topschijf (by linarith), belasting_topschijf hi]
    norm_num [pct]; ring
  refine ⟨klein, groot, fun v hv => ?_⟩
  rw [groot v hv, klein 5513 (by norm_num) le_rfl]
  unfold pct
  constructor <;> intro h <;> linarith

/-- A small lijfrente loses the exemption because of what else you have at the same provider: the
test adds up all lijfrenten there that have not started to pay.
A lijfrente worth `v ≤ 5.513`, fully deducted, costs no revisierente when it is the only one at its
provider, and 20% of `v` when the others there bring the total above € 5.513 (2026; art. 3.133 lid 2
d, 3.126a lid 5, AWR art. 30i lid 2). -/
theorem afkoop_per_aanbieder {v andere : Euro} (h0 : 0 ≤ v) (h1 : v ≤ 5513)
    (h2 : 5513 < v + andere) :
    revisierente (Afkoop.negatieveUitgaven p2026 { waarde := v }) = 0 ∧
      revisierente (Afkoop.negatieveUitgaven p2026
        { waarde := v, waardeBijAanbieder := v + andere }) = pct 20 * v := by
  rw [(afkoop_klein h1).2, (afkoop_groot h2).2, max_eq_right h0]
  simp [revisierente]

/-- Breaking the conditions without a surrender, for example by pledging the lijfrente, is never
taxed on less than a surrender, and it is taxed on all premiums paid when the lijfrente has lost
value.
Before any payment: what a surrender adds to box 1 (value minus saldo, as an ordinary payment or as
negatieve uitgaven) and its negatieve uitgaven (nil for a small one) are at most `max waarde
premies`, which is the premiums paid when the value is lower (art. 3.133 lid 2 d, 3.137 lid 1
and 2). -/
theorem verpanden_niet_goedkoper_dan_afkopen (p : Parameters) (a : Afkoop) (betaaldePremies : Euro)
    (hw : 0 ≤ a.waarde) (hs : 0 ≤ a.saldo) :
    a.termijn p + a.negatieveUitgaven p
        ≤ negatieveUitgavenGeenAfkoop a.waarde betaaldePremies true ∧
      a.negatieveUitgaven p ≤ negatieveUitgavenGeenAfkoop a.waarde betaaldePremies true ∧
      (a.waarde ≤ betaaldePremies →
        negatieveUitgavenGeenAfkoop a.waarde betaaldePremies true = betaaldePremies) := by
  have hbox1 : a.termijn p + a.negatieveUitgaven p ≤ a.waarde := by
    rw [afkoop_belast_bedrag]
    unfold verminderdTotNihil
    exact max_le hw (by linarith)
  have htermijn : 0 ≤ a.termijn p := by
    unfold Afkoop.termijn belasteTermijn verminderdTotNihil
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hmax : a.waarde ≤ negatieveUitgavenGeenAfkoop a.waarde betaaldePremies true := by
    simp only [negatieveUitgavenGeenAfkoop, ite_true]
    exact le_max_left _ _
  refine ⟨hbox1.trans hmax, by linarith, fun h => ?_⟩
  simp [negatieveUitgavenGeenAfkoop, max_eq_right h]

/-- Waiting one year can cost you the counter-proof: it can be used up to ten calendar years after
the year of the contract and not after that.
In year `c + 10` the revisierente is the lower of 20% and the counter-proof; in year `c + 11` it is
always 20%. Example: a lijfrente of 2016 worth € 50.000, with € 4.000 a year deducted from 2016 to
2025, costs € 5.200 in 2026 and € 10.000 in 2027 (AWR art. 30i lid 2 and 3). Model choice: the
test is per calendar year; by the text a contract of 1 January `c` is too old in `c + 10`. -/
theorem tegenbewijs_klif_na_tien_jaar :
    (∀ (negatief bewijs : Euro) (c : ℕ),
      revisierenteMetTegenbewijs negatief bewijs c (c + 10) = min (revisierente negatief) bewijs ∧
        revisierenteMetTegenbewijs negatief bewijs c (c + 11) = revisierente negatief) ∧
    let aftrek : BedragPerJaar := (List.range' 2016 10).map fun jaar => (jaar, 4000)
    revisierenteMetTegenbewijs 50000 (tegenbewijs aftrek 2026) 2016 2026 = 5200 ∧
      revisierenteMetTegenbewijs 50000 (tegenbewijs aftrek 2027) 2016 2027 = 10000 := by
  constructor
  · intro negatief bewijs c
    constructor
    · simp [revisierenteMetTegenbewijs]
    · simp only [revisierenteMetTegenbewijs, ite_eq_right (show ¬ c + 11 ≤ c + 10 by omega)]
  · decide +kernel

/-- What the counter-proof costs per euro of premium, for a surrender in 2026: from just over
22,5 cents for a premium of 2016 down to 1,25 cents for one of 2025 and nothing for one of 2026
(half the interest from 1 July after the premium year, before rounding down per year; AWR art. 30i
lid 3, 30fc lid 2). Model choice: interest per quarter, as in the official tool. -/
theorem tegenbewijs_per_premiejaar_2026 :
    (List.range' 2016 11).map (fun jaar => pct 50 * renteTotEindjaar jaar 2026)
      = [pct 22.50125, pct 20.50125, pct 18.50125, pct 16.50125, pct 15, pct 13, pct 11,
        pct 7.625, pct 4.125, pct 1.25, 0] := by
  decide +kernel

/-- FINDING: the counter-proof does not always help. A lijfrente of € 10.000 deducted in 2016 that
has not grown would cost € 2.250 by the counter-proof, more than the 20% (€ 2.000).
For a surrender in 2026 the counter-proof is at most 22,50125% of the premiums deducted since 2016.
So it is at most the 20% whenever the negatieve uitgaven (the value, if every premium was deducted)
are at least 1,1250625 times those premiums (AWR art. 30i lid 2 and 3; interest per quarter). -/
theorem tegenbewijs_bovengrens (aftrek : BedragPerJaar)
    (h : ∀ b ∈ aftrek, 2016 ≤ b.1 ∧ 0 ≤ b.2) :
    tegenbewijs aftrek 2026 ≤ pct 22.50125 * som aftrek ∧
      (∀ negatief : Euro, 1.1250625 * som aftrek ≤ negatief →
        tegenbewijs aftrek 2026 ≤ revisierente negatief) ∧
      revisierente 10000 < tegenbewijs [(2016, 10000)] 2026 := by
  have grens : tegenbewijs aftrek 2026 ≤ pct 22.50125 * som aftrek := by
    induction aftrek with
    | nil => simp [tegenbewijs, som]
    | cons b rest ih =>
      have hb := h b (by simp)
      have hrest := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
      have hf := Int.floor_le (pct 50 * b.2 * renteTotEindjaar b.1 2026)
      have hr : pct 50 * b.2 * renteTotEindjaar b.1 2026 ≤ pct 22.50125 * b.2 := by
        have := mul_le_mul_of_nonneg_left (rente_tot_2026 hb.1) hb.2
        unfold pct at this ⊢; norm_num at this ⊢; linarith
      simp only [tegenbewijs, som, heleEuroOmlaag, List.map_cons, List.sum_cons] at hrest ⊢
      linarith
  refine ⟨grens, fun negatief hn => ?_, by decide +kernel⟩
  unfold revisierente
  unfold pct at grens ⊢
  norm_num at grens hn ⊢
  linarith

/-- A long-term disabled person can take at least € 51.440 and at most € 137.800 out of a lijfrente
in 2026 without revisierente. Above the limit every euro costs 20 cents: there is no cliff as with
the small surrender.
The limit is above € 51.440 exactly when the incomes of the two years before, each up to
€ 137.800, add up to more than € 102.880 (art. 3.133 lid 9 c, AWR art. 30i lid 2). Model choice,
only for this "exactly when": a year with income below the franchise counts at that income. -/
theorem arbeidsongeschikt_geen_klif (inkomenVorigJaar inkomenTweeJaarTerug : Euro) :
    let grens := grensAfkoopArbeidsongeschikt p2026 inkomenVorigJaar inkomenTweeJaarTerug
    (51440 ≤ grens ∧ grens ≤ 137800) ∧
      (51440 < grens ↔ 102880 < min inkomenVorigJaar 137800 + min inkomenTweeJaarTerug 137800) ∧
      (∀ ontvangen ≤ grens, revisierente (negatieveUitgavenArbeidsongeschikt ontvangen grens) = 0) ∧
      ∀ extra : Euro, 0 ≤ extra →
        revisierente (negatieveUitgavenArbeidsongeschikt (grens + extra) grens)
          = pct 20 * extra := by
  intro grens
  have hg : grens =
      max 51440 ((min inkomenVorigJaar 137800 + min inkomenTweeJaarTerug 137800) / 2) := rfl
  have h1 := min_le_right inkomenVorigJaar 137800
  have h2 := min_le_right inkomenTweeJaarTerug 137800
  refine ⟨⟨by rw [hg]; exact le_max_left _ _, by rw [hg]; exact max_le (by norm_num) (by linarith)⟩,
    ?_, fun ontvangen ho => ?_, fun extra he => ?_⟩
  · rw [hg, lt_max_iff]
    constructor
    · rintro (h | h) <;> linarith
    · intro h; right; linarith
  · simp [revisierente, negatieveUitgavenArbeidsongeschikt, voorZoverMeerDan, ho]
  · simp [revisierente, negatieveUitgavenArbeidsongeschikt, voorZoverMeerDan, he]

/-- If you used your whole jaarruimte and your employer later pays a catch-up premium into a scheme
with an age-dependent premium, part of your deduction comes back as income, and revisierente is due
on it. Below 50 that is more than the catch-up premium itself.
As long as some jaarruimte is left after the recalculation, every euro of catch-up premium gives
30% / (maximum percentage for the age) of negatieve uitgaven, for example 150/143 at 45 to 49 and
3/4 from 65 (art. 3.133 lid 2 k, 10a.25 lid 2; the return is left out, as in KG:070:2025:5). -/
theorem inhaalpremie_terugname (r : Ruimteparameters) (leeftijd : ℕ) {grondslag : Euro}
    (hg : grondslag ≠ 0) (rest : List Pensioenregeling) (b : Bool)
    (inkomen premie inhaalpremie nettopremie : Euro) (hi : 0 ≤ inhaalpremie) :
    let vermindering (premie : Euro) := verminderingPensioenopbouw r
      (.leeftijdsafhankelijkePremie leeftijd grondslag premie :: rest) nettopremie
    0 < jaarruimte r b inkomen (vermindering (premie + inhaalpremie)) →
      negatieveUitgavenBijPensioenverbetering (jaarruimte r b inkomen (vermindering premie))
          (jaarruimte r b inkomen (vermindering (premie + inhaalpremie)))
        = pct 30 / maximumpercentagePremie leeftijd * inhaalpremie := by
  intro vermindering hpos
  have hd : 0 ≤ pct 30 / maximumpercentagePremie leeftijd * inhaalpremie := by
    have := maximumpercentage_positief leeftijd
    unfold pct; positivity
  have hv : vermindering (premie + inhaalpremie) =
      vermindering premie + pct 30 / maximumpercentagePremie leeftijd * inhaalpremie := by
    simp only [vermindering, verminderingPensioenopbouw, List.map_cons, List.sum_cons,
      vermindering_leeftijdspremie r leeftijd hg]
    ring
  cases b
  · simp [jaarruimte] at hpos
  · rw [hv] at hpos ⊢
    simp only [jaarruimte, verminderdTotNihil, ite_true] at hpos ⊢
    have h := (lt_max_iff.mp hpos).resolve_left (lt_irrefl _)
    rw [max_eq_right h.le, max_eq_right (by linarith)]
    unfold negatieveUitgavenBijPensioenverbetering verminderdTotNihil
    rw [max_eq_right (by linarith)]
    ring

end NlTax.Theorems.Inkomensvoorzieningen
