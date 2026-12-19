import NlTax.PersoonsgebondenAftrek

/-!
# Theorems: the persoonsgebonden aftrek in 2026

Results about `NlTax.PersoonsgebondenAftrek` with the 2026 figures (`p2026`), for single people
and full-year partners. The results already next to the definitions are not repeated here: the dip
of the care threshold, the loss of the 40% increase above € 41.123, the 11% point of the gifts and
the cultural increase.

In this file
1. Care costs and income: where the threshold is below its fixed amount, how much a raise can add
   to the deduction, what one euro costs at the limits of the gezinshulp and at € 41.123.
2. Care costs of partners: the joint threshold against two singles, the joint test of the increase.
3. Timing: putting two years of care costs or gifts in one year.
4. Gifts: income against deduction, a periodieke gift against an andere gift, a year without
   income, volunteers.
5. Fixed amounts that differ from the costs: clothing, diets that overlap, the diet table of 2026.

Left out
* The tax that a deduction saves (`NlTax.Inkomstenbelasting` sets it off) and the split between
  partners of art. 2.17.
* Timing assumes the same verzamelinkomen in both years, and that costs and gifts count in the year
  they are paid (art. 6.40).

Open legal questions (choices of `NlTax.PersoonsgebondenAftrek`, used here as they are)
* With a negative verzamelinkomen the 10% maximum of andere giften is nil
  (`giften_in_een_jaar_zonder_inkomen`; for an income of exactly nil it is the law).
* Which diets overlap is for the caller; `dieet_overlap_kost_het_laagste_bedrag` shows what the
  answer is worth.

Findings (claims that are false, each proved false below)
* "More income never gives a higher care deduction": false just above € 9.680, and for partners
  € 19.360 (`zorgaftrek_stijgt_door_dip`); the rise is never more than € 6,28 or € 12,56
  (`meer_inkomen_verhoogt_zorgaftrek_hoogstens_met_dip`).
* "What counts is never more than what was spent": false for extra clothing, where the amount is
  fixed (`kledingforfait_hoger_dan_de_kosten_iff`).
* "Putting the gifts of two years in one year is always better": false when each year's gifts are
  at least 11% of the income (`giften_bundelen_boven_het_maximum`).
* "A volunteer gives the waived allowance and his costs": false, only the higher of the two counts
  as a gift (`vrijwilligersgift_is_het_hoogste`).
-/

namespace NlTax.Theorems.PersoonsgebondenAftrek

open NlTax NlTax.PersoonsgebondenAftrek

/-! ## Helpers -/

/-- The income limit of the increase is € 41.123 in 2026. -/
lemma verhogingsgrens_2026 : p2026.verhogingsgrens = 41123 := by decide +kernel

/-- The gezinshulp threshold is never negative. -/
lemma drempelGezinshulp_nonneg (x : Euro) : 0 ≤ drempelGezinshulp p2026 x := by
  unfold drempelGezinshulp
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- A higher income never lowers the gezinshulp threshold. -/
lemma drempelGezinshulp_mono {x y : Euro} (h : x ≤ y) :
    drempelGezinshulp p2026 x ≤ drempelGezinshulp p2026 y := by
  unfold drempelGezinshulp
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- The threshold for care costs is always more than € 159,72 (1,65% of € 9.680). -/
lemma drempelZorgkosten_meer_dan (partner : Bool) (x : Euro) :
    159.72 < drempelZorgkosten p2026 partner x := by
  cases partner <;> unfold drempelZorgkosten <;> dsimp only <;> split_ifs <;>
    norm_num [p2026, pct] at * <;> linarith

/-- A higher income lowers the threshold for care costs by at most € 6,28, for partners € 12,56. -/
lemma drempelZorgkosten_daalt_hoogstens (partner : Bool) {x y : Euro} (h : x ≤ y) :
    drempelZorgkosten p2026 partner x
      ≤ drempelZorgkosten p2026 partner y + if partner then 12.56 else 6.28 := by
  cases partner <;> unfold drempelZorgkosten <;> dsimp only <;> split_ifs <;>
    norm_num [p2026, pct] at * <;> linarith

/-- Above € 41.123 the threshold for care costs is at least 1,65% of it: € 678,5295. -/
lemma drempelZorgkosten_boven_verhogingsgrens (partner : Bool) {x : Euro} (h : 41123 < x) :
    678.5295 ≤ drempelZorgkosten p2026 partner x := by
  cases partner <;> unfold drempelZorgkosten <;> dsimp only <;> split_ifs <;>
    norm_num [p2026, pct] at * <;> linarith

/-- The increase is never negative. -/
lemma verhogingspercentage_nonneg (h : Huishouden) : 0 ≤ verhogingspercentage p2026 h := by
  unfold verhogingspercentage
  split_ifs <;> norm_num [pct]

/-- A higher income never gives a higher increase. -/
lemma verhogingspercentage_mono (h : Huishouden) {x y : Euro} (hxy : x ≤ y) :
    verhogingspercentage p2026 { h with verzamelinkomen := y }
      ≤ verhogingspercentage p2026 { h with verzamelinkomen := x } := by
  unfold verhogingspercentage
  rw [verhogingsgrens_2026]
  dsimp only
  split_ifs <;> first | (exfalso; linarith) | norm_num [pct]

/-- The deduction for medicines alone: the cost with its increase, above the threshold. -/
lemma aftrekZorgkosten_medicijnen (h : Huishouden) (kosten : Euro) :
    aftrekZorgkosten p2026 h { medicijnen := kosten }
      = voorZoverMeerDan (kosten * (1 + verhogingspercentage p2026 h))
        (drempelZorgkosten p2026 h.partner h.verzamelinkomen) := by
  have hg : extraGezinshulp p2026 h.verzamelinkomen 0 = 0 :=
    max_eq_left (by linarith [drempelGezinshulp_nonneg h.verzamelinkomen])
  unfold aftrekZorgkosten Zorgkosten.naVerhoging Zorgkosten.onderdelenBTotEnMetH
  dsimp only
  rw [hg]
  congr 1
  ring

/-- Gezinshulp alone above € 79.387, while it still gives a deduction: 3% and 5,75% of the income
come off, for any household. -/
lemma aftrek_gezinshulp_hoogste_schijf (h : Huishouden) {x g : Euro} (hx : 79387 < x)
    (hg : pct 8.75 * x ≤ g + 2107.851) :
    aftrekZorgkosten p2026 { h with verzamelinkomen := x } { gezinshulp := g }
      = g + 2107.851 - pct 8.75 * x := by
  have hV : verhogingspercentage p2026 { h with verzamelinkomen := x } = 0 := by
    unfold verhogingspercentage
    rw [verhogingsgrens_2026, ite_eq_left (by dsimp only; linarith)]
  have hD : drempelZorgkosten p2026 h.partner x = pct 5.75 * x - 2107.851 := by
    cases h.partner <;> unfold drempelZorgkosten <;> dsimp only <;> split_ifs <;>
      norm_num [p2026, pct] at * <;> linarith
  have hG : drempelGezinshulp p2026 x = pct 3 * x := by
    unfold drempelGezinshulp
    split_ifs <;> norm_num [p2026] at * <;> linarith
  unfold aftrekZorgkosten Zorgkosten.naVerhoging Zorgkosten.onderdelenBTotEnMetH extraGezinshulp
  dsimp only
  rw [hV, hD, hG]
  unfold voorZoverMeerDan pct at *
  simp only [max_def]
  split_ifs <;> linarith

/-- Andere giften without cultural gifts, for an income of nil or more. -/
lemma aftrekAndereGiften_zonder_cultuur {x : Euro} (hx : 0 ≤ x) (g : Euro) :
    aftrekAndereGiften x g 0
      = min (voorZoverMeerDan g (drempelAndereGiften x)) (pct 10 * x) := by
  unfold aftrekAndereGiften
  rw [max_eq_right (show 0 ≤ pct 10 * x by unfold pct; linarith)]
  simp only [add_zero]

/-- With only periodieke giften the deduction is those gifts, up to € 1.500.000. -/
lemma aftrekGiften_alleen_periodiek (x g : Euro) :
    aftrekGiften p2026 x { periodiek := g } = min g 1500000 := by
  have hd : (60 : ℚ) ≤ drempelAndereGiften x := le_max_left _ _
  have h0 : aftrekAndereGiften x 0 0 = 0 := by
    unfold aftrekAndereGiften voorZoverMeerDan
    rw [max_eq_left (by linarith)]
    exact min_eq_left (add_nonneg (le_max_left _ _) le_rfl)
  norm_num [aftrekGiften, aftrekPeriodiekeGiften, Giften.verhogingAndereGiften,
    Giften.verhogingPeriodiek, h0]
  rfl

/-- With only andere giften and no cultural gifts, `aftrekAndereGiften` is the whole deduction. -/
lemma aftrekGiften_alleen_andere (x g : Euro) :
    aftrekGiften p2026 x { andere := g } = aftrekAndereGiften x g 0 := by
  norm_num [aftrekGiften, aftrekPeriodiekeGiften, Giften.verhogingAndereGiften,
    Giften.verhogingPeriodiek, p2026]

/-- No diet amount of 2026 is negative. -/
lemma dieetbedrag2026_nonneg (d : Dieet) : 0 ≤ dieetbedrag2026 d := by
  cases d <;> norm_num [dieetbedrag2026]

/-! ## 1. Care costs and income -/

/-- The threshold for care costs is lower than for someone with no income at all exactly when the
income is above € 9.680 and below € 166 / 1,65% (about € 10.060,61); partners together: above
€ 19.360 and below € 332 / 1,65% (about € 20.121,21). There 1,65% of the income is less than the
fixed € 166, or € 332 (art. 6.20). -/
theorem zorgdrempel_lager_dan_vast_bedrag_iff (x : Euro) :
    (drempelZorgkosten p2026 false x < 166 ↔ 9680 < x ∧ x < 166 / pct 1.65) ∧
      (drempelZorgkosten p2026 true x < 332 ↔ 19360 < x ∧ x < 332 / pct 1.65) := by
  constructor <;> unfold drempelZorgkosten <;> dsimp only <;> split_ifs <;>
    norm_num [p2026, pct] at * <;>
    first | (intros; linarith) | exact ⟨fun _ => ⟨by linarith, by linarith⟩, fun _ => by linarith⟩

/-- One euro of extra income can raise the care deduction: with € 1.000 of medicines it is
€ 1.234 at an income of € 9.680 and € 1.240,26 at € 9.681, because the threshold falls. For
partners it is € 1.068 at € 19.360 and € 1.080,54 at € 19.361 (art. 6.20). -/
theorem zorgaftrek_stijgt_door_dip :
    aftrekZorgkosten p2026 { verzamelinkomen := 9680 } { medicijnen := 1000 } = 1234 ∧
      aftrekZorgkosten p2026 { verzamelinkomen := 9681 } { medicijnen := 1000 } = 1240.2635 ∧
      aftrekZorgkosten p2026 { verzamelinkomen := 19360, partner := true } { medicijnen := 1000 }
        = 1068 ∧
      aftrekZorgkosten p2026 { verzamelinkomen := 19361, partner := true } { medicijnen := 1000 }
        = 1080.5435 := by
  decide +kernel

/-- More income can hardly help: whatever the care costs (none of onderdelen b to h negative), a
higher income never raises the care deduction by more than that dip of the threshold, € 6,28, or
€ 12,56 for partners (art. 6.17 lid 3, 6.19 and 6.20). -/
theorem meer_inkomen_verhoogt_zorgaftrek_hoogstens_met_dip (h : Huishouden) (z : Zorgkosten)
    {x y : Euro} (hxy : x ≤ y) (h1 : 0 ≤ z.vervoer) (h2 : 0 ≤ z.vervoerLoopbeperking)
    (h3 : 0 ≤ z.medicijnen) (h4 : 0 ≤ z.hulpmiddelen) (h5 : 0 ≤ z.dieet) (h6 : 0 ≤ z.kleding) :
    aftrekZorgkosten p2026 { h with verzamelinkomen := y } z
      ≤ aftrekZorgkosten p2026 { h with verzamelinkomen := x } z
        + if h.partner then 12.56 else 6.28 := by
  have hD := drempelZorgkosten_daalt_hoogstens h.partner hxy
  have hv := verhogingspercentage_mono h hxy
  have hv0 := verhogingspercentage_nonneg { h with verzamelinkomen := y }
  have hG : extraGezinshulp p2026 y z.gezinshulp ≤ extraGezinshulp p2026 x z.gezinshulp :=
    max_le_max le_rfl (by linarith [drempelGezinshulp_mono hxy])
  have hG0 : 0 ≤ extraGezinshulp p2026 y z.gezinshulp := le_max_left _ _
  have hc : (0 : ℚ) ≤ if h.partner then 12.56 else 6.28 := by split_ifs <;> norm_num
  unfold aftrekZorgkosten Zorgkosten.naVerhoging Zorgkosten.onderdelenBTotEnMetH voorZoverMeerDan
  dsimp only
  have hN := mul_le_mul
    (show z.vervoer + z.vervoerLoopbeperking + z.medicijnen + z.hulpmiddelen
        + extraGezinshulp p2026 y z.gezinshulp + z.dieet + z.kleding
      ≤ z.vervoer + z.vervoerLoopbeperking + z.medicijnen + z.hulpmiddelen
        + extraGezinshulp p2026 x z.gezinshulp + z.dieet + z.kleding by linarith)
    (add_le_add_right hv 1) (by linarith) (by linarith)
  refine max_le (add_nonneg (le_max_left _ _) hc) ?_
  have hm := le_max_right 0 (z.geneeskundigeHulp + z.ziekenbezoek
    + (z.vervoer + z.vervoerLoopbeperking + z.medicijnen + z.hulpmiddelen
        + extraGezinshulp p2026 x z.gezinshulp + z.dieet + z.kleding)
      * (1 + verhogingspercentage p2026 { h with verzamelinkomen := x })
    - drempelZorgkosten p2026 h.partner x)
  linarith

/-- One euro of income over a limit of the gezinshulp table can cost hundreds of euros of care
deduction: € 555,84 at € 39.701 (€ 845,67 from the AOW age), € 595,57 at € 59.549 and € 793,96 at
€ 79.387, for a single person with at least € 4.839 of gezinshulp. From each limit on, the
gezinshulp threshold is 1%, 2% or 3% of the WHOLE income (art. 6.17 lid 3; the first two figures
include the increase of art. 6.19). -/
theorem gezinshulp_een_euro_over_de_grens (g : Euro) (hg : 4839 ≤ g) :
    let aftrek (aow : Bool) (inkomen : Euro) : Euro :=
      aftrekZorgkosten p2026 { verzamelinkomen := inkomen, aowLeeftijd := aow } { gezinshulp := g }
    aftrek false 39701 - aftrek false 39702 = 555.8445 ∧
      aftrek true 39701 - aftrek true 39702 = 845.6691 ∧
      aftrek false 59549 - aftrek false 59550 = 595.5675 ∧
      aftrek false 79387 - aftrek false 79388 = 793.9575 := by
  intro aftrek
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · norm_num [aftrek, aftrekZorgkosten, Zorgkosten.naVerhoging, Zorgkosten.onderdelenBTotEnMetH,
      verhogingspercentage, drempelZorgkosten, extraGezinshulp, drempelGezinshulp,
      voorZoverMeerDan, p2026, Box1.tarief2026Voor1946, pct, max_def]
    split_ifs <;> linarith

/-- Above € 79.387 every extra euro of income takes 8,75 cents off the care deduction of a single
person or of partners whose only care cost is gezinshulp, for as long as a deduction is left:
3 cents through the threshold for gezinshulp and 5,75 cents through the threshold for care costs
(art. 6.17 lid 3, 6.20). -/
theorem gezinshulp_marginaal_boven_79387 (h : Huishouden) {x y g : Euro} (hx : 79387 < x)
    (hxy : x ≤ y) (hg : pct 8.75 * y ≤ g + 2107.851) :
    aftrekZorgkosten p2026 { h with verzamelinkomen := x } { gezinshulp := g }
      - aftrekZorgkosten p2026 { h with verzamelinkomen := y } { gezinshulp := g }
      = pct 8.75 * (y - x) := by
  have hx' : pct 8.75 * x ≤ g + 2107.851 := by unfold pct at *; linarith
  rw [aftrek_gezinshulp_hoogste_schijf h hx hx',
    aftrek_gezinshulp_hoogste_schijf h (by linarith) hg]
  ring

/-- A pensioner with up to € 678,53 of medicines can deduct up to € 766,74 at an income of € 41.123,
and above that income nobody can deduct anything for the same medicines: the increase ends and the
threshold is higher than the costs (art. 6.19 lid 1, 6.20). -/
theorem zorgaftrek_aow_weg_boven_41123 (kosten : Euro) (hk : kosten ≤ 678.5295) :
    aftrekZorgkosten p2026 { verzamelinkomen := 41123, aowLeeftijd := true }
        { medicijnen := kosten } = voorZoverMeerDan (pct 213 * kosten) 678.5295 ∧
      ∀ h : Huishouden, 41123 < h.verzamelinkomen →
        aftrekZorgkosten p2026 h { medicijnen := kosten } = 0 := by
  constructor
  · rw [aftrekZorgkosten_medicijnen]
    norm_num [verhogingspercentage, drempelZorgkosten, p2026, Box1.tarief2026Voor1946, pct]
    congr 1
    ring
  · intro h hh
    have hD := drempelZorgkosten_boven_verhogingsgrens h.partner hh
    rw [aftrekZorgkosten_medicijnen]
    unfold verhogingspercentage
    rw [verhogingsgrens_2026, ite_eq_left hh]
    exact max_eq_left (by linarith)

/-! ## 2. Care costs of partners -/

/-- Full-year partners who each earn the same have a higher threshold for care costs than two
singles together as soon as their joint income passes € 51.411. The difference is 4,1% of the part
above it, at most € 2.107,85 (from a joint income of € 102.822): the limit of € 51.411 does not
double (art. 6.20 lid 2). -/
theorem zorgdrempel_partners_tegen_twee_alleenstaanden (v : Euro) :
    drempelZorgkosten p2026 true (2 * v) = 2 * drempelZorgkosten p2026 false v
        + pct 4.1 * min (voorZoverMeerDan (2 * v) 51411) 51411 ∧
      drempelZorgkosten p2026 true (2 * v) ≤ 2 * drempelZorgkosten p2026 false v + 2107.851 := by
  have h : drempelZorgkosten p2026 true (2 * v) = 2 * drempelZorgkosten p2026 false v
      + pct 4.1 * min (voorZoverMeerDan (2 * v) 51411) 51411 := by
    unfold drempelZorgkosten voorZoverMeerDan
    dsimp only
    simp only [min_def, max_def]
    split_ifs <;> norm_num [p2026, pct] at * <;> linarith
  have hmax := min_le_right (voorZoverMeerDan (2 * v) 51411) 51411
  refine ⟨h, ?_⟩
  unfold pct at h
  linarith

/-- Two people with at most € 41.123 each lose the whole increase of their care costs when they are
full-year partners and earn more than € 41.123 together; apart, each has at least 40%
(art. 6.19 lid 1 and 2). -/
theorem verhoging_partners_samen_boven_grens {a b : Euro} (ha : a ≤ 41123) (hb : b ≤ 41123)
    (hab : 41123 < a + b) (aow aowPartner : Bool) :
    verhogingspercentage p2026 { verzamelinkomen := a + b, partner := true,
                                 aowLeeftijd := aow, aowLeeftijdPartner := aowPartner } = 0 ∧
      pct 40 ≤ verhogingspercentage p2026 { verzamelinkomen := a, aowLeeftijd := aow } ∧
      pct 40 ≤ verhogingspercentage p2026 { verzamelinkomen := b, aowLeeftijd := aowPartner } := by
  unfold verhogingspercentage
  rw [verhogingsgrens_2026]
  refine ⟨by rw [ite_eq_left hab], ?_, ?_⟩
  · rw [ite_eq_right (not_lt.mpr ha)]
    split_ifs <;> norm_num [pct]
  · rw [ite_eq_right (not_lt.mpr hb)]
    split_ifs <;> norm_num [pct]

/-! ## 3. Timing: two years in one -/

/-- Paying the medicines of two years in one year never lowers the care deduction, and when each
year alone already gives a deduction it adds one whole threshold: more than € 159,72, and
€ 678,53 at an income of € 41.123 (art. 6.20, 6.40; same household and income in both years). -/
theorem zorgkosten_bundelen (h : Huishouden) {a b : Euro} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let aftrek (kosten : Euro) : Euro := aftrekZorgkosten p2026 h { medicijnen := kosten }
    aftrek a + aftrek b ≤ aftrek (a + b) ∧
      (0 < aftrek a → 0 < aftrek b →
        aftrek (a + b) = aftrek a + aftrek b
          + drempelZorgkosten p2026 h.partner h.verzamelinkomen) := by
  intro aftrek
  have hD := drempelZorgkosten_meer_dan h.partner h.verzamelinkomen
  have hk : 0 ≤ 1 + verhogingspercentage p2026 h := by linarith [verhogingspercentage_nonneg h]
  have hA := mul_nonneg ha hk
  have hB := mul_nonneg hb hk
  simp only [aftrek, aftrekZorgkosten_medicijnen, add_mul]
  unfold voorZoverMeerDan
  simp only [max_def]
  constructor
  · split_ifs <;> linarith
  · split_ifs <;> intros <;> linarith

/-- Giving the andere giften of two years in one year never lowers the deduction while the total is
at most the threshold plus 10% of the income, and when each year passes the threshold alone it adds
one threshold: 1% of the income, at least € 60 (art. 6.39 lid 1, 6.40; no cultural gifts, the same
income in both years). -/
theorem giften_bundelen {x a b : Euro} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ drempelAndereGiften x + pct 10 * x) :
    aftrekAndereGiften x a 0 + aftrekAndereGiften x b 0 ≤ aftrekAndereGiften x (a + b) 0 ∧
      (drempelAndereGiften x ≤ a → drempelAndereGiften x ≤ b →
        aftrekAndereGiften x (a + b) 0
          = aftrekAndereGiften x a 0 + aftrekAndereGiften x b 0 + drempelAndereGiften x) := by
  have hd : (60 : ℚ) ≤ drempelAndereGiften x := le_max_left _ _
  have hm : 0 ≤ pct 10 * x := by unfold pct; linarith
  simp only [aftrekAndereGiften_zonder_cultuur hx]
  generalize drempelAndereGiften x = d at *
  generalize pct 10 * x = m at *
  unfold voorZoverMeerDan
  simp only [min_def, max_def]
  constructor
  · split_ifs <;> linarith
  · split_ifs <;> intros <;> linarith

/-- Above the maximum it is the other way round: who gives at least 11% of the income each year
(from € 6.000 of income) loses 10% of the income by putting both years in one (art. 6.39 lid 1). -/
theorem giften_bundelen_boven_het_maximum {x a b : Euro} (hx : 6000 ≤ x) (ha : pct 11 * x ≤ a)
    (hb : pct 11 * x ≤ b) :
    aftrekAndereGiften x a 0 + aftrekAndereGiften x b 0
      = aftrekAndereGiften x (a + b) 0 + pct 10 * x := by
  have h0 : 0 ≤ pct 11 * x := by unfold pct; linarith
  rw [andereGiften_maximum_vanaf_elf_procent x a hx ha,
    andereGiften_maximum_vanaf_elf_procent x b hx hb,
    andereGiften_maximum_vanaf_elf_procent x (a + b) hx (by linarith)]

/-! ## 4. Gifts -/

/-- A raise changes the deduction for the same andere giften: one cent per euro LESS while the gifts
lie between 1% and 11% of the income, ten cents per euro MORE when they are above 11%
(art. 6.39 lid 1, from € 6.000 of income, no cultural gifts). -/
theorem giftenaftrek_en_inkomen {x y g : Euro} (hx : 6000 ≤ x) (hxy : x ≤ y) :
    (pct 1 * y ≤ g → g ≤ pct 11 * x →
        aftrekAndereGiften y g 0 = aftrekAndereGiften x g 0 - pct 1 * (y - x)) ∧
      (pct 11 * y ≤ g →
        aftrekAndereGiften y g 0 = aftrekAndereGiften x g 0 + pct 10 * (y - x)) := by
  constructor
  · intro h1 h2
    rw [aftrekAndereGiften_zonder_cultuur (by linarith),
      aftrekAndereGiften_zonder_cultuur (by linarith)]
    unfold drempelAndereGiften voorZoverMeerDan pct at *
    rw [max_eq_right (a := (60 : ℚ)) (by linarith), max_eq_right (a := (60 : ℚ)) (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith), min_eq_left (by linarith),
      min_eq_left (by linarith)]
    ring
  · intro h1
    have h2 : pct 11 * x ≤ g := by unfold pct at *; linarith
    rw [andereGiften_maximum_vanaf_elf_procent y g (by linarith) h1,
      andereGiften_maximum_vanaf_elf_procent x g hx h2]
    ring

/-- The same gift gives more as a periodieke gift (a deed for at least five years) than as an andere
gift: the part of the gift up to the threshold (€ 60 or 1% of the income) and everything above the
10% maximum come on top (art. 6.38, 6.39 lid 1; no cultural gifts, at most € 1.500.000). -/
theorem periodieke_gift_tegen_andere_gift {x g : Euro} (hx : 0 ≤ x)
    (hg : g ≤ 1500000) :
    aftrekGiften p2026 x { periodiek := g } = aftrekGiften p2026 x { andere := g }
      + min g (drempelAndereGiften x)
      + voorZoverMeerDan (g - drempelAndereGiften x) (pct 10 * x) := by
  have hd : (60 : ℚ) ≤ drempelAndereGiften x := le_max_left _ _
  have hm : 0 ≤ pct 10 * x := by unfold pct; linarith
  rw [aftrekGiften_alleen_periodiek, aftrekGiften_alleen_andere,
    aftrekAndereGiften_zonder_cultuur hx, min_eq_left hg]
  unfold voorZoverMeerDan
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- In a year with no income, or a negative one, andere giften give no deduction at all, however
large; periodieke giften still count in full (art. 6.38, 6.39 lid 1; no cultural gifts). What the
income cannot absorb then waits for later years (art. 6.1 lid 1 b). For an income of nil this is
the law; for a negative income it rests on the model choice that the 10% maximum is then nil. -/
theorem giften_in_een_jaar_zonder_inkomen {x g : Euro} (hx : x ≤ 0) (hg : g ≤ 1500000) :
    aftrekGiften p2026 x { andere := g } = 0 ∧ aftrekGiften p2026 x { periodiek := g } = g := by
  constructor
  · rw [aftrekGiften_alleen_andere]
    unfold aftrekAndereGiften voorZoverMeerDan
    rw [max_eq_left (show pct 10 * x ≤ 0 by unfold pct; linarith)]
    simp only [add_zero]
    exact min_eq_right (le_max_left _ _)
  · rw [aftrekGiften_alleen_periodiek, min_eq_left hg]

/-- A volunteer who waives an allowance and has costs for the same institution gives, as an andere
gift, the higher of the two, not the sum; the threshold and maximum of art. 6.39 still apply
(art. 6.36 lid 3). -/
theorem vrijwilligersgift_is_het_hoogste (vergoeding kosten : Euro) :
    vrijwilligersgift vergoeding kosten = max vergoeding kosten := by
  unfold vrijwilligersgift voorZoverMeerDan
  rw [← max_add_add_left]
  congr 1 <;> ring

/-! ## 5. Fixed amounts that differ from the costs -/

/-- For extra clothing and bedding more counts than was spent exactly when the costs shown are below
€ 330, or above € 660 and below € 825. The amount is fixed: € 330, and € 825 once the costs pass
€ 660 (UR IB 2001 art. 38 lid 1; before the increase and the threshold). Without extra costs
nothing counts, so the costs are positive here (the proof does not need it). -/
theorem kledingforfait_hoger_dan_de_kosten_iff {uitgaven : Euro} (_hu : 0 < uitgaven) :
    uitgaven < kledingEnBeddengoed p2026 uitgaven
      ↔ uitgaven < 330 ∨ (660 < uitgaven ∧ uitgaven < 825) := by
  rw [show kledingEnBeddengoed p2026 uitgaven = if uitgaven ≤ 660 then 330 else 825 from rfl]
  split_ifs with h
  · exact ⟨Or.inl, fun h' => by rcases h' with h' | ⟨h', _⟩ <;> linarith⟩
  · exact ⟨fun h' => Or.inr ⟨not_le.mp h, h'⟩,
      fun h' => by rcases h' with h' | ⟨_, h'⟩ <;> linarith⟩

/-- Whether two different diets of one person partly overlap is worth the lower of the two amounts:
then only the higher one counts, otherwise both (UR IB 2001 art. 37 lid 3 b and c). -/
theorem dieet_overlap_kost_het_laagste_bedrag (d₁ d₂ : Dieet) :
    dieetkosten p2026 [[d₁], [d₂]] = dieetkosten p2026 [[d₁, d₂]]
      + min (dieetbedrag2026 d₁) (dieetbedrag2026 d₂) := by
  have h1 := dieetbedrag2026_nonneg d₁
  have h2 := dieetbedrag2026_nonneg d₂
  simp only [dieetkosten, p2026, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    List.sum_cons, List.sum_nil, max_def, min_def]
  split_ifs <;> linarith

/-- The same diet can be worth € 700 less in 2026 than in 2025, or € 1.550 more: the strongly
carbohydrate-restricted diet (insulin resistance) goes from € 1.300 to € 600, the energy- and
MCT-fat-enriched diet (short bowel syndrome) from € 1.350 to € 2.900. Of the diets in both tables
none falls or rises further (UR IB 2001 art. 37 lid 1, texts of 2025 and 2026). -/
theorem dieettabel_2025_naar_2026 :
    (∀ d : Dieet, dieetbedrag2025 d - 700 ≤ dieetbedrag2026 d) ∧
      (∀ d : Dieet, 0 < dieetbedrag2025 d → dieetbedrag2026 d ≤ dieetbedrag2025 d + 1550) ∧
      dieetbedrag2026 .sterkKoolhydraatbeperkt = dieetbedrag2025 .sterkKoolhydraatbeperkt - 700 ∧
      dieetbedrag2026 .energieverrijktMctVetverrijkt
        = dieetbedrag2025 .energieverrijktMctVetverrijkt + 1550 := by
  refine ⟨fun d => ?_, fun d => ?_, ?_, ?_⟩
  · cases d <;> norm_num [dieetbedrag2025, dieetbedrag2026]
  · cases d <;> norm_num [dieetbedrag2025, dieetbedrag2026]
  · norm_num [dieetbedrag2025, dieetbedrag2026]
  · norm_num [dieetbedrag2025, dieetbedrag2026]

end NlTax.Theorems.PersoonsgebondenAftrek
