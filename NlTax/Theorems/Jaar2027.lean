import NlTax.Theorems.Toeslagen
import NlTax.Theorems.Loon2027

/-!
# What changes in 2027

The figures of 2027 against those of 2026, and the new partner rule of the toeslagen.

In this file
* Who stops being a toeslagpartner on 1 January 2027 and stays a fiscal partner.
* An employee with the same wage in both years: how much more or less income tax and premiums, and
  between which wages it is more.
* A single renter, a single person without rent and a single parent with two young children, with
  the same wage and rent in both years: the most and the least that 2027 adds to what they have to
  spend.
* What one more euro of wage leaves the single renter in 2027.
* The lower wealth limit of the zorgtoeslag and the kindgebonden budget.
* The arbeidskorting that never reaches its printed maximum, and the small drops in the tax tables.

The households have only a wage, no savings unless a theorem names them, and stay the same all year.
Amounts to spend are before the toeslagen are rounded, unless a theorem says they are awards.

Left out
* Wet IB art. 8.11 lid 2, second sentence: up to the wage where the phase-out starts, the
  arbeidskorting is at least what the wage tax granted. Where that is higher, a difference can be
  other than stated here.
* The kinderbijslag, of which the amounts of 2027 are not published yet.

Open legal questions: none of its own. The modules answer the ones it relies on.
-/

namespace NlTax.Theorems.Jaar2027

open NlTax NlTax.Inkomstenbelasting NlTax.Toeslagen NlTax.Toeslagen.Partnerbegrip
open Loon2027 Loon2027.Formule
open MarginaleDruk (werknemer)
open Toeslagen (alleenstaandeHuurder alleenstaandeOuder)

/-! ## The partner rule -/

/-- The facts at play are ten yes-or-no answers, so a claim about them can be checked case by
case. -/
private lemma alle_gevallen {P : Samenwoners → Prop}
    (h : ∀ a b c d e f g i j k, P ⟨a, b, c, d, e, f, g, i, j, k⟩) (s : Samenwoners) : P s := by
  obtain ⟨a, b, c, d, e, f, g, i, j, k⟩ := s
  exact h a b c d e f g i j k

/-- In 2026 the two are toeslagpartners exactly when they are partners for the income tax (Awir
art. 3 lid 1 and 2, Wet IB art. 1.2 lid 1), leaving the exceptions aside. -/
theorem in_2026_dezelfde_partners (s : Samenwoners) :
    toeslagpartners2026 s = fiscalePartners s := rfl

/-- The new law makes nobody a toeslagpartner who was not one before: whoever is a toeslagpartner
under the text of 2027 was one under that of 2026 (Awir art. 3; Stb. 2026, 326). -/
theorem geen_nieuwe_toeslagpartners_in_2027 (s : Samenwoners)
    (h : toeslagpartners2027 s = true) : toeslagpartners2026 s = true := by
  revert h
  exact alle_gevallen (P := fun s => toeslagpartners2027 s = true → toeslagpartners2026 s = true)
    (by decide +kernel) s

/-- Two adults at one address are fiscal partners but no longer toeslagpartners in 2027 exactly when
only the old letters e and f joined them: they are not married, have no notarial contract, no child
together, no recognised child, no pension and no home together, and either a child of one of them
lives there or they were partners the year before. -/
theorem alleen_nog_fiscale_partners_iff (s : Samenwoners) (hv : s.beidenMeerderjarig = true) :
    (fiscalePartners s = true ∧ toeslagpartners2027 s = false) ↔
      (s.gehuwd = false ∧ s.zelfdeAdres = true ∧ s.notarieelContract = false ∧
        gedeeldeGrond s = false ∧
        (s.kindVanEenVanBeiden = true ∨ s.partnersVorigJaar = true)) := by
  revert hv
  exact alle_gevallen (P := fun s => s.beidenMeerderjarig = true →
    ((fiscalePartners s = true ∧ toeslagpartners2027 s = false) ↔
      (s.gehuwd = false ∧ s.zelfdeAdres = true ∧ s.notarieelContract = false ∧
        gedeeldeGrond s = false ∧
        (s.kindVanEenVanBeiden = true ∨ s.partnersVorigJaar = true)))) (by decide +kernel) s

/-- A parent with a child under 18 and one other adult in the home, with nothing else that joins
them: toeslagpartners in 2026, not any more in 2027, and fiscal partners in both years. -/
theorem ouder_met_huisgenoot :
    toeslagpartners2026 ouderMetHuisgenoot = true ∧
      toeslagpartners2027 ouderMetHuisgenoot = false ∧
      fiscalePartners ouderMetHuisgenoot = true := by
  decide +kernel

/-! ## Helpers: both years as formulas

A formula made of straight pieces, and the check that it is nowhere below nil, are in
`NlTax.Theorems.Loon2027`. -/

/-- What an employee owes in 2026, as a formula. -/
lemma verschuldigd_formule_2026 (w : Euro) (b : Bool) :
    verschuldigd jaar2026 { overigInkomenWerkEnWoning := w, arbeidsinkomen := w, iackRecht := b }
      = waarde w (verschuldigdF jaar2026 b) := by
  rw [Toeslagen.verschuldigd_loon]
  cases b <;> rfl

/-- What an employee without a partner or savings has to spend in 2026, as a formula. -/
lemma besteedbaar_formule_2026 (k : ℕ) (R x : Euro) :
    besteedbaarVoorAfronding { kinderen := k, huur := R } x
      = waarde x (besteedbaarF regels2026 k R) :=
  besteedbaar_formule regels2026 k R x verschuldigd_formule_2026 (by decide +kernel)
    (by rw [Toeslagen.toetsingsinkomen_is_loon _ rfl]; simp)
    (Toeslagen.vermogenstoetsen _ rfl x)

/-- How much more income tax and premiums an employee with only a wage `x` owes in 2027 than in
2026; negative when it is less. -/
@[modelkeuze "verschil tussen 2027 en 2026 bij hetzelfde loon"]
def meerBelasting (x : Euro) : Euro :=
  verschuldigd jaar2027 (werknemer x) - verschuldigd jaar2026 (werknemer x)

/-- How much more a household has to spend in 2027 than in 2026, before rounding, at the same wage
`x` and the same rent; negative when it is less. -/
@[modelkeuze "verschil tussen 2027 en 2026 bij hetzelfde loon en dezelfde huur"]
def meerTeBesteden (h : Werknemershuishouden) (x : Euro) : Euro :=
  besteedbaarVoorAfronding h x regels2027 - besteedbaarVoorAfronding h x

/-- `meerBelasting` as a formula. -/
@[modelkeuze "formule van meerBelasting"]
def meerBelastingF : Formule :=
  verschil (verschuldigdF jaar2027 false) (verschuldigdF jaar2026 false)

/-- `meerTeBesteden` as a formula, for `k` children under 12 and a rent of `R` a month. -/
@[modelkeuze "formule van meerTeBesteden"]
def meerTeBestedenF (k : ℕ) (R : Euro) : Formule :=
  verschil (besteedbaarF regels2027 k R) (besteedbaarF regels2026 k R)

lemma meerBelasting_eq (x : Euro) : meerBelasting x = waarde x meerBelastingF := by
  rw [meerBelastingF, waarde, ← verschuldigd_formule_2027, ← verschuldigd_formule_2026]
  rfl

lemma meerTeBesteden_eq (k : ℕ) (R x : Euro) :
    meerTeBesteden { kinderen := k, huur := R } x = waarde x (meerTeBestedenF k R) := by
  rw [meerTeBesteden, besteedbaar_formule_2027, besteedbaar_formule_2026]
  rfl

/-- The wages between which every formula below is a straight line: where a rule of 2026 or 2027
starts, stops or reaches its limit, and where one of the differences changes sign. -/
@[modelkeuze "hulpmiddel voor bewijzen: de knikpunten van beide jaren"]
def knikken : List ℚ :=
  [0, 6239, 6336, 22250000 / 1959, 316400000 / 27567, 11965, 24900000 / 2081, 276322685 / 22826,
    12438, 102900000 / 8273, 24896423115581 / 1289988564, 16287531 / 802, 349832053825 / 15108076,
    23425, 24150, 801422685 / 31009, 25845, 244912468 / 9419, 748636336 / 28257, 26865,
    271311362 / 10099, 29736, 30910, 31500, 227479157 / 7187, 7304944 / 229, 1294858715 / 40311,
    32475, 7492731 / 229, 38883, 39337, 281660024 / 6865, 29713265 / 688, 130289 / 3,
    1993408 / 45, 1777955 / 39, 45592, 47784, 89310685 / 1869, 623196 / 11, 3158952 / 55,
    35839352 / 457, 78426, 25618470 / 317, 80819, 28843464 / 217, 15756769 / 116, 15756885 / 116,
    89017384 / 651, 22850510 / 161, 2708984 / 19]

/-- Two checks give bounds for every wage of nil or more. -/
lemma tussen {f : Formule} {laag hoog x : ℚ} (hx : 0 ≤ x)
    (h1 : nergensNegatief (verschil f (vast laag)) (-1) knikken = true)
    (h2 : nergensNegatief (verschil (vast hoog) f) (-1) knikken = true) :
    laag ≤ waarde x f ∧ waarde x f ≤ hoog := by
  have h3 := nietNegatief _ h1 (by linarith : -1 < x)
  have h4 := nietNegatief _ h2 (by linarith : -1 < x)
  simp only [waarde] at h3 h4
  constructor <;> linarith

/-- One check shows that a formula is above nil exactly between `p` and `q`: outside it is at most
nil, and inside at least a thousandth of the distance to the nearest end. -/
lemma positief_iff {f : Formule} {p q x : ℚ} (hx : 0 ≤ x) (hq : waarde q f = 0)
    (h : nergensNegatief (totEnMet p (verschil (vast 0) f) (totEnMet q
      (verschil f (keer (1 / 1000) (laagste (verschil loon (vast p)) (verschil (vast q) loon))))
      (verschil (vast 0) f))) (-1) knikken = true) :
    0 < waarde x f ↔ p < x ∧ x < q := by
  have h3 := nietNegatief _ h (by linarith : -1 < x)
  simp only [waarde] at h3
  split_ifs at h3 with h4 h5
  · exact ⟨fun _ => by linarith, fun h => by linarith [h.1]⟩
  · rcases h5.eq_or_lt with rfl | h6
    · exact ⟨fun h => by linarith, fun h => absurd h.2 (lt_irrefl _)⟩
    · have : 0 < min (x - p) (q - x) := lt_min (by linarith) (by linarith)
      exact ⟨fun _ => ⟨not_le.mp h4, h6⟩, fun _ => by linarith⟩
  · exact ⟨fun _ => by linarith, fun h => by linarith [h.2]⟩

/-! ## Income tax and premiums at the same wage -/

/-- With the same wage an employee pays at most € 183,39 more income tax and premiums in 2027 than
in 2026, and at most € 316,73 less. He pays most extra at a wage of about € 25.844,84, where the
arbeidskorting of 2026 reaches € 5.300, and saves most at about € 47.785,28, where that of 2027
stops building up. Exact: 568672926979/3100900000 and 9866099053/31150000. He is under the AOW
age, has only a wage and no right to the IACK. Wet IB art. 2.10, 8.10, 8.11; Wfsv art. 10. -/
theorem belasting_2027_tegen_2026 {x : Euro} (hx : 0 ≤ x) :
    (meerBelasting (89310685 / 1869) ≤ meerBelasting x ∧
      meerBelasting x ≤ meerBelasting (801422685 / 31009)) ∧
    meerBelasting (89310685 / 1869) = -9866099053 / 31150000 ∧
    meerBelasting (801422685 / 31009) = 568672926979 / 3100900000 := by
  have h1 : waarde (89310685 / 1869) meerBelastingF = -9866099053 / 31150000 := by decide +kernel
  have h2 : waarde (801422685 / 31009) meerBelastingF = 568672926979 / 3100900000 := by
    decide +kernel
  simp only [meerBelasting_eq, h1, h2, and_true]
  exact tussen hx (by decide +kernel) (by decide +kernel)

/-- An employee pays more income tax and premiums in 2027 than in 2026 exactly when his wage is
between about € 12.105,61 and € 26.493,84 (276322685/22826 and 748636336/28257). At every other wage
he pays the same or less. Same employee and articles as `belasting_2027_tegen_2026`. -/
theorem meer_belasting_in_2027_iff {x : Euro} (hx : 0 ≤ x) :
    verschuldigd jaar2026 (werknemer x) < verschuldigd jaar2027 (werknemer x) ↔
      276322685 / 22826 < x ∧ x < 748636336 / 28257 := by
  have h := positief_iff (f := meerBelastingF) (p := 276322685 / 22826) (q := 748636336 / 28257) hx
    (by decide +kernel) (by decide +kernel)
  rwa [← meerBelasting_eq, meerBelasting, sub_pos] at h

/-! ## Tax and toeslagen together, at the same wage and rent -/

/-- A single renter who pays € 750 a month in both years and earns the same wage has more to spend
in 2027, whatever the wage: at least € 13,69 (at € 23.425, where the huurtoeslag of 2026 starts to
fall) and at most € 707,74 (at € 30.910, where the zorgtoeslag of 2027 does). One person under the
AOW age, only a wage, no savings; tax and premiums, zorgtoeslag and huurtoeslag, before rounding.
Wet IB art. 2.10, 8.10, 8.11; Wfsv art. 10; Wzt art. 2; Wht art. 21. -/
theorem huurder_750_heeft_meer_in_2027 {x : Euro} (hx : 0 ≤ x) :
    (13.69481 ≤ meerTeBesteden (alleenstaandeHuurder 750) x ∧
      meerTeBesteden (alleenstaandeHuurder 750) x ≤ 707.74459) ∧
    meerTeBesteden (alleenstaandeHuurder 750) 23425 = 13.69481 ∧
    meerTeBesteden (alleenstaandeHuurder 750) 30910 = 707.74459 := by
  have h (z : Euro) : meerTeBesteden (alleenstaandeHuurder 750) z
      = waarde z (meerTeBestedenF 0 750) := meerTeBesteden_eq 0 750 z
  simp only [h]
  exact ⟨tussen hx (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel⟩

-- The rent matters: with € 600 a month the same renter has € 67,61 less in 2027 at € 23.425.
example : meerTeBesteden (alleenstaandeHuurder 600) 23425 = -67.60519 := by decide +kernel

/-- A single person who does not rent has at most € 44,40 less to spend in 2027 than in 2026 at the
same wage (at about € 25.844,84) and at most € 473,31 more (at € 30.910). He has less exactly when
the wage is between about € 20.308,64 and € 26.001,96. Under the AOW age, only a wage, no savings;
tax and premiums and the zorgtoeslag before rounding. Exact: 137680944591/3100900000 less.
Wet IB art. 2.10, 8.10, 8.11; Wfsv art. 10; Wzt art. 2. -/
theorem alleenstaande_zonder_huur_2027 {x : Euro} (hx : 0 ≤ x) :
    (-137680944591 / 3100900000 ≤ meerTeBesteden (alleenstaandeHuurder 0) x ∧
      meerTeBesteden (alleenstaandeHuurder 0) x ≤ 473.30659) ∧
    meerTeBesteden (alleenstaandeHuurder 0) (801422685 / 31009) = -137680944591 / 3100900000 ∧
    meerTeBesteden (alleenstaandeHuurder 0) 30910 = 473.30659 ∧
    (meerTeBesteden (alleenstaandeHuurder 0) x < 0 ↔
      16287531 / 802 < x ∧ x < 244912468 / 9419) := by
  have h (z : Euro) : meerTeBesteden (alleenstaandeHuurder 0) z
      = waarde z (meerTeBestedenF 0 0) := meerTeBesteden_eq 0 0 z
  have hi := positief_iff (f := verschil (vast 0) (meerTeBestedenF 0 0)) (p := 16287531 / 802)
    (q := 244912468 / 9419) hx (by decide +kernel) (by decide +kernel)
  simp only [waarde, zero_sub, neg_pos] at hi
  simp only [h]
  exact ⟨tussen hx (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel,
    hi⟩

/-- A single parent with two children under 12 and a rent of € 750 a month has as much or more to
spend in 2027 as in 2026 exactly up to a wage of about € 135.834,22 (15756769/116). It is at most
€ 1.009,12 more (at € 32.475, where the huurtoeslag of 2027 starts to fall), and above that wage at
most € 86,36 less (at about € 141.928,63, where the kindgebonden budget of 2027 ends).
Only a wage, no savings; tax and premiums with the IACK, zorgtoeslag, kindgebonden budget and
huurtoeslag before rounding. Wet IB art. 2.10, 8.10, 8.11, 8.14a; Wfsv art. 10; Wzt art. 2; Wkb
art. 2; Wht art. 21. -/
theorem ouder_750_in_2027 {x : Euro} (hx : 0 ≤ x) :
    (0 ≤ meerTeBesteden (alleenstaandeOuder 750) x ↔ x ≤ 15756769 / 116) ∧
    (-3475823 / 40250 ≤ meerTeBesteden (alleenstaandeOuder 750) x ∧
      meerTeBesteden (alleenstaandeOuder 750) x ≤ 1009.11614) ∧
    meerTeBesteden (alleenstaandeOuder 750) (22850510 / 161) = -3475823 / 40250 ∧
    meerTeBesteden (alleenstaandeOuder 750) 32475 = 1009.11614 := by
  have h (z : Euro) : meerTeBesteden (alleenstaandeOuder 750) z
      = waarde z (meerTeBestedenF 2 750) := meerTeBesteden_eq 2 750 z
  simp only [h]
  refine ⟨?_, tussen hx (by decide +kernel) (by decide +kernel), by decide +kernel,
    by decide +kernel⟩
  have h3 := nietNegatief (f := totEnMet (15756769 / 116) (meerTeBestedenF 2 750)
    (verschil (verschil (vast 0) (meerTeBestedenF 2 750))
      (keer (1 / 1000) (laagste (verschil loon (vast (15756769 / 116))) (vast 1))))) knikken
    (by decide +kernel) (by linarith : -1 < x)
  rw [waarde] at h3
  split_ifs at h3 with h4
  · exact ⟨fun _ => h4, fun _ => h3⟩
  · simp only [waarde] at h3
    have : 0 < min (x - 15756769 / 116) 1 := lt_min (by linarith) one_pos
    exact ⟨fun _ => by linarith, fun h => absurd h h4⟩

/-! ## What one more euro of wage leaves in 2027 -/

/-- One person with a rent from € 600: before the income test the huurtoeslag of 2027 is at least
€ 358,299 a month. -/
lemma voorInkomen_vanaf_600_2027 {R : Euro} (hR : 600 ≤ R) :
    358.299 ≤ Huurtoeslag.huurtoeslagVoorInkomen Huurtoeslag.p2027 1 false R := by
  have hb : Huurtoeslag.basishuur Huurtoeslag.p2027 1 = 212.70 := by
    norm_num [Huurtoeslag.basishuur, Huurtoeslag.meerpersoonshuishouden, Huurtoeslag.p2027]
  have ha : Huurtoeslag.aftoppingsgrens Huurtoeslag.p2027 1 = 740.12 := by
    norm_num [Huurtoeslag.aftoppingsgrens, Huurtoeslag.p2027]
  have hr : 600 ≤ min R (Huurtoeslag.maximaleHuurgrens Huurtoeslag.p2027 false) := by
    simp only [Huurtoeslag.maximaleHuurgrens, Bool.false_eq_true, ↓reduceIte, Huurtoeslag.p2027]
    exact le_min hR (by norm_num)
  simp only [Huurtoeslag.huurtoeslagVoorInkomen, Huurtoeslag.deelTussen, voorZoverMeerDan, hb, ha]
  generalize min R (Huurtoeslag.maximaleHuurgrens Huurtoeslag.p2027 false) = r at hr ⊢
  have hA : 304.44 ≤ max 0 (min r 517.14 - 212.70) :=
    le_max_of_le_right (by rw [min_eq_right (by linarith)]; norm_num)
  have hB : 82.86 ≤ max 0 (min r 740.12 - 517.14) :=
    le_max_of_le_right (by linarith [le_min hr (by norm_num : (600 : ℚ) ≤ 740.12)])
  have hC : 0 ≤ max 0 (r - 740.12) := le_max_left _ _
  simp only [Huurtoeslag.p2027, pct]
  linarith

/-- What the single renter has to spend in 2027 before rounding is one line from € 30.910 to
€ 39.337, with a rent from € 600. -/
lemma huurder_besteedbaar_2027 {R x : Euro} (hR : 600 ≤ R) (h0 : 30910 ≤ x) (h1 : x ≤ 39337) :
    besteedbaarVoorAfronding (alleenstaandeHuurder R) x regels2027
      = 12 * Huurtoeslag.huurtoeslagVoorInkomen Huurtoeslag.p2027 1 false R + 22484.74015
        + pct 18.929 * x := by
  have hV := voorInkomen_vanaf_600_2027 hR
  have ht : waarde x (verschuldigdF jaar2027 false) = pct 35.84 * x
      - (3164 - pct 6.340 * (x - 30910)) - (5400 + pct 1.869 * (x - 26865)) := by
    rw [← verschuldigd_formule_2027, verschuldigd_loon, tarief_rij1 (by linarith) h1,
      premiebasis_rij1 (by linarith) h1, ahk_afbouw h0 (by linarith),
      ak_deel_c (by linarith) (by linarith), iack_zonder_recht,
      max_eq_right (by norm_num [pct]; linarith)]
    simp only [pct]; ring
  have hz : waarde x (zorgtoeslagF Zorgtoeslag.p2027) = 1689.437 - pct 13.760 * (x - 30910) := by
    simp only [zorgtoeslagF, bovenF, waarde, Zorgtoeslag.p2027, Awir.drempelinkomen2027]
    rw [max_eq_right (by linarith : (0 : ℚ) ≤ x - 30910),
      max_eq_right (by norm_num [pct]; linarith)]
    simp only [pct]; ring
  have hh : waarde x (huurtoeslagF Huurtoeslag.p2027 1 R)
      = 12 * Huurtoeslag.huurtoeslagVoorInkomen Huurtoeslag.p2027 1 false R
        - pct 27 * (x - 24150) := by
    have hq : Huurtoeslag.afbouwpercentage Huurtoeslag.p2027 1 = pct 27 := by decide +kernel
    have hi : Huurtoeslag.minimumInkomensijkpunt Huurtoeslag.p2027 1 = 24150 := by decide +kernel
    simp only [huurtoeslagF, dalendF, bovenF, waarde, hq, hi]
    generalize Huurtoeslag.huurtoeslagVoorInkomen Huurtoeslag.p2027 1 false R = V at hV ⊢
    rw [max_eq_right (by linarith : (0 : ℚ) ≤ x - 24150),
      max_eq_right (by norm_num [pct]; linarith)]
    ring
  rw [show alleenstaandeHuurder R = { kinderen := 0, huur := R } from rfl, besteedbaar_formule_2027]
  have hs : waarde x (besteedbaarF regels2027 0 R) = x - waarde x (verschuldigdF jaar2027 false)
      + (waarde x (zorgtoeslagF Zorgtoeslag.p2027) + 0
        + waarde x (huurtoeslagF Huurtoeslag.p2027 1 R)) := rfl
  rw [hs, ht, hz, hh]
  simp only [pct]; ring

/-- In 2027 a single renter (rent at least € 600 a month) keeps 18,929 cents of each extra euro of
wage from € 30.910 to € 39.337, a little less than the 19,072 cents of 2026 from € 29.736 to
€ 38.883. In 2027 he pays 35,84% tax and premiums and loses 6,34% algemene heffingskorting, 13,76%
zorgtoeslag and 27% huurtoeslag; the arbeidskorting gives 1,869% back. Under the AOW age, only a
wage, no savings, before rounding. Wet IB art. 2.10, 8.10, 8.11; Wfsv art. 10; Wzt art. 2; Wht
art. 21. -/
theorem huurder_houdt_over_in_2027 {R x y : Euro} (hR : 600 ≤ R) (hxy : x ≤ y) :
    (30910 ≤ x → y ≤ 39337 →
      besteedbaarVoorAfronding (alleenstaandeHuurder R) y regels2027
        - besteedbaarVoorAfronding (alleenstaandeHuurder R) x regels2027
          = pct 18.929 * (y - x)) ∧
    (29736 ≤ x → y ≤ 38883 →
      besteedbaarVoorAfronding (alleenstaandeHuurder R) y
        - besteedbaarVoorAfronding (alleenstaandeHuurder R) x = pct 19.072 * (y - x)) := by
  refine ⟨fun hx hy => ?_, (Toeslagen.alleenstaande_huurder_houdt_over hR hxy).2.1⟩
  rw [huurder_besteedbaar_2027 hR (by linarith) hy, huurder_besteedbaar_2027 hR hx (by linarith)]
  ring

/-! ## The wealth limit -/

/-- Whoever has no partner and more than € 119.122 in savings gets no zorgtoeslag and no
kindgebonden budget in 2027, whatever the wage. In 2026 savings up to € 146.011 were no obstacle:
the wealth test of both toeslagen passes. All savings are bank deposits on 1 January. Wzt art. 3
lid 1; Wkb art. 1 lid 4; the lower limit is from Stb. 2026, 326, art. IV and VI. -/
theorem lagere_vermogensgrens_in_2027 (h : Werknemershuishouden) (hp : h.partner = none)
    (h0 : 119122 < h.spaargeld) (x : Euro) :
    (zorgtoeslagVoorAfronding h x regels2027 = 0 ∧
      kindgebondenBudgetVoorAfronding h x regels2027 = 0) ∧
    (h.spaargeld ≤ 146011 →
      Zorgtoeslag.vermogenstoets Zorgtoeslag.p2026 (awirHuishouden h x) = true ∧
        KindgebondenBudget.vermogenstoets KindgebondenBudget.p2026
          (awirHuishouden h x) = true) := by
  have hn (r : Jaarregels) : Awir.partnerHeleJaar (awirHuishouden h x r) = false := by
    simp [Awir.partnerHeleJaar, Awir.maanden, awirHuishouden, hp]
  have h1 : ¬ h.spaargeld ≤ 119122 := not_le.mpr h0
  refine ⟨⟨?_, ?_⟩, fun h2 => ⟨?_, ?_⟩⟩
  · rw [zorgtoeslagVoorAfronding, Zorgtoeslag.vermogenstoets, Awir.binnenVermogensgrens, hn]
    simp [awirHuishouden, Zorgtoeslag.p2027, h1]
  · rw [kindgebondenBudgetVoorAfronding, KindgebondenBudget.vermogenstoets,
      Awir.binnenVermogensgrens, hn]
    simp [awirHuishouden, KindgebondenBudget.p2027, h1]
  · rw [Zorgtoeslag.vermogenstoets, Awir.binnenVermogensgrens, hn]
    simp [awirHuishouden, Zorgtoeslag.p2026, h2]
  · rw [KindgebondenBudget.vermogenstoets, Awir.binnenVermogensgrens, hn]
    simp [awirHuishouden, KindgebondenBudget.p2026, h2]

/-- A single parent with two children under 12, a wage of € 25.000 and € 119.123 in the bank gets
€ 10.126 a year in 2026 (€ 1.550 zorgtoeslag and € 8.576 kindgebonden budget) and nothing in 2027.
No childcare; with these savings there is no huurtoeslag in either year. The awards as paid, rounded
(Wzt art. 3 lid 1; Wkb art. 1 lid 4; Awir art. 7 lid 3 and 14). -/
theorem ouder_boven_de_lagere_vermogensgrens :
    toeslagen { alleenstaandeOuder 750 with spaargeld := 119123 } 25000 = 10126 ∧
      toeslagen { alleenstaandeOuder 750 with spaargeld := 119123 } 25000 regels2027 = 0 := by
  decide +kernel

/-! ## The arbeidskorting and the tax tables -/

/-- No wage gives the € 5.791 that the law prints as the highest arbeidskorting of 2027. The most is
€ 5.790,97611, at a wage of exactly € 47.784: from there the arbeidskorting falls, € 1,28 before the
third part would reach € 5.791. In 2026 the printed maximum of € 5.685 was reached. This is the
amount of Wet IB art. 8.11 lid 2, first sentence, which someone under the AOW age gets in full. -/
theorem hoogste_arbeidskorting_2027_wordt_niet_gehaald (w : Euro) :
    (Heffingskortingen.arbeidskorting Heffingskortingen.p2027 w ≤ 5790.97611 ∧
      (Heffingskortingen.arbeidskorting Heffingskortingen.p2027 w = 5790.97611 ↔ w = 47784)) ∧
    Heffingskortingen.p2027.akMaximumC = 5791 ∧
    Heffingskortingen.arbeidskorting Heffingskortingen.p2026 45592
      = Heffingskortingen.p2026.akMaximumC := by
  have top : Heffingskortingen.arbeidskorting Heffingskortingen.p2027 47784 = 5790.97611 := by
    decide +kernel
  have lager : w ≠ 47784 →
      Heffingskortingen.arbeidskorting Heffingskortingen.p2027 w < 5790.97611 := by
    intro hw
    rw [ak_eq]
    refine max_lt (by norm_num) ?_
    have h1 := min_le_left (min (min (pct 8.273 * w) 1029 + pct 30.297 * max 0 (w - 12438)) 5400
      + pct 1.869 * max 0 (w - 26865)) 5791
    have h2 := min_le_right (min (pct 8.273 * w) 1029 + pct 30.297 * max 0 (w - 12438)) 5400
    rcases lt_or_gt_of_ne hw with h | h
    · have h3 : max 0 (w - 26865) < 20919 := max_lt (by norm_num) (by linarith)
      have h4 : 0 ≤ max 0 (w - 47784) := le_max_left _ _
      simp only [pct] at h1 h2 ⊢
      linarith
    · have h3 : max 0 (w - 26865) = w - 26865 := max_eq_right (by linarith)
      have h4 : max 0 (w - 47784) = w - 47784 := max_eq_right (by linarith)
      simp only [pct, h3, h4] at h1 h2 ⊢
      linarith
  refine ⟨?_, rfl, by decide +kernel⟩
  rcases eq_or_ne w 47784 with rfl | hw
  · exact ⟨top.le, fun _ => rfl, fun _ => top⟩
  · exact ⟨(lager hw).le, fun h => absurd h (lager hw).ne, fun h => absurd h hw⟩

/-- The table of 2027 still drops a little where a new row starts: just above € 39.337 the tax is
€ 0,70 lower than at € 39.337, and just above € 80.819 it is € 0,46 lower than at € 80.819. The law
prints € 3.221 and € 18.992, whole euros below the tax at those incomes. At € 39.338 the tax is
still lower than at € 39.337. Before premiums and credits (Wet IB art. 2.10 lid 1). -/
theorem tabel_2027_daalt_op_de_grenzen {ε : Euro} (h0 : 0 < ε) :
    (ε ≤ 41482 → Box1.belastingWerkEnWoning Box1.tarief2027 (39337 + ε)
      = Box1.belastingWerkEnWoning Box1.tarief2027 39337 - 0.7003 + pct 38.02 * ε) ∧
    Box1.belastingWerkEnWoning Box1.tarief2027 (80819 + ε)
      = Box1.belastingWerkEnWoning Box1.tarief2027 80819 - 0.4564 + pct 49.50 * ε ∧
    Box1.belastingWerkEnWoning Box1.tarief2027 39338
      < Box1.belastingWerkEnWoning Box1.tarief2027 39337 := by
  refine ⟨fun h1 => ?_, ?_, by decide +kernel⟩
  · rw [tarief_rij2 (by linarith) (by linarith), tarief_rij1 (by norm_num) le_rfl]
    simp only [pct]; ring
  · rw [tarief_rij3 (by linarith), tarief_rij2 (by norm_num) le_rfl]
    simp only [pct]; ring

/-- In box 2 one whole euro more of income never lowers the tax in 2027. In 2026 it did: € 68.844 is
taxed € 16.866,31 and € 68.843 is taxed € 16.866,535. In 2027 the table drops by only € 0,105 at
€ 68.843, less than the 23,5 cents or more that a whole extra euro costs (Wet IB art. 2.12). -/
theorem box2_hele_euro_meer_in_2027 {x y : Euro} (h : x + 1 ≤ y) :
    Box2.belastingAanmerkelijkBelang Box2.p2027 x ≤ Box2.belastingAanmerkelijkBelang Box2.p2027 y ∧
      Box2.belastingAanmerkelijkBelang Box2.p2026 68844
        < Box2.belastingAanmerkelijkBelang Box2.p2026 68843 := by
  refine ⟨?_, by decide +kernel⟩
  unfold Box2.belastingAanmerkelijkBelang
  split_ifs <;> norm_num [Box2.p2027, pct] at * <;> linarith

end NlTax.Theorems.Jaar2027
