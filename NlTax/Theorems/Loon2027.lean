import NlTax.Toeslagen
import NlTax.Theorems.MarginaleDruk

/-!
# Helpers: what an employee with only a wage owes in 2027

The 2027 tax table and credits as straight pieces, and the household of `NlTax.Toeslagen` without
savings under the rules of 2027. `NlTax.Theorems.Jaar2027` uses them. The 2026 counterparts are in
`NlTax.Theorems.MarginaleDruk` and `NlTax.Theorems.Toeslagen`.

Numbers that come back in the statements, where a credit reaches a limit
* 102900000/8273, about € 12.438,05: the first part of the arbeidskorting reaches € 1.029. The
  second part starts at € 12.438, so for 5 cents both build up.
* 271311362/10099, about € 26.865,17: the second part reaches € 5.400. The third part starts at
  € 26.865, so for 17 cents both build up.
* 89310685/1869, about € 47.785,28: the third part would reach € 5.791. The phase-out starts just
  before that, at € 47.784.
* 7304944/229, about € 31.899,32: the IACK reaches its maximum of € 2.927.
* 25618470/317, about € 80.815,36: the algemene heffingskorting reaches nil.
* 89017384/651, about € 136.739,45: the arbeidskorting reaches nil.

Open legal questions: none of its own.
-/

namespace NlTax.Theorems.Loon2027

open NlTax NlTax.Inkomstenbelasting NlTax.Toeslagen

local notation "T" => Box1.belastingWerkEnWoning Box1.tarief2027
local notation "AHK" => Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2027
local notation "AK" => Heffingskortingen.arbeidskorting Heffingskortingen.p2027
local notation "IACK" =>
  Heffingskortingen.inkomensafhankelijkeCombinatiekorting Heffingskortingen.p2027

private lemma mz_l {a g : ℚ} (h : a ≤ g) : max 0 (a - g) = 0 := max_eq_left (by linarith)

private lemma mz_r {a g : ℚ} (h : g ≤ a) : max 0 (a - g) = a - g := max_eq_right (by linarith)

/-! ### The tax table (art. 2.10) and the premium base -/

/-- The table gives nil for an income of nil or less. -/
lemma tarief_nihil {x : Euro} (h0 : x ≤ 0) : T x = 0 := by
  simp [Box1.belastingWerkEnWoning, h0]

/-- First row: 8,19% up to € 39.337. -/
lemma tarief_rij1 {x : Euro} (h0 : 0 ≤ x) (h1 : x ≤ 39337) : T x = pct 8.19 * x := by
  unfold Box1.belastingWerkEnWoning
  split_ifs <;> norm_num [Box1.tarief2027, pct] at * <;> linarith

/-- Second row: € 3.221 plus 38,02% above € 39.337. -/
lemma tarief_rij2 {x : Euro} (h0 : 39337 < x) (h1 : x ≤ 80819) :
    T x = 3221 + pct 38.02 * (x - 39337) := by
  unfold Box1.belastingWerkEnWoning
  split_ifs <;> norm_num [Box1.tarief2027, pct] at * <;> linarith

/-- Third row: € 18.992 plus 49,50% above € 80.819. -/
lemma tarief_rij3 {x : Euro} (h0 : 80819 < x) : T x = 18992 + pct 49.50 * (x - 80819) := by
  have a : ¬ x ≤ 0 := by linarith
  have b : ¬ x ≤ 39337 := by linarith
  have c : ¬ x ≤ 80819 := by linarith
  simp [Box1.belastingWerkEnWoning, Box1.tarief2027, a, b, c]

/-- The premium base below nil is nil. -/
lemma premiebasis_nihil {x : Euro} (h : x ≤ 0) : min (max 0 x) 39337 = 0 := by
  rw [max_eq_left h, min_eq_left (by norm_num)]

/-- The premium base in the first row is the income. -/
lemma premiebasis_rij1 {x : Euro} (h0 : 0 ≤ x) (h1 : x ≤ 39337) : min (max 0 x) 39337 = x := by
  rw [max_eq_right h0, min_eq_left h1]

/-- The premium base above € 39.337 is € 39.337. -/
lemma premiebasis_boven {x : Euro} (h : 39337 ≤ x) : min (max 0 x) 39337 = 39337 := by
  rw [max_eq_right (by linarith), min_eq_right h]

/-! ### The credits (art. 8.10, 8.11, 8.14a) -/

/-- The algemene heffingskorting with the 2027 figures written out. -/
lemma ahk_eq (v : Euro) : AHK v = max 0 (3164 - pct 6.340 * max 0 (v - 30910)) := rfl

/-- The arbeidskorting with the 2027 figures written out. -/
lemma ak_eq (w : Euro) : AK w =
    max 0 (min (min (min (pct 8.273 * w) 1029 + pct 30.297 * max 0 (w - 12438)) 5400
      + pct 1.869 * max 0 (w - 26865)) 5791 - pct 6.51 * max 0 (w - 47784)) := rfl

/-- The full algemene heffingskorting up to € 30.910. -/
lemma ahk_vol {v : Euro} (h : v ≤ 30910) : AHK v = 3164 := by
  rw [ahk_eq, mz_l h, mul_zero, sub_zero, max_eq_right (by norm_num)]

/-- From € 30.910 it falls by 6,340%. -/
lemma ahk_afbouw {v : Euro} (h0 : 30910 ≤ v) (h1 : v ≤ 25618470 / 317) :
    AHK v = 3164 - pct 6.340 * (v - 30910) := by
  rw [ahk_eq, mz_r h0, max_eq_right (by norm_num [pct]; linarith)]

/-- From about € 80.815,36 it is nil. -/
lemma ahk_nihil {v : Euro} (h0 : 25618470 / 317 ≤ v) : AHK v = 0 := by
  rw [ahk_eq, mz_r (by linarith), max_eq_left (by norm_num [pct]; linarith)]

/-- Without a wage there is no arbeidskorting. -/
lemma ak_nihil {w : Euro} (h1 : w ≤ 0) : AK w = 0 := by
  rw [ak_eq, mz_l (by linarith : w ≤ 12438), mz_l (by linarith : w ≤ 26865),
    mz_l (by linarith : w ≤ 47784)]
  simp only [mul_zero, add_zero, sub_zero]
  rw [min_eq_left (show pct 8.273 * w ≤ 1029 by norm_num [pct]; linarith),
    min_eq_left (show pct 8.273 * w ≤ 5400 by norm_num [pct]; linarith),
    min_eq_left (show pct 8.273 * w ≤ 5791 by norm_num [pct]; linarith),
    max_eq_left (show pct 8.273 * w ≤ 0 by norm_num [pct]; linarith)]

/-- Up to € 12.438: 8,273% of the wage. -/
lemma ak_deel_a {w : Euro} (h0 : 0 ≤ w) (h1 : w ≤ 12438) : AK w = pct 8.273 * w := by
  rw [ak_eq, mz_l h1, mz_l (by linarith : w ≤ 26865), mz_l (by linarith : w ≤ 47784)]
  simp only [mul_zero, add_zero, sub_zero]
  rw [min_eq_left (show pct 8.273 * w ≤ 1029 by norm_num [pct]; linarith),
    min_eq_left (show pct 8.273 * w ≤ 5400 by norm_num [pct]; linarith),
    min_eq_left (show pct 8.273 * w ≤ 5791 by norm_num [pct]; linarith),
    max_eq_right (show 0 ≤ pct 8.273 * w by norm_num [pct]; linarith)]

/-- For 5 cents above € 12.438 the first and the second part build up together. -/
lemma ak_deel_ab {w : Euro} (h0 : 12438 ≤ w) (h1 : w ≤ 102900000 / 8273) :
    AK w = pct 8.273 * w + pct 30.297 * (w - 12438) := by
  rw [ak_eq, mz_r h0, mz_l (by linarith : w ≤ 26865), mz_l (by linarith : w ≤ 47784)]
  simp only [mul_zero, add_zero, sub_zero]
  rw [min_eq_left (show pct 8.273 * w ≤ 1029 by norm_num [pct]; linarith),
    min_eq_left (show pct 8.273 * w + pct 30.297 * (w - 12438) ≤ 5400 by
      norm_num [pct]; linarith),
    min_eq_left (show pct 8.273 * w + pct 30.297 * (w - 12438) ≤ 5791 by
      norm_num [pct]; linarith),
    max_eq_right (show 0 ≤ pct 8.273 * w + pct 30.297 * (w - 12438) by
      norm_num [pct]; linarith)]

/-- From about € 12.438,05 to € 26.865: € 1.029 plus 30,297%. -/
lemma ak_deel_b {w : Euro} (h0 : 102900000 / 8273 ≤ w) (h1 : w ≤ 26865) :
    AK w = 1029 + pct 30.297 * (w - 12438) := by
  rw [ak_eq, mz_r (by linarith : 12438 ≤ w), mz_l h1, mz_l (by linarith : w ≤ 47784)]
  simp only [mul_zero, add_zero, sub_zero]
  rw [min_eq_right (show 1029 ≤ pct 8.273 * w by norm_num [pct]; linarith),
    min_eq_left (show 1029 + pct 30.297 * (w - 12438) ≤ 5400 by norm_num [pct]; linarith),
    min_eq_left (show 1029 + pct 30.297 * (w - 12438) ≤ 5791 by norm_num [pct]; linarith),
    max_eq_right (show 0 ≤ 1029 + pct 30.297 * (w - 12438) by norm_num [pct]; linarith)]

/-- For 17 cents above € 26.865 the second and the third part build up together. -/
lemma ak_deel_bc {w : Euro} (h0 : 26865 ≤ w) (h1 : w ≤ 271311362 / 10099) :
    AK w = 1029 + pct 30.297 * (w - 12438) + pct 1.869 * (w - 26865) := by
  rw [ak_eq, mz_r (by linarith : 12438 ≤ w), mz_r h0, mz_l (by linarith : w ≤ 47784)]
  simp only [mul_zero, sub_zero]
  rw [min_eq_right (show 1029 ≤ pct 8.273 * w by norm_num [pct]; linarith),
    min_eq_left (show 1029 + pct 30.297 * (w - 12438) ≤ 5400 by norm_num [pct]; linarith),
    min_eq_left (show 1029 + pct 30.297 * (w - 12438) + pct 1.869 * (w - 26865) ≤ 5791 by
      norm_num [pct]; linarith),
    max_eq_right (show 0 ≤ 1029 + pct 30.297 * (w - 12438) + pct 1.869 * (w - 26865) by
      norm_num [pct]; linarith)]

/-- From about € 26.865,17 to € 47.784: € 5.400 plus 1,869%. -/
lemma ak_deel_c {w : Euro} (h0 : 271311362 / 10099 ≤ w) (h1 : w ≤ 47784) :
    AK w = 5400 + pct 1.869 * (w - 26865) := by
  rw [ak_eq, mz_r (by linarith : 12438 ≤ w), mz_r (by linarith : 26865 ≤ w), mz_l h1]
  simp only [mul_zero, sub_zero]
  rw [min_eq_right (show 1029 ≤ pct 8.273 * w by norm_num [pct]; linarith),
    min_eq_right (show 5400 ≤ 1029 + pct 30.297 * (w - 12438) by norm_num [pct]; linarith),
    min_eq_left (show 5400 + pct 1.869 * (w - 26865) ≤ 5791 by norm_num [pct]; linarith),
    max_eq_right (show 0 ≤ 5400 + pct 1.869 * (w - 26865) by norm_num [pct]; linarith)]

/-- For € 1,28 above € 47.784 the third part still builds up while the phase-out has started. -/
lemma ak_deel_cd {w : Euro} (h0 : 47784 ≤ w) (h1 : w ≤ 89310685 / 1869) :
    AK w = 5400 + pct 1.869 * (w - 26865) - pct 6.51 * (w - 47784) := by
  rw [ak_eq, mz_r (by linarith : 12438 ≤ w), mz_r (by linarith : 26865 ≤ w), mz_r h0]
  rw [min_eq_right (show 1029 ≤ pct 8.273 * w by norm_num [pct]; linarith),
    min_eq_right (show 5400 ≤ 1029 + pct 30.297 * (w - 12438) by norm_num [pct]; linarith),
    min_eq_left (show 5400 + pct 1.869 * (w - 26865) ≤ 5791 by norm_num [pct]; linarith),
    max_eq_right (show 0 ≤ 5400 + pct 1.869 * (w - 26865) - pct 6.51 * (w - 47784) by
      norm_num [pct]; linarith)]

/-- From about € 47.785,28 it falls by 6,51% from € 5.791. -/
lemma ak_afbouw {w : Euro} (h0 : 89310685 / 1869 ≤ w) (h1 : w ≤ 89017384 / 651) :
    AK w = 5791 - pct 6.51 * (w - 47784) := by
  rw [ak_eq, mz_r (by linarith : 12438 ≤ w), mz_r (by linarith : 26865 ≤ w),
    mz_r (by linarith : 47784 ≤ w)]
  rw [min_eq_right (show 1029 ≤ pct 8.273 * w by norm_num [pct]; linarith),
    min_eq_right (show 5400 ≤ 1029 + pct 30.297 * (w - 12438) by norm_num [pct]; linarith),
    min_eq_right (show 5791 ≤ 5400 + pct 1.869 * (w - 26865) by norm_num [pct]; linarith),
    max_eq_right (show 0 ≤ 5791 - pct 6.51 * (w - 47784) by norm_num [pct]; linarith)]

/-- From about € 136.739,45 it is nil. -/
lemma ak_op {w : Euro} (h0 : 89017384 / 651 ≤ w) : AK w = 0 := by
  rw [ak_eq, mz_r (by linarith : 12438 ≤ w), mz_r (by linarith : 26865 ≤ w),
    mz_r (by linarith : 47784 ≤ w)]
  rw [min_eq_right (show 1029 ≤ pct 8.273 * w by norm_num [pct]; linarith),
    min_eq_right (show 5400 ≤ 1029 + pct 30.297 * (w - 12438) by norm_num [pct]; linarith),
    min_eq_right (show 5791 ≤ 5400 + pct 1.869 * (w - 26865) by norm_num [pct]; linarith),
    max_eq_left (show 5791 - pct 6.51 * (w - 47784) ≤ 0 by norm_num [pct]; linarith)]

/-- The IACK with a right: 11,45% above € 6.336, at most € 2.927. -/
lemma iack_eq (w : Euro) : IACK w true = min (pct 11.45 * max 0 (w - 6336)) 2927 := by
  simp [Heffingskortingen.inkomensafhankelijkeCombinatiekorting, voorZoverMeerDan,
    Heffingskortingen.p2027]

/-- Without a right it is nil. -/
lemma iack_zonder_recht (w : Euro) : IACK w false = 0 := by
  simp [Heffingskortingen.inkomensafhankelijkeCombinatiekorting]

/-- Up to € 6.336 it is nil. -/
lemma iack_nihil {w : Euro} (h : w ≤ 6336) : IACK w true = 0 := by
  rw [iack_eq, mz_l h, mul_zero, min_eq_left (by norm_num)]

/-- From € 6.336 it builds up by 11,45%. -/
lemma iack_opbouw {w : Euro} (h0 : 6336 ≤ w) (h1 : w ≤ 7304944 / 229) :
    IACK w true = pct 11.45 * (w - 6336) := by
  rw [iack_eq, mz_r h0, min_eq_left (by norm_num [pct]; linarith)]

/-- From about € 31.899,32 it is at its maximum of € 2.927. -/
lemma iack_max {w : Euro} (h : 7304944 / 229 ≤ w) : IACK w true = 2927 := by
  rw [iack_eq, mz_r (by linarith), min_eq_right (by norm_num [pct]; linarith)]

/-! ### What the employee owes -/

/-- Under the AOW age the credits before the cap are the algemene heffingskorting, the
arbeidskorting and the IACK (Wet IB art. 8.3 to 8.6). -/
lemma kortingen_loon (vz w : Euro) (b : Bool) :
    Heffingskortingen.gecombineerdeHeffingskortingVoorMaximum Heffingskortingen.p2027
      { verzamelinkomen := vz, arbeidsinkomen := w, aow := .nietBereikt, iackRecht := b }
      = AHK vz + AK w + IACK w b := by
  simp only [Heffingskortingen.gecombineerdeHeffingskortingVoorMaximum,
    Heffingskortingen.heffingskortingInkomstenbelasting,
    Heffingskortingen.heffingskortingVolksverzekeringen, Heffingskortingen.heffingskortingAow,
    Heffingskortingen.heffingskortingAnw, Heffingskortingen.heffingskortingWlz,
    Heffingskortingen.deelMetAowDeel, Heffingskortingen.deelZonderAowDeel,
    Heffingskortingen.kortingen, Heffingskortingen.gecombineerdHeffingspercentage,
    Heffingskortingen.premieplichtIngezetene, Heffingskortingen.premieplichtAowFractie,
    Heffingskortingen.ouderenkortingGeldt,
    Heffingskortingen.jonggehandicaptenkorting, Heffingskortingen.jonggehandicaptenkortingGeldt,
    Heffingskortingen.alleenstaandeOuderenkorting, Heffingskortingen.kortingGroeneBeleggingen]
  generalize AHK vz = a
  generalize AK w = c
  generalize IACK w b = d
  norm_num [Heffingskortingen.p2027, pct]
  ring

/-- What an employee with only a wage `w` owes in 2027, with the IACK if `b` (Wet IB art. 2.7, 2.10,
8.8, 8.10, 8.11, 8.14a; Wfsv art. 9, 10). -/
lemma verschuldigd_loon (w : Euro) (b : Bool) :
    verschuldigd jaar2027 { overigInkomenWerkEnWoning := w, arbeidsinkomen := w, iackRecht := b }
      = max 0 (T w + pct 27.65 * min (max 0 w) 39337 - (AHK w + AK w + IACK w b)) := by
  have hn : (0 : ℚ) ≤ Box1.tarief2027.percentageTariefsaanpassing := by
    norm_num [Box1.tarief2027, pct]
  have hpremie : Box1.premieVolksverzekeringen Box1.jaar2027 .onder false w
      = pct 27.65 * min (max 0 w) 39337 := by
    rw [show pct 27.65 = Box1.premiepercentage Box1.premies2027 .onder by
      norm_num [Box1.premiepercentage, Box1.premies2027, pct]]
    rfl
  rw [verschuldigd, Heffingskortingen.verschuldigd_eq]
  simp [gecombineerdeInkomensheffing, heffingBox1, belastingSparenEnBeleggen,
    persoon, verzamelinkomen, inkomenWerkEnWoning, belastbaarInkomenWerkEnWoning,
    persoonsgebondenAftrekBox1, saldoEigenWoning, grondslagverminderendePosten,
    aftrekbareKostenEigenWoning, belastbaarInkomenSparenEnBeleggen, voordeelSparenEnBeleggen,
    inkomenAanmerkelijkBelangNaAftrek_of_zero,
    Box3.belastbaarInkomenSparenEnBeleggen, Box3.inkomenVoorPersoonsgebondenAftrek,
    Box3.belastingBox3, Box1.gecombineerdeHeffingBox1, Box1.somGrondslagverminderendePosten,
    Box1.belastingBox1, Box1.tariefsaanpassing, Box1.tabel, jaar2027, verminderdTotNihil,
    voorZoverMeerDan, Box3.p2027Wettekst, Box3.voordeelUitSparenEnBeleggen,
    Box3.effectiefRendementspercentage, Box3.rendement, Box3.rendementsgrondslag,
    Box3.grondslagSparenEnBeleggen, Box3.schuldenInAanmerking, Box3.schuldendrempelVan,
    Box3.heffingvrijVermogenVan]
  rw [show Box1.jaar2027.tarief = Box1.tarief2027 from rfl,
    min_eq_right (mul_nonneg hn (le_max_left _ _)), add_zero, kortingen_loon]
  simp only [aowPositie, hpremie]

/-- The verzamelinkomen of an employee with only wage `w` is `w` (art. 2.18). -/
lemma verzamelinkomen_loon (w : Euro) (b : Bool) :
    verzamelinkomen jaar2027
      { overigInkomenWerkEnWoning := w, arbeidsinkomen := w, iackRecht := b } = w := by
  simp [verzamelinkomen, inkomenWerkEnWoning, persoonsgebondenAftrekBox1, saldoEigenWoning,
    belastbaarInkomenSparenEnBeleggen, voordeelSparenEnBeleggen,
    inkomenAanmerkelijkBelangNaAftrek_of_zero, Box3.belastbaarInkomenSparenEnBeleggen,
    Box3.inkomenVoorPersoonsgebondenAftrek, verminderdTotNihil, jaar2027, voorZoverMeerDan,
    Box3.p2027Wettekst, Box3.voordeelUitSparenEnBeleggen, Box3.effectiefRendementspercentage,
    Box3.rendement, Box3.rendementsgrondslag, Box3.grondslagSparenEnBeleggen,
    Box3.schuldenInAanmerking, Box3.schuldendrempelVan, Box3.heffingvrijVermogenVan]

/-! ### The household without savings -/

/-- Without savings the claimant's return holds only the wage. -/
lemma aangifte_eq (h : Werknemershuishouden) (hs : h.spaargeld = 0) (x : Euro) :
    aangifte h x =
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x,
        iackRecht := (aangifte h x).iackRecht } := by
  simp only [aangifte, hs, zero_div, ite_self]

/-- Without savings the partner's return holds only his wage. -/
lemma aangiftePartner_eq (h : Werknemershuishouden) (hs : h.spaargeld = 0) (x : Euro) :
    aangiftePartner h x =
      { overigInkomenWerkEnWoning := h.partner.getD 0, arbeidsinkomen := h.partner.getD 0,
        iackRecht := (aangiftePartner h x).iackRecht } := by
  simp only [aangiftePartner, hs, zero_div, ite_self]

/-- Without savings, the income that the toeslagen look at in 2027 is the wage, plus the partner's
wage. -/
lemma toetsingsinkomen_loon (h : Werknemershuishouden) (hs : h.spaargeld = 0) (x : Euro) :
    toetsingsinkomen h x regels2027 = x + h.partner.getD 0 := by
  rw [toetsingsinkomen, aangifte_eq h hs, aangiftePartner_eq h hs]
  simp only [verzamelinkomen_loon]
  rcases h.partner with _ | p <;> simp

/-- Without savings every wealth test passes in 2027. -/
lemma vermogenstoetsen (h : Werknemershuishouden) (hs : h.spaargeld = 0) (x : Euro) :
    Zorgtoeslag.vermogenstoets Zorgtoeslag.p2027 (awirHuishouden h x regels2027) = true ∧
      KindgebondenBudget.vermogenstoets KindgebondenBudget.p2027
        (awirHuishouden h x regels2027) = true ∧
      Awir.vermogenstoets Huurtoeslag.p2027.awir (awirHuishouden h x regels2027) = true := by
  simp only [Zorgtoeslag.vermogenstoets, KindgebondenBudget.vermogenstoets, Awir.vermogenstoets,
    Awir.binnenVermogensgrens, awirHuishouden, hs]
  split_ifs <;> norm_num [Zorgtoeslag.p2027, KindgebondenBudget.p2027, Huurtoeslag.p2027,
    Awir.p2027]

end NlTax.Theorems.Loon2027
