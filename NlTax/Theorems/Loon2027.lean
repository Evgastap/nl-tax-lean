import NlTax.Toeslagen
import NlTax.Theorems.MarginaleDruk

/-!
# Helpers: what an employee with only a wage owes in 2027

The 2027 tax table and credits as straight pieces, and the household of `NlTax.Toeslagen` without
savings under the rules of 2027. `NlTax.Theorems.Jaar2027` uses them. The 2026 counterparts are in
`NlTax.Theorems.MarginaleDruk` and `NlTax.Theorems.Toeslagen`.

The second half is a small checker. `Formule` writes a function of the wage that is made of straight
pieces, `nergensNegatief` checks piece by piece that it is nowhere below nil, and `nietNegatief`
turns that check into a proof for every wage. `besteedbaar_formule` gives the formula of a household
without a partner for the figures of any year.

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
  rw [ahk_eq, mz_r (by linarith : 30910 ≤ v),
    max_eq_left (show 3164 - pct 6.340 * (v - 30910) ≤ 0 by norm_num [pct]; linarith)]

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

/-! ### Checking a claim for every wage at once

Tax, credits and toeslagen are straight lines between the wages where a rule starts or stops. So a
claim about every wage comes down to finitely many lines, and a line that is at least nil at both
ends of a piece is so on the whole piece. `Formule` writes such a function down, `nergensNegatief`
checks its lines one by one, and `nietNegatief` says that this check is a proof for every wage. -/

/-- A function of the wage made of straight pieces. -/
@[modelkeuze "hulpmiddel voor bewijzen: een functie van het loon uit rechte stukken"]
inductive Formule where
  /-- A fixed amount. -/
  | vast (c : ℚ)
  /-- The wage. -/
  | loon
  /-- A sum. -/
  | som (f g : Formule)
  /-- A difference. -/
  | verschil (f g : Formule)
  /-- A percentage of something. -/
  | keer (c : ℚ) (f : Formule)
  /-- The highest of two. -/
  | hoogste (f g : Formule)
  /-- The lowest of two. -/
  | laagste (f g : Formule)
  /-- `f` for a wage up to and including `c`, `g` above it. -/
  | totEnMet (c : ℚ) (f g : Formule)

namespace Formule

/-- The value of a formula at the wage `x`. -/
@[modelkeuze "hulpmiddel voor bewijzen: de waarde van een formule"]
def waarde (x : ℚ) : Formule → ℚ
  | vast c => c
  | loon => x
  | som f g => waarde x f + waarde x g
  | verschil f g => waarde x f - waarde x g
  | keer c f => c * waarde x f
  | hoogste f g => max (waarde x f) (waarde x g)
  | laagste f g => min (waarde x f) (waarde x g)
  | totEnMet c f g => if x ≤ c then waarde x f else waarde x g

/-- Whether the line `l.1 + l.2 * x` is at least nil for `a < x ≤ b`, or for every `x > a` when
there is no `b`: it is so at both ends, or at `a` and it does not fall. -/
@[modelkeuze "hulpmiddel voor bewijzen: een lijn die op een stuk niet onder nihil komt"]
def lijnNietNegatief (a : ℚ) (b : Option ℚ) (l : ℚ × ℚ) : Bool :=
  decide (0 ≤ l.1 + l.2 * a) &&
    match b with
    | some b => decide (0 ≤ l.1 + l.2 * b)
    | none => decide (0 ≤ l.2)

/-- The line `(p, q)`, meaning `p + q * x`, that the formula follows for `a < x ≤ b`; `none` when
the check cannot tell that it is one line there. -/
@[modelkeuze "hulpmiddel voor bewijzen: de lijn van een formule op een stuk"]
def lijn (a : ℚ) (b : Option ℚ) : Formule → Option (ℚ × ℚ)
  | vast c => some (c, 0)
  | loon => some (0, 1)
  | som f g => (lijn a b f).bind fun l => (lijn a b g).map fun m => (l.1 + m.1, l.2 + m.2)
  | verschil f g => (lijn a b f).bind fun l => (lijn a b g).map fun m => (l.1 - m.1, l.2 - m.2)
  | keer c f => (lijn a b f).map fun l => (c * l.1, c * l.2)
  | hoogste f g => (lijn a b f).bind fun l => (lijn a b g).bind fun m =>
      if lijnNietNegatief a b (l.1 - m.1, l.2 - m.2) then some l
      else if lijnNietNegatief a b (m.1 - l.1, m.2 - l.2) then some m else none
  | laagste f g => (lijn a b f).bind fun l => (lijn a b g).bind fun m =>
      if lijnNietNegatief a b (l.1 - m.1, l.2 - m.2) then some m
      else if lijnNietNegatief a b (m.1 - l.1, m.2 - l.2) then some l else none
  | totEnMet c f g =>
      if b.any fun b => decide (b ≤ c) then lijn a b f
      else if c ≤ a then lijn a b g else none

/-- Whether the formula is at least nil for every wage above `a`, checked line by line on the pieces
between the points `a`, `c₁`, `c₂`, … of the list and above the last one. -/
@[modelkeuze "hulpmiddel voor bewijzen: de toets op alle stukken"]
def nergensNegatief (f : Formule) : ℚ → List ℚ → Bool
  | a, [] => (lijn a none f).any (lijnNietNegatief a none)
  | a, c :: r => (lijn a (some c) f).any (lijnNietNegatief a (some c)) && nergensNegatief f c r

/-- A line that passes the check is at least nil on the whole piece. -/
lemma lijnNietNegatief_klopt {a x : ℚ} {b : Option ℚ} {l : ℚ × ℚ}
    (h : lijnNietNegatief a b l = true) (ha : a < x) (hb : ∀ c ∈ b, x ≤ c) :
    0 ≤ l.1 + l.2 * x := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have h1 := of_decide_eq_true h1
  rcases le_total 0 l.2 with hq | hq
  · linarith [mul_le_mul_of_nonneg_left ha.le hq]
  · cases b with
    | none => linarith [mul_le_mul_of_nonneg_left ha.le (of_decide_eq_true h2)]
    | some c => linarith [mul_le_mul_of_nonpos_left (hb c rfl) hq, of_decide_eq_true h2]

/-- The line found for a piece gives the value of the formula there. -/
lemma lijn_klopt {a x : ℚ} {b : Option ℚ} (ha : a < x) (hb : ∀ c ∈ b, x ≤ c) (f : Formule) :
    ∀ l, lijn a b f = some l → waarde x f = l.1 + l.2 * x := by
  induction f with
  | vast c => intro l h; obtain rfl := Option.some.inj h; simp [waarde]
  | loon => intro l h; obtain rfl := Option.some.inj h; simp [waarde]
  | som f g hf hg =>
    intro l h
    simp only [lijn, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨l, h1, m, h2, rfl⟩ := h
    simp only [waarde, hf l h1, hg m h2]; ring
  | verschil f g hf hg =>
    intro l h
    simp only [lijn, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨l, h1, m, h2, rfl⟩ := h
    simp only [waarde, hf l h1, hg m h2]; ring
  | keer c f hf =>
    intro l h
    simp only [lijn, Option.map_eq_some_iff] at h
    obtain ⟨l, h1, rfl⟩ := h
    simp only [waarde, hf l h1]; ring
  | hoogste f g hf hg =>
    intro k h
    simp only [lijn, Option.bind_eq_some_iff] at h
    obtain ⟨l, h1, m, h2, h⟩ := h
    rw [waarde, hf l h1, hg m h2]
    by_cases h3 : lijnNietNegatief a b (l.1 - m.1, l.2 - m.2) = true
    · rw [ite_eq_left h3] at h
      obtain rfl := Option.some.inj h
      have h5 : 0 ≤ l.1 - m.1 + (l.2 - m.2) * x := lijnNietNegatief_klopt h3 ha hb
      exact max_eq_left (by linarith)
    rw [ite_eq_right h3] at h
    by_cases h4 : lijnNietNegatief a b (m.1 - l.1, m.2 - l.2) = true
    · rw [ite_eq_left h4] at h
      obtain rfl := Option.some.inj h
      have h5 : 0 ≤ m.1 - l.1 + (m.2 - l.2) * x := lijnNietNegatief_klopt h4 ha hb
      exact max_eq_right (by linarith)
    · rw [ite_eq_right h4] at h
      exact absurd h (by simp)
  | laagste f g hf hg =>
    intro k h
    simp only [lijn, Option.bind_eq_some_iff] at h
    obtain ⟨l, h1, m, h2, h⟩ := h
    rw [waarde, hf l h1, hg m h2]
    by_cases h3 : lijnNietNegatief a b (l.1 - m.1, l.2 - m.2) = true
    · rw [ite_eq_left h3] at h
      obtain rfl := Option.some.inj h
      have h5 : 0 ≤ l.1 - m.1 + (l.2 - m.2) * x := lijnNietNegatief_klopt h3 ha hb
      exact min_eq_right (by linarith)
    rw [ite_eq_right h3] at h
    by_cases h4 : lijnNietNegatief a b (m.1 - l.1, m.2 - l.2) = true
    · rw [ite_eq_left h4] at h
      obtain rfl := Option.some.inj h
      have h5 : 0 ≤ m.1 - l.1 + (m.2 - l.2) * x := lijnNietNegatief_klopt h4 ha hb
      exact min_eq_left (by linarith)
    · rw [ite_eq_right h4] at h
      exact absurd h (by simp)
  | totEnMet c f g hf hg =>
    intro l h
    rw [lijn] at h
    rw [waarde]
    by_cases h3 : (b.any fun b => decide (b ≤ c)) = true
    · rw [ite_eq_left h3] at h
      cases b with
      | none => exact absurd h3 (by simp)
      | some e => rw [ite_eq_left ((hb e rfl).trans (of_decide_eq_true h3)), hf l h]
    rw [ite_eq_right h3] at h
    by_cases h4 : c ≤ a
    · rw [ite_eq_left h4] at h
      rw [ite_eq_right (not_le.mpr (h4.trans_lt ha)), hg l h]
    · rw [ite_eq_right h4] at h
      exact absurd h (by simp)

/-- If the check passes, the formula is at least nil for every wage above `a`. -/
lemma nietNegatief {f : Formule} {x : ℚ} (r : List ℚ) :
    ∀ {a : ℚ}, nergensNegatief f a r = true → a < x → 0 ≤ waarde x f := by
  have stuk {a : ℚ} {b : Option ℚ} (h : (lijn a b f).any (lijnNietNegatief a b) = true)
      (ha : a < x) (hb : ∀ c ∈ b, x ≤ c) : 0 ≤ waarde x f := by
    cases hl : lijn a b f with
    | none => rw [hl] at h; exact absurd h (by simp)
    | some l =>
      rw [hl] at h
      rw [lijn_klopt ha hb f l hl]
      exact lijnNietNegatief_klopt h ha hb
  induction r with
  | nil => exact fun h ha => stuk h ha (by simp)
  | cons c r ih =>
    intro a h ha
    rw [nergensNegatief, Bool.and_eq_true] at h
    rcases le_or_gt x c with hx | hx
    · exact stuk h.1 ha (by simpa using hx)
    · exact ih h.2 hx

end Formule

open Formule

/-! ### The formulas of an employee without a partner

With the figures of any year `p` or `r`. -/

/-- The part of the wage above `g`. -/
@[modelkeuze "formule van 'voor zover meer dan'"]
def bovenF (g : ℚ) : Formule := hoogste (vast 0) (verschil loon (vast g))

/-- An amount that falls by `q` per euro of wage above `g`, down to nil. -/
@[modelkeuze "formule van een bedrag dat met het loon daalt tot nihil"]
def dalendF (f : Formule) (q g : ℚ) : Formule := hoogste (vast 0) (verschil f (keer q (bovenF g)))

/-- The tax table. -/
@[artikel "Wet IB 2001" "2.10 lid 1"]
def tabelF (p : Box1.Tariefparameters) : Formule :=
  totEnMet 0 (vast 0) <| totEnMet p.grensEersteSchijf (keer p.percentageEersteSchijf loon) <|
    totEnMet p.grensTweedeSchijf
      (som (vast p.bedragTweedeSchijf)
        (keer p.percentageTweedeSchijf (verschil loon (vast p.grensEersteSchijf))))
      (som (vast p.bedragDerdeSchijf)
        (keer p.percentageDerdeSchijf (verschil loon (vast p.grensTweedeSchijf))))

/-- The arbeidskorting. -/
@[artikel "Wet IB 2001" "8.11 lid 2 eerste volzin"]
def arbeidskortingF (p : Heffingskortingen.Parameters) : Formule :=
  let a := laagste (keer p.akPercentageA loon) (vast p.akMaximumA)
  let ab := laagste (som a (keer p.akPercentageB (bovenF p.akGrensB))) (vast p.akMaximumB)
  let abc := laagste (som ab (keer p.akPercentageC (bovenF p.akGrensC))) (vast p.akMaximumC)
  dalendF abc p.akAfbouwpercentage p.akAfbouwgrens

/-- Income tax and premiums (27,65%, in 2026 and 2027) after the algemene heffingskorting, the
arbeidskorting and, for a parent, the IACK. -/
@[artikel "Wet IB 2001" "2.7, 2.10, 8.8, 8.10, 8.11, 8.14a; Wfsv 9, 10"]
def verschuldigdF (j : Jaar) (ouder : Bool) : Formule :=
  let p := j.kortingen
  hoogste (vast 0) (verschil
    (som (tabelF j.box1.tarief)
      (keer (pct 27.65) (laagste (hoogste (vast 0) loon) (vast j.box1.tarief.grensEersteSchijf))))
    (som (som (dalendF (vast p.ahkBedrag) p.ahkAfbouwpercentage p.ahkAfbouwgrens)
        (arbeidskortingF p))
      (if ouder then laagste (keer p.iackPercentage (bovenF p.iackGrens)) (vast p.iackMaximum)
        else vast 0)))

/-- The zorgtoeslag for the year. -/
@[artikel "Wet op de zorgtoeslag" "2"]
def zorgtoeslagF (p : Zorgtoeslag.Parameters) : Formule :=
  hoogste (vast 0) (verschil (vast p.standaardpremie)
    (som (vast (p.percentageAlleenstaande * p.drempelinkomen))
      (keer p.percentageBovenDrempel (bovenF p.drempelinkomen))))

/-- The kindgebonden budget for the year, with `k` children under 12. -/
@[artikel "Wet op het kindgebonden budget" "2"]
def kindgebondenBudgetF (p : KindgebondenBudget.Parameters) (k : ℕ) : Formule :=
  if k = 0 then vast 0
  else dalendF (vast (KindgebondenBudget.somBedragen p k 0 0 + p.verhogingAlleenstaandeOuder))
    p.afbouwpercentage p.drempelinkomen

/-- The huurtoeslag for the year, with `n` persons and a rent of `R` a month. -/
@[artikel "Wet op de huurtoeslag" "21"]
def huurtoeslagF (p : Huurtoeslag.Parameters) (n : ℕ) (R : Euro) : Formule :=
  keer 12 (dalendF (vast (Huurtoeslag.huurtoeslagVoorInkomen p n false R))
    (Huurtoeslag.afbouwpercentage p n / 12) (Huurtoeslag.minimumInkomensijkpunt p n))

/-- What an employee without a partner or savings has to spend, before rounding, with `k` children
under 12 and a rent of `R` a month. -/
@[modelkeuze "formule van het besteedbaar inkomen zonder partner"]
def besteedbaarF (r : Jaarregels) (k : ℕ) (R : Euro) : Formule :=
  som (verschil loon (verschuldigdF r.inkomstenbelasting (decide (0 < k))))
    (som (som (zorgtoeslagF r.zorgtoeslag) (kindgebondenBudgetF r.kindgebondenBudget k))
      (huurtoeslagF r.huurtoeslag (1 + k) R))

/-- The household formula is what the model gives, for any year of which the tax formula is right
and in which the household passes the wealth tests. -/
lemma besteedbaar_formule (r : Jaarregels) (k : ℕ) (R x : Euro)
    (hb : ∀ w b, verschuldigd r.inkomstenbelasting
      { overigInkomenWerkEnWoning := w, arbeidsinkomen := w, iackRecht := b }
        = waarde w (verschuldigdF r.inkomstenbelasting b))
    (h0 : waarde 0 (verschuldigdF r.inkomstenbelasting false) = 0)
    (hti : toetsingsinkomen { kinderen := k, huur := R } x r = x)
    (ht : Zorgtoeslag.vermogenstoets r.zorgtoeslag
          (awirHuishouden { kinderen := k, huur := R } x r) = true ∧
        KindgebondenBudget.vermogenstoets r.kindgebondenBudget
          (awirHuishouden { kinderen := k, huur := R } x r) = true ∧
        Awir.vermogenstoets r.huurtoeslag.awir
          (awirHuishouden { kinderen := k, huur := R } x r) = true) :
    besteedbaarVoorAfronding { kinderen := k, huur := R } x r = waarde x (besteedbaarF r k R) := by
  obtain ⟨t1, t2, t3⟩ := ht
  have ha : aangifte { kinderen := k, huur := R } x
      = { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, iackRecht := decide (0 < k) } := by
    simp [aangifte]
  have hp : aangiftePartner { kinderen := k, huur := R } x
      = { overigInkomenWerkEnWoning := 0, arbeidsinkomen := 0, iackRecht := false } := by
    simp [aangiftePartner]
  have ho : kinderopvangtoeslagVoorAfronding { kinderen := k, huur := R } x r = 0 := by
    simp [kinderopvangtoeslagVoorAfronding, Kinderopvangtoeslag.somMaandbedragen,
      Kinderopvangtoeslag.bedragInMaand, Kinderopvangtoeslag.toeslagInMaand,
      Kinderopvangtoeslag.eersteKind, Awir.maanden]
  have hz : Zorgtoeslag.zorgtoeslagJaarbedrag r.zorgtoeslag false true x
      = waarde x (zorgtoeslagF r.zorgtoeslag) := rfl
  have hk : KindgebondenBudget.kindgebondenBudgetJaarbedrag r.kindgebondenBudget false k 0 0 x
      = waarde x (kindgebondenBudgetF r.kindgebondenBudget k) := by
    unfold KindgebondenBudget.kindgebondenBudgetJaarbedrag kindgebondenBudgetF
    split_ifs <;> first | rfl | contradiction
  have hh : 12 * Huurtoeslag.huurtoeslagInMaand r.huurtoeslag (1 + k) false R x
      = waarde x (huurtoeslagF r.huurtoeslag (1 + k) R) := by
    rw [Huurtoeslag.huurtoeslagInMaand, Huurtoeslag.afbouw, mul_comm (voorZoverMeerDan _ _)]
    rfl
  have hn : aantalPersonen { kinderen := k, huur := R } = 1 + k := by simp [aantalPersonen]
  rw [besteedbaarVoorAfronding, toeslagenVoorAfronding, belasting, ha, hp, hb, hb, h0, ho,
    zorgtoeslagVoorAfronding, kindgebondenBudgetVoorAfronding, huurtoeslagVoorAfronding, t1, t2, t3,
    hti, hn]
  simp only [↓reduceIte, Option.isSome_none, Option.getD_none, hz, hk, hh, besteedbaarF, waarde]
  ring

/-- What an employee owes in 2027, as a formula. -/
lemma verschuldigd_formule_2027 (w : Euro) (b : Bool) :
    verschuldigd jaar2027 { overigInkomenWerkEnWoning := w, arbeidsinkomen := w, iackRecht := b }
      = waarde w (verschuldigdF jaar2027 b) := by
  rw [verschuldigd_loon]
  cases b <;> rfl

/-- What an employee without a partner or savings has to spend in 2027, as a formula. -/
lemma besteedbaar_formule_2027 (k : ℕ) (R x : Euro) :
    besteedbaarVoorAfronding { kinderen := k, huur := R } x regels2027
      = waarde x (besteedbaarF regels2027 k R) :=
  besteedbaar_formule regels2027 k R x verschuldigd_formule_2027 (by decide +kernel)
    (by rw [toetsingsinkomen_loon _ rfl]; simp) (vermogenstoetsen _ rfl x)

end NlTax.Theorems.Loon2027
