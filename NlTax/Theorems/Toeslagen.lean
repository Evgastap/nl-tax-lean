import NlTax.Toeslagen
import NlTax.Theorems.MarginaleDruk

/-!
# What a household keeps of one more euro of wage, with the toeslagen (2026)

The household model is `NlTax.Toeslagen`: income tax and premiums of the whole assessment, and
the four toeslagen on the toetsingsinkomen that the assessment gives.

In this file
* Three example households: a single renter, a single parent with two young children who rents,
  and a couple with two young children in a day nursery.
* The toetsingsinkomen is the wage (no savings); the rate at which each toeslag falls per
  euro of toetsingsinkomen; where the kindgebonden budget of two children ends; rounding moves an
  award by at most 50 cents.
* A parent with the IACK pays no income tax up to a wage of ≈ € 31.651,48.
* The combined marginal rates: the single renter keeps 19 to 17 cents of each extra euro from
  € 29.736 to € 39.507, the single parent less than 30 cents from ≈ € 31.651 to € 51.335 and
  less than 17 cents from ≈ € 32.719 to € 41.028; the couple keeps 92,4 cents inside one row of
  the childcare table but loses € 201 or € 228 where a row ends.
* Cliffs: the € 24 minimum, the wealth limits of the huurtoeslag and of the zorgtoeslag and
  kindgebonden budget, and the age of 21 in the huurtoeslag.

Notes
* Rates are about the yearly amounts before rounding (`besteedbaarVoorAfronding`); the cliffs
  are about the awards (`besteedbaar`).
* At € 38.883 the printed table of art. 2.10 lid 1 lowers the tax by € 0,52 once; the rates
  on both sides are stated separately.
* The first-child rule of the kinderopvangtoeslag (more hours can give less toeslag) is
  `Kinderopvangtoeslag.meer_uren_minder_toeslag`; it is about hours, not wage.

Left out: what the model file leaves out. Open legal questions: none of its own.
-/

namespace NlTax.Theorems.Toeslagen

open NlTax NlTax.Inkomstenbelasting NlTax.Toeslagen NlTax.Theorems.MarginaleDruk

local notation "T" => Box1.belastingWerkEnWoning Box1.tarief2026
local notation "AHK" => Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026
local notation "AK" => Heffingskortingen.arbeidskorting Heffingskortingen.p2026
local notation "IACK" =>
  Heffingskortingen.inkomensafhankelijkeCombinatiekorting Heffingskortingen.p2026

/-! ## The households -/

/-- A single renter: no partner, no children, no savings, rent `huur` a month. -/
@[modelkeuze "voorbeeldhuishouden: alleenstaande huurder"]
def alleenstaandeHuurder (huur : Euro) : Huishouden := { huur := huur }

/-- A single parent with two children under 12 who rents for `huur` a month, no savings. -/
@[modelkeuze "voorbeeldhuishouden: alleenstaande ouder met twee jonge kinderen die huurt"]
def alleenstaandeOuder (huur : Euro) : Huishouden := { huur := huur, kinderen := 2 }

/-- One child in a day nursery for 100 hours a month at € 11,23 an hour, the maximum price. -/
@[modelkeuze "voorbeeld: kind 100 uur per maand in de dagopvang tegen € 11,23"]
def kindInDagopvang : Kinderopvangtoeslag.Kind := ⟨fun _ => ⟨.dagopvang, 100, 11.23⟩⟩

/-- A couple: the partner earns € 40.000, two children under 12 each in a day nursery
(`kindInDagopvang`), no rent, no savings. The claimant is the one whose wage changes. -/
@[modelkeuze "voorbeeldhuishouden: paar met twee kinderen in de dagopvang"]
def paarMetOpvang : Huishouden :=
  { partner := some 40000, kinderen := 2, opvang := [kindInDagopvang, kindInDagopvang] }

/-! ## Helpers -/

/-- The premium base in the first row is the income. -/
private lemma pb_mid {x : Euro} (h0 : 0 ≤ x) (h1 : x ≤ 38883) : min (max 0 x) 38883 = x := by
  rw [max_eq_right h0, min_eq_left h1]

/-- The premium base above € 38.883 is € 38.883. -/
private lemma pb_high {x : Euro} (h : 38883 ≤ x) : min (max 0 x) 38883 = 38883 := by
  rw [max_eq_right (by linarith), min_eq_right h]

/-- Under the AOW age the credits before the cap are the algemene heffingskorting, the
arbeidskorting and the IACK (art. 8.3 to 8.6). -/
lemma credits_met_iack (vz w : Euro) (b : Bool) :
    Heffingskortingen.gecombineerdeHeffingskortingVoorMaximum Heffingskortingen.p2026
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
  norm_num [Heffingskortingen.p2026, pct]
  ring

/-- What an employee with only wage `w` and IACK right `b` owes (art. 2.7, 2.10, 8.8, 8.10,
8.11, 8.14a; Wfsv art. 9, 10). -/
lemma verschuldigd_loon (w : Euro) (b : Bool) :
    verschuldigd jaar2026 { overigInkomenWerkEnWoning := w, arbeidsinkomen := w, iackRecht := b }
      = max 0 (T w + pct 27.65 * min (max 0 w) 38883 - (AHK w + AK w + IACK w b)) := by
  have hn : (0 : ℚ) ≤ Box1.tarief2026.percentageTariefsaanpassing := by
    norm_num [Box1.tarief2026, pct]
  rw [verschuldigd, Heffingskortingen.verschuldigd_eq]
  simp [gecombineerdeInkomensheffing, heffingBox1, belastingSparenEnBeleggen,
    persoon, verzamelinkomen, inkomenWerkEnWoning, belastbaarInkomenWerkEnWoning,
    persoonsgebondenAftrekBox1, saldoEigenWoning, grondslagverminderendePosten,
    aftrekbareKostenEigenWoning, belastbaarInkomenSparenEnBeleggen, voordeelSparenEnBeleggen,
    inkomenAanmerkelijkBelangNaAftrek_of_zero,
    Box3.belastbaarInkomenSparenEnBeleggen, Box3.inkomenVoorPersoonsgebondenAftrek,
    Box3.belastingBox3, Box1.gecombineerdeHeffingBox1, Box1.somGrondslagverminderendePosten,
    Box1.belastingBox1, Box1.tariefsaanpassing, Box1.tabel, jaar2026, verminderdTotNihil,
    voorZoverMeerDan, Box3.p2026Wettekst, Box3.voordeelUitSparenEnBeleggen,
    Box3.effectiefRendementspercentage, Box3.rendement, Box3.rendementsgrondslag,
    Box3.grondslagSparenEnBeleggen, Box3.schuldenInAanmerking, Box3.schuldendrempelVan,
    Box3.heffingvrijVermogenVan]
  rw [show Box1.jaar2026.tarief = Box1.tarief2026 from rfl,
    min_eq_right (mul_nonneg hn (le_max_left _ _)), add_zero, credits_met_iack, premium_eq]
  simp only [aowPositie, premium_rate_under_aow_age]

/-- The verzamelinkomen of an employee with only wage `w` is `w` (art. 2.18). -/
lemma verzamelinkomen_loon (w : Euro) (b : Bool) :
    verzamelinkomen jaar2026
      { overigInkomenWerkEnWoning := w, arbeidsinkomen := w, iackRecht := b } = w := by
  simp [verzamelinkomen, inkomenWerkEnWoning, persoonsgebondenAftrekBox1, saldoEigenWoning,
    belastbaarInkomenSparenEnBeleggen, voordeelSparenEnBeleggen,
    inkomenAanmerkelijkBelangNaAftrek_of_zero, Box3.belastbaarInkomenSparenEnBeleggen,
    Box3.inkomenVoorPersoonsgebondenAftrek, verminderdTotNihil, jaar2026, voorZoverMeerDan,
    Box3.p2026Wettekst, Box3.voordeelUitSparenEnBeleggen, Box3.effectiefRendementspercentage,
    Box3.rendement, Box3.rendementsgrondslag, Box3.grondslagSparenEnBeleggen,
    Box3.schuldenInAanmerking, Box3.schuldendrempelVan, Box3.heffingvrijVermogenVan]

/-- Without savings the claimant's return holds only the wage. -/
lemma aangifte_eq (h : Huishouden) (hs : h.spaargeld = 0) (x : Euro) :
    aangifte h x =
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x,
        iackRecht := (aangifte h x).iackRecht } := by
  simp only [aangifte, hs, zero_div, ite_self]

/-- Without savings the partner's return holds only his wage. -/
lemma aangiftePartner_eq (h : Huishouden) (hs : h.spaargeld = 0) (x : Euro) :
    aangiftePartner h x =
      { overigInkomenWerkEnWoning := h.partner.getD 0, arbeidsinkomen := h.partner.getD 0,
        iackRecht := (aangiftePartner h x).iackRecht } := by
  simp only [aangiftePartner, hs, zero_div, ite_self]

/-- Without a partner, the partner's return owes nothing. -/
lemma belasting_geen_partner (h : Huishouden) (hp : h.partner = none) (x : Euro) :
    verschuldigd jaar2026 (aangiftePartner h x) = 0 := by
  have ha : aangiftePartner h x =
      { overigInkomenWerkEnWoning := 0, arbeidsinkomen := 0,
        iackRecht := (aangiftePartner h x).iackRecht } := by
    simp only [aangiftePartner, hp, Option.getD_none, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte]
  rw [ha, verschuldigd_loon, tariff_nonpositive le_rfl, ahk_full (by norm_num),
    arbeidskorting_nonpositive le_rfl]
  simp [Heffingskortingen.inkomensafhankelijkeCombinatiekorting, voorZoverMeerDan,
    Heffingskortingen.p2026]

/-- Without savings every wealth test passes. -/
lemma vermogenstoetsen (h : Huishouden) (hs : h.spaargeld = 0) (x : Euro) :
    Zorgtoeslag.vermogenstoets Zorgtoeslag.p2026 (awirHuishouden h x) = true ∧
      KindgebondenBudget.vermogenstoets KindgebondenBudget.p2026 (awirHuishouden h x) = true ∧
      Awir.vermogenstoets Huurtoeslag.p2026.awir (awirHuishouden h x) = true := by
  simp only [Zorgtoeslag.vermogenstoets, KindgebondenBudget.vermogenstoets, Awir.vermogenstoets,
    Awir.binnenVermogensgrens, awirHuishouden, hs]
  split_ifs <;> norm_num [Zorgtoeslag.p2026, KindgebondenBudget.p2026, Huurtoeslag.p2026,
    Awir.p2026]

/-- Without children in care there is no kinderopvangtoeslag. -/
lemma kinderopvangtoeslag_zonder_opvang (h : Huishouden) (ho : h.opvang = []) (x : Euro) :
    kinderopvangtoeslag h x = 0 := by
  simp [kinderopvangtoeslag, Kinderopvangtoeslag.somMaandbedragen,
    Kinderopvangtoeslag.bedragInMaand, Kinderopvangtoeslag.toeslagInMaand,
    Kinderopvangtoeslag.eersteKind, ho, Awir.maanden]

/-- From a rent of € 600 the monthly huurtoeslag before the income test is at least € 66,17
above the part up to the kwaliteitskortingsgrens (art. 21 lid 1). -/
lemma voorInkomen_vanaf_600 (n : ℕ) {R : Euro} (hR : 600 ≤ R) :
    498.20 - Huurtoeslag.basishuur Huurtoeslag.p2026 n + 66.17
      ≤ Huurtoeslag.huurtoeslagVoorInkomen Huurtoeslag.p2026 n false R := by
  obtain ⟨hb1, hb2⟩ := Huurtoeslag.basishuur_tussen n
  obtain ⟨ha1, ha2⟩ := Huurtoeslag.aftoppingsgrens_tussen n
  have hr : 600 ≤ min R (Huurtoeslag.maximaleHuurgrens Huurtoeslag.p2026 false) := by
    simp only [Huurtoeslag.maximaleHuurgrens, Bool.false_eq_true, ↓reduceIte, Huurtoeslag.p2026]
    exact le_min hR (by norm_num)
  simp only [Huurtoeslag.huurtoeslagVoorInkomen, Huurtoeslag.deelTussen, voorZoverMeerDan]
  generalize min R (Huurtoeslag.maximaleHuurgrens Huurtoeslag.p2026 false) = r at hr ⊢
  generalize Huurtoeslag.basishuur Huurtoeslag.p2026 n = b at hb1 hb2 ⊢
  generalize Huurtoeslag.aftoppingsgrens Huurtoeslag.p2026 n = a at ha1 ha2 ⊢
  have hA : 498.20 - b ≤ max 0 (min r 498.20 - b) :=
    le_max_of_le_right (by rw [min_eq_right (by linarith)])
  have hB : 101.8 ≤ max 0 (min r a - 498.20) :=
    le_max_of_le_right (by linarith [le_min hr (by linarith : (600 : ℚ) ≤ a)])
  have hC : 0 ≤ max 0 (r - a) := le_max_left _ _
  simp only [Huurtoeslag.p2026, pct]
  linarith

/-- One person, rent from € 600, rekeninkomen € 23.425 to € 39.507: twelve months of huurtoeslag
fall by 27% of the income above € 23.425, and some is left (art. 21). -/
lemma huurtoeslag_een_persoon {R x : Euro} (hR : 600 ≤ R) (h0 : 23425 ≤ x) (h1 : x ≤ 39507) :
    12 * Huurtoeslag.huurtoeslagInMaand Huurtoeslag.p2026 1 false R x
      = 12 * Huurtoeslag.huurtoeslagVoorInkomen Huurtoeslag.p2026 1 false R
        - pct 27 * (x - 23425) := by
  have hv := voorInkomen_vanaf_600 1 hR
  have hb : Huurtoeslag.basishuur Huurtoeslag.p2026 1 = 202.52 := by
    norm_num [Huurtoeslag.basishuur, Huurtoeslag.meerpersoonshuishouden, Huurtoeslag.p2026]
  rw [hb] at hv
  have ha : Huurtoeslag.afbouw Huurtoeslag.p2026 1 x = pct 27 * (x - 23425) / 12 := by
    simp only [Huurtoeslag.afbouw, Huurtoeslag.afbouwpercentage,
      Huurtoeslag.minimumInkomensijkpunt, Huurtoeslag.meerpersoonshuishouden, voorZoverMeerDan]
    norm_num [Huurtoeslag.p2026, pct]
    rw [max_eq_right (by linarith)]
    ring
  rw [Huurtoeslag.huurtoeslagInMaand, verminderdTotNihil, ha]
  generalize Huurtoeslag.huurtoeslagVoorInkomen Huurtoeslag.p2026 1 false R = V at hv ⊢
  rw [max_eq_right (by norm_num [pct] at hv ⊢; linarith)]
  ring

/-- Three persons, rent from € 600, rekeninkomen € 31.500 to € 51.335: twelve months of
huurtoeslag fall by 22% of the income above € 31.500, and some is left (art. 21). -/
lemma huurtoeslag_drie_personen {R x : Euro} (hR : 600 ≤ R) (h0 : 31500 ≤ x) (h1 : x ≤ 51335) :
    12 * Huurtoeslag.huurtoeslagInMaand Huurtoeslag.p2026 3 false R x
      = 12 * Huurtoeslag.huurtoeslagVoorInkomen Huurtoeslag.p2026 3 false R
        - pct 22 * (x - 31500) := by
  have hv := voorInkomen_vanaf_600 3 hR
  have hb : Huurtoeslag.basishuur Huurtoeslag.p2026 3 = 200.71 := by
    norm_num [Huurtoeslag.basishuur, Huurtoeslag.meerpersoonshuishouden, Huurtoeslag.p2026]
  rw [hb] at hv
  have ha : Huurtoeslag.afbouw Huurtoeslag.p2026 3 x = pct 22 * (x - 31500) / 12 := by
    simp only [Huurtoeslag.afbouw, Huurtoeslag.afbouwpercentage,
      Huurtoeslag.minimumInkomensijkpunt, Huurtoeslag.meerpersoonshuishouden, voorZoverMeerDan]
    norm_num [Huurtoeslag.p2026, pct]
    rw [max_eq_right (by linarith)]
    ring
  rw [Huurtoeslag.huurtoeslagInMaand, verminderdTotNihil, ha]
  generalize Huurtoeslag.huurtoeslagVoorInkomen Huurtoeslag.p2026 3 false R = V at hv ⊢
  rw [max_eq_right (by norm_num [pct] at hv ⊢; linarith)]
  ring

/-- A phase-out `max 0 (M − r · max 0 (x − d))` falls by `r` per euro above `d` while it is
positive. -/
lemma afbouw_lineair {M r d x y : ℚ} (hr : 0 ≤ r) (hx : d ≤ x) (hxy : x ≤ y)
    (hy : 0 < max 0 (M - r * max 0 (y - d))) :
    max 0 (M - r * max 0 (x - d)) - max 0 (M - r * max 0 (y - d)) = r * (y - x) := by
  rw [max_eq_right (by linarith : 0 ≤ x - d), max_eq_right (by linarith : 0 ≤ y - d)] at *
  have hy' : 0 < M - r * (y - d) := by
    by_contra hc; rw [max_eq_left (by linarith)] at hy; exact lt_irrefl 0 hy
  rw [max_eq_right (by nlinarith), max_eq_right hy'.le]
  ring

/-- The IACK with a right: 11,45% above € 6.239, at most € 3.032 (art. 8.14a lid 2). -/
private lemma iack_eq (w : Euro) : IACK w true = min (pct 11.45 * max 0 (w - 6239)) 3032 := by
  simp [Heffingskortingen.inkomensafhankelijkeCombinatiekorting, voorZoverMeerDan,
    Heffingskortingen.p2026]

/-- Up to € 6.239 the IACK is nil. -/
private lemma iack_nul {w : Euro} (h : w ≤ 6239) : IACK w true = 0 := by
  rw [iack_eq, max_eq_left (by linarith), mul_zero, min_eq_left (by norm_num)]

/-- From € 6.239 to 7.492.731/229 (≈ € 32.719,35) the IACK builds up by 11,45%. -/
private lemma iack_opbouw {w : Euro} (h0 : 6239 ≤ w) (h1 : w ≤ 7492731 / 229) :
    IACK w true = pct 11.45 * (w - 6239) := by
  rw [iack_eq, max_eq_right (by linarith), min_eq_left (by norm_num [pct]; linarith)]

/-- From 7.492.731/229 (≈ € 32.719,35) the IACK is at its € 3.032 maximum. -/
private lemma iack_max {w : Euro} (h : 7492731 / 229 ≤ w) : IACK w true = 3032 := by
  rw [iack_eq, max_eq_right (by linarith), min_eq_right (by norm_num [pct]; linarith)]

/-- The single renter's yearly amounts, rent from € 600, wage € 23.425 to € 39.507: wage minus
the employee's tax, plus the zorgtoeslag, plus twelve months of huurtoeslag. -/
lemma huurder_besteedbaar {R x : Euro} (hR : 600 ≤ R) (h0 : 23425 ≤ x) (h1 : x ≤ 39507) :
    besteedbaarVoorAfronding (alleenstaandeHuurder R) x
      = x - verschuldigd jaar2026 (werknemer x)
        + max 0 (1550.44768 - pct 13.730 * max 0 (x - 29736))
        + (12 * Huurtoeslag.huurtoeslagVoorInkomen Huurtoeslag.p2026 1 false R
          - pct 27 * (x - 23425)) := by
  have hs : (alleenstaandeHuurder R).spaargeld = 0 := rfl
  obtain ⟨t1, t2, t3⟩ := vermogenstoetsen _ hs x
  have hti : toetsingsinkomen (alleenstaandeHuurder R) x = x := by
    rw [toetsingsinkomen, aangifte_eq _ hs, verzamelinkomen_loon]; simp [alleenstaandeHuurder]
  have htax : belasting (alleenstaandeHuurder R) x = verschuldigd jaar2026 (werknemer x) := by
    rw [belasting, belasting_geen_partner _ rfl, add_zero]; rfl
  rw [besteedbaarVoorAfronding, toeslagenVoorAfronding, zorgtoeslag, kindgebondenBudget,
    huurtoeslag, kinderopvangtoeslag_zonder_opvang _ rfl, t1, t2, t3, hti, htax]
  simp only [↓reduceIte, alleenstaandeHuurder, aantalPersonen, Option.isSome_none,
    Option.getD_none, Bool.false_eq_true]
  rw [Zorgtoeslag.jaarbedrag_alleenstaande, huurtoeslag_een_persoon hR h0 h1]
  simp [KindgebondenBudget.kindgebondenBudgetJaarbedrag]
  ring

/-- The return of an employee with only wage `x` who gets the IACK. -/
@[modelkeuze "invoer: werknemer met alleen loon en recht op de IACK"]
def werknemerMetIack (x : Euro) : Aangifte :=
  { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, iackRecht := true }

/-- The premium base below nil is nil. -/
private lemma pb_nonpos {x : Euro} (h : x ≤ 0) : min (max 0 x) 38883 = 0 := by
  rw [max_eq_left h, min_eq_left (by norm_num)]

/-- From ≈ € 31.651,48 to ≈ € 32.719,35 a parent with the IACK pays 28,748% of each extra euro:
35,75% − 1,950% + 6,398% − 11,45%. -/
lemma iack_tarief_31651_32719 {x y : Euro} (hx : 227479157 / 7187 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 7492731 / 229) :
    verschuldigd jaar2026 (werknemerMetIack y) - verschuldigd jaar2026 (werknemerMetIack x)
      = pct 28.748 * (y - x) := by
  rw [werknemerMetIack, werknemerMetIack, verschuldigd_loon, verschuldigd_loon,
    tariff_first_row (x := x) (by linarith) (by linarith),
    tariff_first_row (x := y) (by linarith) (by linarith),
    pb_mid (x := x) (by linarith) (by linarith), pb_mid (x := y) (by linarith) (by linarith),
    ahk_phase_out (v := x) (by linarith) (by linarith),
    ahk_phase_out (v := y) (by linarith) (by linarith),
    arbeidskorting_c_build_up (w := x) (by linarith) (by linarith),
    arbeidskorting_c_build_up (w := y) (by linarith) (by linarith),
    iack_opbouw (w := x) (by linarith) (by linarith),
    iack_opbouw (w := y) (by linarith) (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  simp only [pct]; ring

/-- From ≈ € 32.719,35 to € 38.883: 40,198%, the IACK is at its maximum. -/
lemma iack_tarief_32719_38883 {x y : Euro} (hx : 7492731 / 229 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 38883) :
    verschuldigd jaar2026 (werknemerMetIack y) - verschuldigd jaar2026 (werknemerMetIack x)
      = pct 40.198 * (y - x) := by
  rw [werknemerMetIack, werknemerMetIack, verschuldigd_loon, verschuldigd_loon,
    tariff_first_row (x := x) (by linarith) (by linarith),
    tariff_first_row (x := y) (by linarith) (by linarith),
    pb_mid (x := x) (by linarith) (by linarith), pb_mid (x := y) (by linarith) (by linarith),
    ahk_phase_out (v := x) (by linarith) (by linarith),
    ahk_phase_out (v := y) (by linarith) (by linarith),
    arbeidskorting_c_build_up (w := x) (by linarith) (by linarith),
    arbeidskorting_c_build_up (w := y) (by linarith) (by linarith),
    iack_max (w := x) (by linarith), iack_max (w := y) (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  simp only [pct]; ring

/-- Above € 38.883 to ≈ € 45.588,59: 42,008% (37,56% + 6,398% − 1,950%). -/
lemma iack_tarief_38883_45588 {x y : Euro} (hx : 38883 < x) (hxy : x ≤ y)
    (hy : y ≤ 1777955 / 39) :
    verschuldigd jaar2026 (werknemerMetIack y) - verschuldigd jaar2026 (werknemerMetIack x)
      = pct 42.008 * (y - x) := by
  rw [werknemerMetIack, werknemerMetIack, verschuldigd_loon, verschuldigd_loon,
    tariff_second_row (x := x) (by linarith) (by linarith),
    tariff_second_row (x := y) (by linarith) (by linarith),
    pb_high (x := x) (by linarith), pb_high (x := y) (by linarith),
    ahk_phase_out (v := x) (by linarith) (by linarith),
    ahk_phase_out (v := y) (by linarith) (by linarith),
    arbeidskorting_c_build_up (w := x) (by linarith) (by linarith),
    arbeidskorting_c_build_up (w := y) (by linarith) (by linarith),
    iack_max (w := x) (by linarith), iack_max (w := y) (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  simp only [pct]; ring

/-- From ≈ € 45.588,59 to € 45.592: 43,958%, the arbeidskorting is at its maximum. -/
lemma iack_tarief_45588_45592 {x y : Euro} (hx : 1777955 / 39 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 45592) :
    verschuldigd jaar2026 (werknemerMetIack y) - verschuldigd jaar2026 (werknemerMetIack x)
      = pct 43.958 * (y - x) := by
  rw [werknemerMetIack, werknemerMetIack, verschuldigd_loon, verschuldigd_loon,
    tariff_second_row (x := x) (by linarith) (by linarith),
    tariff_second_row (x := y) (by linarith) (by linarith),
    pb_high (x := x) (by linarith), pb_high (x := y) (by linarith),
    ahk_phase_out (v := x) (by linarith) (by linarith),
    ahk_phase_out (v := y) (by linarith) (by linarith),
    arbeidskorting_maximum (w := x) (by linarith) (by linarith),
    arbeidskorting_maximum (w := y) (by linarith) (by linarith),
    iack_max (w := x) (by linarith), iack_max (w := y) (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  simp only [pct]; ring

/-- From € 45.592 to € 51.335: 50,468%, the arbeidskorting falls by 6,51%. -/
lemma iack_tarief_45592_51335 {x y : Euro} (hx : 45592 ≤ x) (hxy : x ≤ y) (hy : y ≤ 51335) :
    verschuldigd jaar2026 (werknemerMetIack y) - verschuldigd jaar2026 (werknemerMetIack x)
      = pct 50.468 * (y - x) := by
  rw [werknemerMetIack, werknemerMetIack, verschuldigd_loon, verschuldigd_loon,
    tariff_second_row (x := x) (by linarith) (by linarith),
    tariff_second_row (x := y) (by linarith) (by linarith),
    pb_high (x := x) (by linarith), pb_high (x := y) (by linarith),
    ahk_phase_out (v := x) (by linarith) (by linarith),
    ahk_phase_out (v := y) (by linarith) (by linarith),
    arbeidskorting_phase_out (w := x) (by linarith) (by linarith),
    arbeidskorting_phase_out (w := y) (by linarith) (by linarith),
    iack_max (w := x) (by linarith), iack_max (w := y) (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  simp only [pct]; ring

/-- The single parent's yearly amounts, rent from € 600, wage € 31.500 to € 51.335: wage minus
the tax with the IACK, plus the zorgtoeslag, the kindgebonden budget for two children with the
€ 3.416, and twelve months of huurtoeslag for three persons. -/
lemma ouder_besteedbaar {R x : Euro} (hR : 600 ≤ R) (h0 : 31500 ≤ x) (h1 : x ≤ 51335) :
    besteedbaarVoorAfronding (alleenstaandeOuder R) x
      = x - verschuldigd jaar2026 (werknemerMetIack x)
        + max 0 (1550.44768 - pct 13.730 * (x - 29736))
        + (8576 - pct 7.60 * (x - 29736))
        + (12 * Huurtoeslag.huurtoeslagVoorInkomen Huurtoeslag.p2026 3 false R
          - pct 22 * (x - 31500)) := by
  have hs : (alleenstaandeOuder R).spaargeld = 0 := rfl
  obtain ⟨t1, t2, t3⟩ := vermogenstoetsen _ hs x
  have hti : toetsingsinkomen (alleenstaandeOuder R) x = x := by
    rw [toetsingsinkomen, aangifte_eq _ hs, verzamelinkomen_loon]; simp [alleenstaandeOuder]
  have ha : aangifte (alleenstaandeOuder R) x = werknemerMetIack x := by
    rw [aangifte_eq _ hs]; rfl
  have htax : belasting (alleenstaandeOuder R) x = verschuldigd jaar2026 (werknemerMetIack x) := by
    rw [belasting, belasting_geen_partner _ rfl, add_zero, ha]
  have hp : aantalPersonen (alleenstaandeOuder R) = 3 := rfl
  rw [besteedbaarVoorAfronding, toeslagenVoorAfronding, zorgtoeslag, kindgebondenBudget,
    huurtoeslag, kinderopvangtoeslag_zonder_opvang _ rfl, t1, t2, t3, hti, htax, hp]
  simp only [↓reduceIte, alleenstaandeOuder, Option.isSome_none, Option.getD_none]
  rw [Zorgtoeslag.jaarbedrag_alleenstaande, KindgebondenBudget.jaarbedrag_alleenstaande 2 0 0
    (by norm_num), huurtoeslag_drie_personen hR h0 h1,
    max_eq_right (by linarith : (0 : ℚ) ≤ x - 29736),
    max_eq_right (show (0 : ℚ) ≤ ((2 : ℕ) : ℚ) * 2580 + ((0 : ℕ) : ℚ) * 724 + ((0 : ℕ) : ℚ) * 964
      + 3416 - pct 7.60 * (x - 29736) by norm_num [pct]; linarith)]
  push_cast
  ring

/-- The hours and prices of care do not depend on income: if two incomes give the same two
percentages, they give the same kinderopvangtoeslag. -/
lemma kinderopvangtoeslag_zelfde_percentages (h : Huishouden) {x y : Euro}
    (h1 : Kinderopvangtoeslag.percentageEersteKind Kinderopvangtoeslag.p2026 (toetsingsinkomen h x)
      = Kinderopvangtoeslag.percentageEersteKind Kinderopvangtoeslag.p2026 (toetsingsinkomen h y))
    (h2 : Kinderopvangtoeslag.percentageVolgendKind Kinderopvangtoeslag.p2026 (toetsingsinkomen h x)
      = Kinderopvangtoeslag.percentageVolgendKind Kinderopvangtoeslag.p2026
        (toetsingsinkomen h y)) :
    kinderopvangtoeslag h x = kinderopvangtoeslag h y := by
  have hg : ∀ w m, Awir.gezamenlijkInkomen (awirHuishouden h w) m = toetsingsinkomen h w :=
    fun _ _ => rfl
  have hm : Kinderopvangtoeslag.bedragInMaand Kinderopvangtoeslag.p2026 (awirHuishouden h x)
        { kinderen := h.opvang }
      = Kinderopvangtoeslag.bedragInMaand Kinderopvangtoeslag.p2026 (awirHuishouden h y)
        { kinderen := h.opvang } := by
    funext m
    simp only [Kinderopvangtoeslag.bedragInMaand, hg, h1, h2]
  rw [kinderopvangtoeslag, kinderopvangtoeslag, Kinderopvangtoeslag.somMaandbedragen,
    Kinderopvangtoeslag.somMaandbedragen, hm]

/-- A joint income from € 61.896 to € 65.695 is in the row of 92,4% and 95,6% (Besluit
kinderopvangtoeslag, bijlage I). -/
lemma percentages_61896_65695 {t : Euro} (h0 : 61896 ≤ t) (h1 : t < 65696) :
    Kinderopvangtoeslag.percentageEersteKind Kinderopvangtoeslag.p2026 t = 92.4 ∧
      Kinderopvangtoeslag.percentageVolgendKind Kinderopvangtoeslag.p2026 t = 95.6 := by
  have hvoor : ∀ r ∈ Kinderopvangtoeslag.tabel2026.take 23,
      ∃ s ∈ r.totEnMet, s + 1 ≤ 61896 := by decide +kernel
  have hdrop : Kinderopvangtoeslag.tabel2026.drop 23
      = ⟨61896, some 65695, 92.4, 95.6⟩ :: Kinderopvangtoeslag.tabel2026.drop 24 := rfl
  have hrij : Kinderopvangtoeslag.rijVoorInkomen t Kinderopvangtoeslag.tabel2026
      = ⟨61896, some 65695, 92.4, 95.6⟩ := by
    rw [← List.take_append_drop 23 Kinderopvangtoeslag.tabel2026,
      Kinderopvangtoeslag.rijVoorInkomen_overslaan, hdrop]
    · simp only [Kinderopvangtoeslag.rijVoorInkomen]
      rw [ite_eq_left_iff.mpr (fun h => absurd (by linarith) h)]
    · intro r hr
      obtain ⟨s, hs, h⟩ := hvoor r hr
      exact ⟨s, hs, by linarith⟩
  rw [Kinderopvangtoeslag.percentageEersteKind_p2026,
    Kinderopvangtoeslag.percentageVolgendKind_p2026, hrij]
  simp [show ¬ (165658 : ℚ) ≤ t by linarith]

/-- Without rent there is no huurtoeslag (art. 21 lid 1). -/
lemma huurtoeslag_zonder_huur (n : ℕ) (x : Euro) :
    Huurtoeslag.huurtoeslagInMaand Huurtoeslag.p2026 n false 0 x = 0 := by
  obtain ⟨hb1, hb2⟩ := Huurtoeslag.basishuur_tussen n
  obtain ⟨ha1, ha2⟩ := Huurtoeslag.aftoppingsgrens_tussen n
  have hd : 0 ≤ Huurtoeslag.afbouw Huurtoeslag.p2026 n x := by
    unfold Huurtoeslag.afbouw Huurtoeslag.afbouwpercentage voorZoverMeerDan
    split_ifs <;> norm_num [Huurtoeslag.p2026, pct]
  simp only [Huurtoeslag.huurtoeslagInMaand, Huurtoeslag.huurtoeslagVoorInkomen,
    Huurtoeslag.deelTussen, voorZoverMeerDan, verminderdTotNihil, Huurtoeslag.maximaleHuurgrens,
    Bool.false_eq_true, ↓reduceIte]
  rw [min_eq_left (by norm_num [Huurtoeslag.p2026]), min_eq_left (by norm_num [Huurtoeslag.p2026]),
    min_eq_left (by linarith),
    max_eq_left (show (0 : ℚ) - Huurtoeslag.basishuur Huurtoeslag.p2026 n ≤ 0 by linarith),
    max_eq_left (show (0 : ℚ) - Huurtoeslag.p2026.kwaliteitskortingsgrens ≤ 0 by
      norm_num [Huurtoeslag.p2026]),
    max_eq_left (show (0 : ℚ) - Huurtoeslag.aftoppingsgrens Huurtoeslag.p2026 n ≤ 0 by linarith)]
  simp only [mul_zero, add_zero]
  exact max_eq_left (by linarith)

/-! ## Results: the toetsingsinkomen, the rates per toeslag, rounding -/

/-- Without savings, the income the toeslagen look at is simply the wage, plus the partner's.
`toetsingsinkomen h x = x + partner's wage`: the verzamelinkomen of an employee is his wage
(Wet IB art. 2.18; Awir art. 7 lid 1 and 8; AWR art. 21 e). -/
theorem toetsingsinkomen_is_loon (h : Huishouden) (hs : h.spaargeld = 0) (x : Euro) :
    toetsingsinkomen h x = x + h.partner.getD 0 := by
  rw [toetsingsinkomen, aangifte_eq h hs, aangiftePartner_eq h hs, verzamelinkomen_loon,
    verzamelinkomen_loon]
  rcases h.partner with _ | p <;> simp

-- Test: partners share both heffingvrije vermogens (Wet IB art. 2.17 lid 3 and 5.2 lid 5). With
-- € 118.714 in the bank, twice € 59.357, the couple has no box 3 income; € 2 more adds
-- 2 × 1,37% × € 1 to the toetsingsinkomen.
example : toetsingsinkomen { paarMetOpvang with spaargeld := 118714 } 20000 = 60000 ∧
    toetsingsinkomen { paarMetOpvang with spaargeld := 118716 } 20000 = 60000 + 274 / 10000 := by
  decide +kernel

/-- Above its threshold each toeslag falls at a fixed rate per euro of toetsingsinkomen, as long
as some is left: the zorgtoeslag by 13,73 cents (from € 29.736), the kindgebonden budget by 7,60
cents (from € 29.736 without a partner, € 39.141 with one), the huurtoeslag by 27 cents for one
person and 22 cents for more (from € 23.425 or € 31.500, twelve months).
Wzt art. 2 lid 2 and 3; Wkb art. 2 lid 7 and 8; Wht art. 21 lid 2. -/
theorem afbouw_per_euro_toetsingsinkomen {x y : Euro} (hxy : x ≤ y) :
    (∀ b : Bool, 29736 ≤ x →
      0 < Zorgtoeslag.zorgtoeslagJaarbedrag Zorgtoeslag.p2026 b true y →
      Zorgtoeslag.zorgtoeslagJaarbedrag Zorgtoeslag.p2026 b true x
        - Zorgtoeslag.zorgtoeslagJaarbedrag Zorgtoeslag.p2026 b true y
        = pct 13.730 * (y - x)) ∧
    (∀ (b : Bool) (n : ℕ), n ≠ 0 → (if b then 39141 else 29736) ≤ x →
      0 < KindgebondenBudget.kindgebondenBudgetJaarbedrag KindgebondenBudget.p2026 b n 0 0 y →
      KindgebondenBudget.kindgebondenBudgetJaarbedrag KindgebondenBudget.p2026 b n 0 0 x
        - KindgebondenBudget.kindgebondenBudgetJaarbedrag KindgebondenBudget.p2026 b n 0 0 y
        = pct 7.60 * (y - x)) ∧
    (∀ (n : ℕ) (huur : Euro), Huurtoeslag.minimumInkomensijkpunt Huurtoeslag.p2026 n ≤ x →
      0 < Huurtoeslag.huurtoeslagInMaand Huurtoeslag.p2026 n false huur y →
      12 * (Huurtoeslag.huurtoeslagInMaand Huurtoeslag.p2026 n false huur x
        - Huurtoeslag.huurtoeslagInMaand Huurtoeslag.p2026 n false huur y)
        = Huurtoeslag.afbouwpercentage Huurtoeslag.p2026 n * (y - x)) := by
  have hz : (0 : ℚ) ≤ pct 13.730 := by norm_num [pct]
  have hk : (0 : ℚ) ≤ pct 7.60 := by norm_num [pct]
  refine ⟨fun b hx hy => ?_, fun b n hn hx hy => ?_,
    fun n huur hx hy => Huurtoeslag.afbouw_per_euro n false huur hx hxy hy⟩
  · cases b
    · simp only [Zorgtoeslag.jaarbedrag_alleenstaande] at hy ⊢
      exact afbouw_lineair hz hx hxy hy
    · simp only [Zorgtoeslag.jaarbedrag_partners] at hy ⊢
      exact afbouw_lineair hz hx hxy hy
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hx
      simp only [KindgebondenBudget.jaarbedrag_alleenstaande n 0 0 hn] at hy ⊢
      exact afbouw_lineair hk hx hxy hy
    · simp only [↓reduceIte] at hx
      simp only [KindgebondenBudget.jaarbedrag_partners n 0 0 hn] at hy ⊢
      exact afbouw_lineair hk hx hxy hy

/-- With two children under 12 the kindgebonden budget reaches far up: a single parent gets it
(at least € 24) up to a toetsingsinkomen of € 142.268, partners up to a joint € 106.726, and
nothing from one euro more.
Wkb art. 2 lid 2 and 6 to 8; Awir art. 14 lid 4 and 5. The ends rest on the model's reading of
lid 5 (round first, then test against € 24); testing the unrounded amount would give € 142.262
and € 106.719. -/
theorem kindgebonden_budget_einde_twee_kinderen {x : Euro} :
    (x ≤ 142268 → 24 ≤ Awir.tegemoetkoming
      (KindgebondenBudget.kindgebondenBudgetJaarbedrag KindgebondenBudget.p2026 false 2 0 0 x)) ∧
    (142269 ≤ x → Awir.tegemoetkoming
      (KindgebondenBudget.kindgebondenBudgetJaarbedrag KindgebondenBudget.p2026 false 2 0 0 x)
        = 0) ∧
    (x ≤ 106726 → 24 ≤ Awir.tegemoetkoming
      (KindgebondenBudget.kindgebondenBudgetJaarbedrag KindgebondenBudget.p2026 true 2 0 0 x)) ∧
    (106727 ≤ x → Awir.tegemoetkoming
      (KindgebondenBudget.kindgebondenBudgetJaarbedrag KindgebondenBudget.p2026 true 2 0 0 x)
        = 0) := by
  have e1 : Awir.tegemoetkoming (KindgebondenBudget.kindgebondenBudgetJaarbedrag
      KindgebondenBudget.p2026 false 2 0 0 142268) = 24 := by decide +kernel
  have e2 : Awir.tegemoetkoming (KindgebondenBudget.kindgebondenBudgetJaarbedrag
      KindgebondenBudget.p2026 false 2 0 0 142269) = 0 := by decide +kernel
  have e3 : Awir.tegemoetkoming (KindgebondenBudget.kindgebondenBudgetJaarbedrag
      KindgebondenBudget.p2026 true 2 0 0 106726) = 24 := by decide +kernel
  have e4 : Awir.tegemoetkoming (KindgebondenBudget.kindgebondenBudgetJaarbedrag
      KindgebondenBudget.p2026 true 2 0 0 106727) = 0 := by decide +kernel
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := KindgebondenBudget.daalt_met_inkomen false 2 0 0 h; omega
  · have := KindgebondenBudget.daalt_met_inkomen false 2 0 0 h
    rcases Awir.tegemoetkoming_nul_of_minstens_24 (KindgebondenBudget.kindgebondenBudgetJaarbedrag
      KindgebondenBudget.p2026 false 2 0 0 x) with h' | h' <;> omega
  · have := KindgebondenBudget.daalt_met_inkomen true 2 0 0 h; omega
  · have := KindgebondenBudget.daalt_met_inkomen true 2 0 0 h
    rcases Awir.tegemoetkoming_nul_of_minstens_24 (KindgebondenBudget.kindgebondenBudgetJaarbedrag
      KindgebondenBudget.p2026 true 2 0 0 x) with h' | h' <;> omega

/-- Paying in whole euros changes a toeslag by at most 50 cents, once it is at least € 23,50; so
while each toeslag stays that high, the awarded amounts move as the rates below say, give or take
€ 1 per toeslag.
For `a ≥ 23,50`: `|award − a| ≤ 0,50` (Awir art. 14 lid 4 and 5). The € 23,50 rests on the
model's reading of lid 5 (round first); testing the unrounded amount, it would be € 24. -/
theorem afronding_hoogstens_50_cent {a : Euro} (ha : 47 / 2 ≤ a) :
    |((Awir.tegemoetkoming a : ℤ) : ℚ) - a| ≤ 1 / 2 := by
  have h24 : 24 ≤ Awir.afgerond a := (Awir.afgerond_ge_24_iff a).mpr ha
  have ht : Awir.tegemoetkoming a = Awir.afgerond a := by
    unfold Awir.tegemoetkoming
    simp only [show ¬ Awir.afgerond a < 24 by omega, ↓reduceIte]
  rw [ht]
  unfold Awir.afgerond heleEuroRekenkundig
  have h1 := Int.floor_le (a + 1 / 2)
  have h2 := Int.lt_floor_add_one (a + 1 / 2)
  rw [abs_le]
  constructor <;> linarith

/-! ## Results: what one more euro of wage leaves -/

/-- A parent with the IACK whose only income is a wage pays no income tax or premiums up to
227.479.157/7.187 (≈ € 31.651,48): the algemene heffingskorting, the arbeidskorting and the IACK
cover it all.
For `x ≤ 227479157/7187`: due = 0 (art. 2.10, 8.8, 8.10, 8.11, 8.14a; Wfsv art. 10). The
second sentence of art. 8.11 lid 2, not modelled, can only raise the arbeidskorting («ten
minste»), so the claim holds under the full text too. -/
theorem ouder_met_iack_betaalt_geen_belasting {x : Euro} (h : x ≤ 227479157 / 7187) :
    verschuldigd jaar2026 (werknemerMetIack x) = 0 := by
  rw [werknemerMetIack, verschuldigd_loon]
  apply max_eq_left
  rcases le_or_gt x 0 with h0 | h0
  · rw [tariff_nonpositive h0, pb_nonpos h0, ahk_full (by linarith),
      arbeidskorting_nonpositive h0, iack_nul (by linarith)]
    norm_num
  rcases le_or_gt x 6239 with h1 | h1
  · rw [tariff_first_row h0.le (by linarith), pb_mid h0.le (by linarith),
      ahk_full (by linarith), arbeidskorting_upto_11965 h0.le (by linarith), iack_nul h1]
    norm_num [pct]; linarith
  rw [tariff_first_row h0.le (by linarith), pb_mid h0.le (by linarith),
    iack_opbouw h1.le (by linarith)]
  rcases le_or_gt x 11965 with h2 | h2
  · rw [ahk_full (by linarith), arbeidskorting_upto_11965 h0.le h2]
    norm_num [pct]; linarith
  rcases le_or_gt x (24900000 / 2081) with h3 | h3
  · rw [ahk_full (by linarith), arbeidskorting_double_build_up h2.le h3]
    norm_num [pct]; linarith
  rcases le_or_gt x (801422685 / 31009) with h4 | h4
  · rw [ahk_full (by linarith), arbeidskorting_b_build_up h3.le h4]
    norm_num [pct]; linarith
  rcases le_or_gt x 25845 with h5 | h5
  · rw [ahk_full (by linarith), arbeidskorting_first_plateau h4.le h5]
    norm_num [pct]; linarith
  rw [arbeidskorting_c_build_up h5.le (by linarith)]
  rcases le_or_gt x 29736 with h6 | h6
  · rw [ahk_full h6]
    norm_num [pct]; linarith
  · rw [ahk_phase_out h6.le (by linarith)]
    norm_num [pct]; linarith

/-- A single renter (rent at least € 600 a month) keeps 39,2 cents of each extra euro of wage
from € 25.845 to € 29.736, then only 19,072 cents up to € 38.883 and 17,262 cents above it up to
€ 39.507: the zorgtoeslag (13,73%) and the algemene heffingskorting (6,398%) start to fall at
the same € 29.736, on top of 35,75% tax and premium (37,56% above € 38.883), less 1,95% more
arbeidskorting, and 27% huurtoeslag.
So from € 29.736 to € 39.507 an extra euro leaves less than 20 cents, apart from the one-off
€ 0,52 that the printed table gives at € 38.883 (amounts before rounding; Wet IB art. 2.10, 8.10,
8.11; Wfsv art. 10; Wzt art. 2; Wht art. 21). -/
theorem alleenstaande_huurder_houdt_over {R x y : Euro} (hR : 600 ≤ R) (hxy : x ≤ y) :
    (25845 ≤ x → y ≤ 29736 →
      besteedbaarVoorAfronding (alleenstaandeHuurder R) y
        - besteedbaarVoorAfronding (alleenstaandeHuurder R) x = pct 39.2 * (y - x)) ∧
    (29736 ≤ x → y ≤ 38883 →
      besteedbaarVoorAfronding (alleenstaandeHuurder R) y
        - besteedbaarVoorAfronding (alleenstaandeHuurder R) x = pct 19.072 * (y - x)) ∧
    (38883 < x → y ≤ 39507 →
      besteedbaarVoorAfronding (alleenstaandeHuurder R) y
        - besteedbaarVoorAfronding (alleenstaandeHuurder R) x = pct 17.262 * (y - x)) := by
  refine ⟨fun hx hy => ?_, fun hx hy => ?_, fun hx hy => ?_⟩
  · rw [huurder_besteedbaar hR (by linarith) (by linarith),
      huurder_besteedbaar hR (by linarith) (by linarith)]
    have ht := employee_marginal_rate_25845_to_29736 hx hxy hy
    rw [max_eq_left (by linarith : x - 29736 ≤ 0), max_eq_left (by linarith : y - 29736 ≤ 0)]
    simp only [pct] at ht ⊢
    linarith
  · rw [huurder_besteedbaar hR (by linarith) (by linarith),
      huurder_besteedbaar hR (by linarith) (by linarith)]
    have ht := employee_marginal_rate_29736_to_38883 hx hxy hy
    rw [max_eq_right (by linarith : 0 ≤ x - 29736), max_eq_right (by linarith : 0 ≤ y - 29736),
      max_eq_right (show (0 : ℚ) ≤ 1550.44768 - pct 13.730 * (x - 29736) by
        norm_num [pct]; linarith),
      max_eq_right (show (0 : ℚ) ≤ 1550.44768 - pct 13.730 * (y - 29736) by
        norm_num [pct]; linarith)]
    simp only [pct] at ht ⊢
    linarith
  · rw [huurder_besteedbaar hR (by linarith) (by linarith),
      huurder_besteedbaar hR (by linarith) (by linarith)]
    have ht := employee_marginal_rate_38883_to_45588_59 hx hxy (by linarith)
    rw [max_eq_right (by linarith : 0 ≤ x - 29736), max_eq_right (by linarith : 0 ≤ y - 29736),
      max_eq_right (show (0 : ℚ) ≤ 1550.44768 - pct 13.730 * (x - 29736) by
        norm_num [pct]; linarith),
      max_eq_right (show (0 : ℚ) ≤ 1550.44768 - pct 13.730 * (y - 29736) by
        norm_num [pct]; linarith)]
    simp only [pct] at ht ⊢
    linarith

/-- A single parent with two young children who rents (at least € 600 a month) keeps less than
30 cents of each extra euro of wage from ≈ € 31.651,48, where tax starts, to € 51.335, and less
than 17 cents from ≈ € 32.719,35 to ≈ € 41.028,41, apart from the one-off € 0,52 at € 38.883.
The rates: 27,922, 16,472, 14,662, 28,392, 26,442 and 19,932 cents, with breaks where the IACK,
the first tax bracket, the zorgtoeslag and the arbeidskorting change. Besides tax: zorgtoeslag
13,73%, kindgebonden budget 7,60%, huurtoeslag 22% (amounts before rounding; Wet IB art. 2.10,
8.10, 8.11, 8.14a; Wfsv art. 10; Wzt art. 2; Wkb art. 2 lid 7; Wht art. 21). -/
theorem alleenstaande_ouder_houdt_over {R x y : Euro} (hR : 600 ≤ R) (hxy : x ≤ y) :
    (227479157 / 7187 ≤ x → y ≤ 7492731 / 229 →
      besteedbaarVoorAfronding (alleenstaandeOuder R) y
        - besteedbaarVoorAfronding (alleenstaandeOuder R) x = pct 27.922 * (y - x)) ∧
    (7492731 / 229 ≤ x → y ≤ 38883 →
      besteedbaarVoorAfronding (alleenstaandeOuder R) y
        - besteedbaarVoorAfronding (alleenstaandeOuder R) x = pct 16.472 * (y - x)) ∧
    (38883 < x → y ≤ 281660024 / 6865 →
      besteedbaarVoorAfronding (alleenstaandeOuder R) y
        - besteedbaarVoorAfronding (alleenstaandeOuder R) x = pct 14.662 * (y - x)) ∧
    (281660024 / 6865 ≤ x → y ≤ 1777955 / 39 →
      besteedbaarVoorAfronding (alleenstaandeOuder R) y
        - besteedbaarVoorAfronding (alleenstaandeOuder R) x = pct 28.392 * (y - x)) ∧
    (1777955 / 39 ≤ x → y ≤ 45592 →
      besteedbaarVoorAfronding (alleenstaandeOuder R) y
        - besteedbaarVoorAfronding (alleenstaandeOuder R) x = pct 26.442 * (y - x)) ∧
    (45592 ≤ x → y ≤ 51335 →
      besteedbaarVoorAfronding (alleenstaandeOuder R) y
        - besteedbaarVoorAfronding (alleenstaandeOuder R) x = pct 19.932 * (y - x)) := by
  have zt_pos : ∀ w : Euro, w ≤ 281660024 / 6865 →
      max 0 (1550.44768 - pct 13.730 * (w - 29736)) = 1550.44768 - pct 13.730 * (w - 29736) :=
    fun w hw => max_eq_right (by norm_num [pct]; linarith)
  have zt_nul : ∀ w : Euro, 281660024 / 6865 ≤ w →
      max 0 (1550.44768 - pct 13.730 * (w - 29736)) = 0 :=
    fun w hw => max_eq_left (by norm_num [pct]; linarith)
  refine ⟨fun hx hy => ?_, fun hx hy => ?_, fun hx hy => ?_, fun hx hy => ?_, fun hx hy => ?_,
    fun hx hy => ?_⟩
  · have ht := iack_tarief_31651_32719 hx hxy hy
    rw [ouder_besteedbaar hR (by linarith) (by linarith),
      ouder_besteedbaar hR (by linarith) (by linarith), zt_pos x (by linarith),
      zt_pos y (by linarith)]
    simp only [pct] at ht ⊢
    linarith
  · have ht := iack_tarief_32719_38883 hx hxy hy
    rw [ouder_besteedbaar hR (by linarith) (by linarith),
      ouder_besteedbaar hR (by linarith) (by linarith), zt_pos x (by linarith),
      zt_pos y (by linarith)]
    simp only [pct] at ht ⊢
    linarith
  · have ht := iack_tarief_38883_45588 hx hxy (by linarith)
    rw [ouder_besteedbaar hR (by linarith) (by linarith),
      ouder_besteedbaar hR (by linarith) (by linarith), zt_pos x (by linarith),
      zt_pos y (by linarith)]
    simp only [pct] at ht ⊢
    linarith
  · have ht := iack_tarief_38883_45588 (by linarith) hxy hy
    rw [ouder_besteedbaar hR (by linarith) (by linarith),
      ouder_besteedbaar hR (by linarith) (by linarith), zt_nul x hx, zt_nul y (by linarith)]
    simp only [pct] at ht ⊢
    linarith
  · have ht := iack_tarief_45588_45592 hx hxy hy
    rw [ouder_besteedbaar hR (by linarith) (by linarith),
      ouder_besteedbaar hR (by linarith) (by linarith), zt_nul x (by linarith),
      zt_nul y (by linarith)]
    simp only [pct] at ht ⊢
    linarith
  · have ht := iack_tarief_45592_51335 hx hxy hy
    rw [ouder_besteedbaar hR (by linarith) (by linarith),
      ouder_besteedbaar hR (by linarith) (by linarith), zt_nul x (by linarith),
      zt_nul y (by linarith)]
    simp only [pct] at ht ⊢
    linarith

/-- In the couple with two children in a day nursery, the partner earning € 40.000, the other
partner keeps 92,4 cents of each extra euro of wage from € 21.896 to € 25.695: no tax yet (the
IACK), no zorgtoeslag left, the kinderopvangtoeslag stays in one row of the table, and only the
kindgebonden budget falls, by 7,60%.
Amounts before rounding; Wet IB art. 8.14a; Wkb art. 2 lid 8; Besluit kinderopvangtoeslag
art. 6 and bijlage I. -/
theorem paar_met_opvang_binnen_een_rij {x y : Euro} (hx : 21896 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 25695) :
    besteedbaarVoorAfronding paarMetOpvang y - besteedbaarVoorAfronding paarMetOpvang x
      = pct 92.4 * (y - x) := by
  have hs : paarMetOpvang.spaargeld = 0 := rfl
  have hti : ∀ w, toetsingsinkomen paarMetOpvang w = w + 40000 := fun w => by
    rw [toetsingsinkomen_is_loon _ hs]; rfl
  have hkot : kinderopvangtoeslag paarMetOpvang x = kinderopvangtoeslag paarMetOpvang y := by
    obtain ⟨a1, a2⟩ := percentages_61896_65695 (t := x + 40000) (by linarith) (by linarith)
    obtain ⟨b1, b2⟩ := percentages_61896_65695 (t := y + 40000) (by linarith) (by linarith)
    apply kinderopvangtoeslag_zelfde_percentages
    · rw [hti, hti, a1, b1]
    · rw [hti, hti, a2, b2]
  have hdeel : ∀ w, w ≤ 25695 →
      besteedbaarVoorAfronding paarMetOpvang w
        = w + 40000 - verschuldigd jaar2026 (aangiftePartner paarMetOpvang 0)
          + max 0 (2962.62296 - pct 13.730 * max 0 (w + 40000 - 29736))
          + max 0 (((2 : ℕ) : ℚ) * 2580 + ((0 : ℕ) : ℚ) * 724 + ((0 : ℕ) : ℚ) * 964
            - pct 7.60 * max 0 (w + 40000 - 39141))
          + kinderopvangtoeslag paarMetOpvang w := by
    intro w hw
    obtain ⟨t1, t2, t3⟩ := vermogenstoetsen _ hs w
    have ha : aangifte paarMetOpvang w = werknemerMetIack w := by
      rw [aangifte_eq _ hs]
      simp [aangifte, paarMetOpvang, werknemerMetIack, show w < 40000 by linarith]
    have hp : aangiftePartner paarMetOpvang w = aangiftePartner paarMetOpvang 0 := by
      simp [aangiftePartner, paarMetOpvang, show ¬ (40000 : ℚ) ≤ w by linarith]
    rw [besteedbaarVoorAfronding, toeslagenVoorAfronding, zorgtoeslag, kindgebondenBudget,
      huurtoeslag, t1, t2, t3, hti, belasting, ha, hp,
      ouder_met_iack_betaalt_geen_belasting (by linarith)]
    simp only [↓reduceIte, paarMetOpvang, Option.isSome_some, Option.getD_some]
    rw [Zorgtoeslag.jaarbedrag_partners, KindgebondenBudget.jaarbedrag_partners 2 0 0
      (by norm_num), huurtoeslag_zonder_huur]
    ring
  rw [hdeel y hy, hdeel x (by linarith), hkot,
    max_eq_right (by linarith : (0 : ℚ) ≤ x + 40000 - 29736),
    max_eq_right (by linarith : (0 : ℚ) ≤ y + 40000 - 29736),
    max_eq_left (show 2962.62296 - pct 13.730 * (x + 40000 - 29736) ≤ 0 by
      norm_num [pct]; linarith),
    max_eq_left (show 2962.62296 - pct 13.730 * (y + 40000 - 29736) ≤ 0 by
      norm_num [pct]; linarith),
    max_eq_right (by linarith : (0 : ℚ) ≤ x + 40000 - 39141),
    max_eq_right (by linarith : (0 : ℚ) ≤ y + 40000 - 39141),
    max_eq_right (show (0 : ℚ) ≤ ((2 : ℕ) : ℚ) * 2580 + ((0 : ℕ) : ℚ) * 724
      + ((0 : ℕ) : ℚ) * 964 - pct 7.60 * (x + 40000 - 39141) by norm_num [pct]; linarith),
    max_eq_right (show (0 : ℚ) ≤ ((2 : ℕ) : ℚ) * 2580 + ((0 : ℕ) : ℚ) * 724
      + ((0 : ℕ) : ℚ) * 964 - pct 7.60 * (y + 40000 - 39141) by norm_num [pct]; linarith)]
  simp only [pct]
  ring

/-- At the edge of a row of the childcare table one more euro of wage leaves the household
worse off: the couple of `paar_met_opvang_binnen_een_rij` has € 201 less when the joint income
reaches € 61.896 (first child 93,9% → 92,4%), and € 228 less when it reaches € 69.493
(91,6/95,2% → 90,5/94,6%), with the toeslagen as awarded.
Besluit kinderopvangtoeslag art. 8 and bijlage I; Awir art. 14 lid 4. -/
theorem paar_met_opvang_rand_van_een_rij :
    overVanExtraEuro paarMetOpvang 21895 = -201 ∧
      overVanExtraEuro paarMetOpvang 29492 = -228 := by
  decide +kernel

/-! ## Results: cliffs -/

/-- The € 24 minimum is a cliff: at € 40.857 a single renter (rent € 713,02) still gets € 24
zorgtoeslag, at € 40.858 nothing, so that one euro of wage costs him € 23,42.
Awir art. 14 lid 5: «Een tegemoetkoming wordt niet toegekend indien deze minder dan € 24 zou
bedragen.» The raw amount at € 40.857 is € 23,53: this rests on the model's reading of lid 5
(round first), which the official end income of € 40.857 confirms. -/
theorem minimum_van_24_euro :
    Awir.tegemoetkoming (zorgtoeslag (alleenstaandeHuurder 713.02) 40857) = 24 ∧
      Awir.tegemoetkoming (zorgtoeslag (alleenstaandeHuurder 713.02) 40858) = 0 ∧
      overVanExtraEuro (alleenstaandeHuurder 713.02) 40857 = -292751 / 12500 := by
  decide +kernel

/-- One euro of savings can cost a whole year of huurtoeslag: a single renter (rent € 713,02,
wage € 20.000) with € 38.480 in the bank on 1 January has € 5.224 less to spend than with
€ 38.479.
Awir art. 7 lid 3 (limit € 38.479). -/
theorem vermogensgrens_huurtoeslag :
    besteedbaar { alleenstaandeHuurder 713.02 with spaargeld := 38479 } 20000
      - besteedbaar { alleenstaandeHuurder 713.02 with spaargeld := 38480 } 20000 = 5224 := by
  decide +kernel

/-- Above the higher limit of the zorgtoeslag and the kindgebonden budget one euro of savings
costs a single parent both: with two young children, rent € 713,02 and a wage of € 20.000,
€ 146.012 in the bank leaves € 10.126 less than € 146.011 (€ 1.550 zorgtoeslag and € 8.576
kindgebonden budget). The huurtoeslag is already gone at these savings.
Wzt art. 3 lid 1 and Wkb art. 1 lid 4 (limit € 146.011). -/
theorem vermogensgrens_zorgtoeslag_en_kindgebonden_budget :
    besteedbaar { alleenstaandeOuder 713.02 with spaargeld := 146011 } 20000
      - besteedbaar { alleenstaandeOuder 713.02 with spaargeld := 146012 } 20000 = 10126 := by
  decide +kernel

/-- Turning 21 can add at least € 227,597 a month of huurtoeslag: a tenant alone under 21 gets
at most € 295,68 a month (the low maximale huurgrens of € 498,20), from 21 he gets € 523,277 at
a rent of € 932,93 and an income up to € 23.425.
Wht art. 13 lid 1, 21. -/
theorem huurtoeslag_vanaf_21_jaar (R x : Euro) :
    Huurtoeslag.huurtoeslagInMaand Huurtoeslag.p2026 1 true R x ≤ 295.68 ∧
      (x ≤ 23425 →
        Huurtoeslag.huurtoeslagInMaand Huurtoeslag.p2026 1 false 932.93 x = 523.277) := by
  have hb : Huurtoeslag.basishuur Huurtoeslag.p2026 1 = 202.52 := by
    norm_num [Huurtoeslag.basishuur, Huurtoeslag.meerpersoonshuishouden, Huurtoeslag.p2026]
  have ha : Huurtoeslag.aftoppingsgrens Huurtoeslag.p2026 1 = 713.02 := by
    norm_num [Huurtoeslag.aftoppingsgrens, Huurtoeslag.p2026]
  constructor
  · have hd : 0 ≤ Huurtoeslag.afbouw Huurtoeslag.p2026 1 x := by
      unfold Huurtoeslag.afbouw Huurtoeslag.afbouwpercentage voorZoverMeerDan
      split_ifs <;> norm_num [Huurtoeslag.p2026, pct]
    have hr : min R (Huurtoeslag.maximaleHuurgrens Huurtoeslag.p2026 true) ≤ 498.20 := by
      simp only [Huurtoeslag.maximaleHuurgrens, ↓reduceIte, Huurtoeslag.p2026]
      exact min_le_right _ _
    simp only [Huurtoeslag.huurtoeslagInMaand, verminderdTotNihil,
      Huurtoeslag.huurtoeslagVoorInkomen, Huurtoeslag.deelTussen, voorZoverMeerDan, hb, ha]
    generalize min R (Huurtoeslag.maximaleHuurgrens Huurtoeslag.p2026 true) = r at hr ⊢
    have hA : max 0 (min r Huurtoeslag.p2026.kwaliteitskortingsgrens - 202.52) ≤ 295.68 :=
      max_le (by norm_num) (by
        have := min_le_left r Huurtoeslag.p2026.kwaliteitskortingsgrens; linarith)
    have hB : max 0 (min r 713.02 - Huurtoeslag.p2026.kwaliteitskortingsgrens) = 0 :=
      max_eq_left (by have := min_le_left r 713.02; norm_num [Huurtoeslag.p2026]; linarith)
    have hC : max 0 (r - 713.02) = 0 := max_eq_left (by linarith)
    rw [hB, hC]
    exact max_le (by norm_num) (by simp only [mul_zero, add_zero]; linarith)
  · intro hx
    have hm : Huurtoeslag.meerpersoonshuishouden 1 = false := by decide
    simp only [Huurtoeslag.huurtoeslagInMaand, Huurtoeslag.huurtoeslagVoorInkomen,
      Huurtoeslag.afbouw, Huurtoeslag.afbouwpercentage, Huurtoeslag.minimumInkomensijkpunt,
      Huurtoeslag.maximaleHuurgrens, hb, ha, hm,
      Bool.false_eq_true, ↓reduceIte, Huurtoeslag.deelTussen, voorZoverMeerDan,
      verminderdTotNihil]
    rw [max_eq_left (show x - Huurtoeslag.p2026.ijkpuntEenpersoons ≤ 0 by
      simp only [Huurtoeslag.p2026]; linarith)]
    norm_num [Huurtoeslag.p2026, pct]

end NlTax.Theorems.Toeslagen
