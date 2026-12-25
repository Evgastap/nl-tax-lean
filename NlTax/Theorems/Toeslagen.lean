import NlTax.Toeslagen
import NlTax.Theorems.MarginaleDruk

/-!
# What a household keeps of one more euro of wage, with the toeslagen (2026)

The household model is `NlTax.Toeslagen`: income tax and premiums of the whole assessment, and the
four toeslagen on the income that the assessment gives.

In this file
* Three example households: a single renter, a single parent with two young children who rents,
  and a couple with two young children in a day nursery.
* Without savings the toetsingsinkomen is the wage. How fast each toeslag falls per euro of
  toetsingsinkomen, where the kindgebonden budget for two children ends, and that rounding moves an
  award by at most 50 cents.
* A parent with the IACK pays no income tax up to a wage of about € 31.651,48.
* What an extra euro of wage leaves: the single renter keeps 19 to 17 cents from € 29.736 to
  € 39.507; the single parent less than 30 cents from about € 31.651 to € 51.335; the couple keeps
  92,4 cents inside one row of the childcare table, but loses € 201 or € 228 where a row ends.
* Cliffs: the € 24 minimum, the wealth limits, and the age of 21 in the huurtoeslag.

Numbers that come back in the statements, where a tax credit reaches a limit
* 227479157/7187, about € 31.651,48: from here a parent with the IACK owes tax.
* 7492731/229, about € 32.719,35: the IACK reaches its maximum of € 3.032.
* 281660024/6865, about € 41.028,41: the zorgtoeslag of a single person reaches nil.
* 1777955/39, about € 45.588,59: the arbeidskorting reaches its maximum of € 5.685.

Notes
* Rates are about the yearly amounts before rounding (`besteedbaarVoorAfronding`); the cliffs are
  about the awards (`besteedbaar`).
* At € 38.883 the printed tax table of Wet IB art. 2.10 lid 1 lowers the tax by € 0,52 once; the
  rates on both sides are stated separately.
* That more hours of childcare can give less toeslag is
  `Kinderopvangtoeslag.meer_uren_minder_toeslag`.

Left out: what `NlTax.Toeslagen` leaves out. Open legal questions: none of its own.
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
def alleenstaandeHuurder (huur : Euro) : Werknemershuishouden := { huur := huur }

/-- A single parent with two children under 12 who rents for `huur` a month, no savings. -/
@[modelkeuze "voorbeeldhuishouden: alleenstaande ouder met twee jonge kinderen die huurt"]
def alleenstaandeOuder (huur : Euro) : Werknemershuishouden :=
  { huur := huur, kinderen := 2 }

/-- One child in a day nursery for 100 hours a month at € 11,23 an hour, the maximum price. -/
@[modelkeuze "voorbeeld: kind 100 uur per maand in de dagopvang tegen € 11,23"]
def kindInDagopvang : Kinderopvangtoeslag.KindInOpvang := ⟨fun _ => ⟨.dagopvang, 100, 11.23⟩⟩

/-- A couple: the partner earns € 40.000, two children under 12 each in a day nursery
(`kindInDagopvang`), no rent, no savings. The claimant is the one whose wage changes. -/
@[modelkeuze "voorbeeldhuishouden: paar met twee kinderen in de dagopvang"]
def paarMetOpvang : Werknemershuishouden :=
  { partner := some 40000, kinderen := 2, opvang := [kindInDagopvang, kindInDagopvang] }

/-! ## Helpers -/

/-- The premium base in the first row is the income. -/
private lemma pb_mid {x : Euro} (h0 : 0 ≤ x) (h1 : x ≤ 38883) : min (max 0 x) 38883 = x := by
  rw [max_eq_right h0, min_eq_left h1]

/-- The premium base above € 38.883 is € 38.883. -/
private lemma pb_high {x : Euro} (h : 38883 ≤ x) : min (max 0 x) 38883 = 38883 := by
  rw [max_eq_right (by linarith), min_eq_right h]

/-- Under the AOW age the credits before the cap are the algemene heffingskorting, the
arbeidskorting and the IACK (Wet IB art. 8.3 to 8.6). -/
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

/-- What an employee with only a wage `w` owes, with the IACK if `b` (Wet IB art. 2.7, 2.10, 8.8,
8.10, 8.11, 8.14a; Wfsv art. 9, 10). -/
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

/-- Without a partner, the partner's return owes nothing. -/
lemma belasting_geen_partner (h : Werknemershuishouden) (hp : h.partner = none) (x : Euro) :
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
lemma vermogenstoetsen (h : Werknemershuishouden) (hs : h.spaargeld = 0) (x : Euro) :
    Zorgtoeslag.vermogenstoets Zorgtoeslag.p2026 (awirHuishouden h x) = true ∧
      KindgebondenBudget.vermogenstoets KindgebondenBudget.p2026 (awirHuishouden h x) = true ∧
      Awir.vermogenstoets Huurtoeslag.p2026.awir (awirHuishouden h x) = true := by
  simp only [Zorgtoeslag.vermogenstoets, KindgebondenBudget.vermogenstoets, Awir.vermogenstoets,
    Awir.binnenVermogensgrens, awirHuishouden, hs]
  split_ifs <;> norm_num [Zorgtoeslag.p2026, KindgebondenBudget.p2026, Huurtoeslag.p2026,
    Awir.p2026]

/-- Without children in care there is no kinderopvangtoeslag. -/
lemma kinderopvangtoeslag_zonder_opvang (h : Werknemershuishouden) (ho : h.opvang = [])
    (x : Euro) :
    kinderopvangtoeslagVoorAfronding h x = 0 := by
  simp [kinderopvangtoeslagVoorAfronding, Kinderopvangtoeslag.somMaandbedragen,
    Kinderopvangtoeslag.bedragInMaand, Kinderopvangtoeslag.toeslagInMaand,
    Kinderopvangtoeslag.eersteKind, ho, Awir.maanden]

/-- From a rent of € 600 the monthly huurtoeslag before the income test is at least € 66,17 more
than the part up to the kwaliteitskortingsgrens (Wht art. 21 lid 1). -/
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

/-- One person, rent from € 600, income € 23.425 to € 39.507: twelve months of huurtoeslag fall by
27% of the income above € 23.425, and some is left (Wht art. 21). -/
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

/-- Three persons, rent from € 600, income € 31.500 to € 51.335: twelve months of huurtoeslag fall
by 22% of the income above € 31.500, and some is left (Wht art. 21). -/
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

/-- The IACK with a right: 11,45% above € 6.239, at most € 3.032 (Wet IB art. 8.14a lid 2). -/
private lemma iack_eq (w : Euro) : IACK w true = min (pct 11.45 * max 0 (w - 6239)) 3032 := by
  simp [Heffingskortingen.inkomensafhankelijkeCombinatiekorting, voorZoverMeerDan,
    Heffingskortingen.p2026]

/-- Up to € 6.239 the IACK is nil. -/
private lemma iack_nul {w : Euro} (h : w ≤ 6239) : IACK w true = 0 := by
  rw [iack_eq, max_eq_left (by linarith), mul_zero, min_eq_left (by norm_num)]

/-- From € 6.239 to 7492731/229 (about € 32.719,35) the IACK builds up by 11,45%. -/
private lemma iack_opbouw {w : Euro} (h0 : 6239 ≤ w) (h1 : w ≤ 7492731 / 229) :
    IACK w true = pct 11.45 * (w - 6239) := by
  rw [iack_eq, max_eq_right (by linarith), min_eq_left (by norm_num [pct]; linarith)]

/-- From 7492731/229 (about € 32.719,35) the IACK is at its maximum of € 3.032. -/
private lemma iack_max {w : Euro} (h : 7492731 / 229 ≤ w) : IACK w true = 3032 := by
  rw [iack_eq, max_eq_right (by linarith), min_eq_right (by norm_num [pct]; linarith)]

/-- What the single renter has to spend before rounding, rent from € 600, wage € 23.425 to
€ 39.507: the wage minus tax, plus the zorgtoeslag, plus twelve months of huurtoeslag. -/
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
  rw [besteedbaarVoorAfronding, toeslagenVoorAfronding, zorgtoeslagVoorAfronding,
    kindgebondenBudgetVoorAfronding, huurtoeslagVoorAfronding,
    kinderopvangtoeslag_zonder_opvang _ rfl, t1, t2, t3, hti, htax]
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

/-- If, between two wages, the levy minus the credits of a parent with the IACK is the line
`a + r * z` and never below nil, then the parent owes `r` more per extra euro. -/
lemma iack_helling {a r : ℚ} {x y : Euro} (hxy : x ≤ y)
    (h : ∀ z, x ≤ z → z ≤ y →
      T z + pct 27.65 * min (max 0 z) 38883 - (AHK z + AK z + IACK z true) = a + r * z ∧
        0 ≤ a + r * z) :
    verschuldigd jaar2026 (werknemerMetIack y) - verschuldigd jaar2026 (werknemerMetIack x)
      = r * (y - x) := by
  rw [werknemerMetIack, werknemerMetIack, verschuldigd_loon, verschuldigd_loon,
    (h x le_rfl hxy).1, (h y hxy le_rfl).1, max_eq_right (h x le_rfl hxy).2,
    max_eq_right (h y hxy le_rfl).2]
  ring

/-- From about € 31.651,48 to € 32.719,35 a parent with the IACK pays 28,748% of each extra euro:
8,10% + 27,65% tax and premium, + 6,398% algemene heffingskorting lost, − 1,950% arbeidskorting
and − 11,45% IACK gained. -/
lemma iack_tarief_31651_32719 {x y : Euro} (hx : 227479157 / 7187 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 7492731 / 229) :
    verschuldigd jaar2026 (werknemerMetIack y) - verschuldigd jaar2026 (werknemerMetIack x)
      = pct 28.748 * (y - x) := by
  refine iack_helling (a := -227479157 / 25000) hxy fun z h0 h1 =>
    ⟨?_, by norm_num [pct]; linarith⟩
  rw [tariff_first_row (by linarith) (by linarith), pb_mid (by linarith) (by linarith),
    ahk_phase_out (by linarith) (by linarith),
    arbeidskorting_c_build_up (by linarith) (by linarith),
    iack_opbouw (by linarith) (by linarith)]
  simp only [pct]; ring

/-- From about € 32.719,35 to € 38.883: 40,198%, with the IACK at its maximum. -/
lemma iack_tarief_32719_38883 {x y : Euro} (hx : 7492731 / 229 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 38883) :
    verschuldigd jaar2026 (werknemerMetIack y) - verschuldigd jaar2026 (werknemerMetIack x)
      = pct 40.198 * (y - x) := by
  refine iack_helling (a := -642276589 / 50000) hxy fun z h0 h1 =>
    ⟨?_, by norm_num [pct]; linarith⟩
  rw [tariff_first_row (by linarith) (by linarith), pb_mid (by linarith) (by linarith),
    ahk_phase_out (by linarith) (by linarith),
    arbeidskorting_c_build_up (by linarith) (by linarith),
    iack_max (by linarith)]
  simp only [pct]; ring

/-- Above € 38.883 to about € 45.588,59: 42,008% (37,56% + 6,398% − 1,950%). -/
lemma iack_tarief_38883_45588 {x y : Euro} (hx : 38883 < x) (hxy : x ≤ y)
    (hy : y ≤ 1777955 / 39) :
    verschuldigd jaar2026 (werknemerMetIack y) - verschuldigd jaar2026 (werknemerMetIack x)
      = pct 42.008 * (y - x) := by
  refine iack_helling (a := -338745927 / 25000) hxy fun z h0 h1 =>
    ⟨?_, by norm_num [pct]; linarith⟩
  rw [tariff_second_row (by linarith) (by linarith), pb_high (by linarith),
    ahk_phase_out (by linarith) (by linarith),
    arbeidskorting_c_build_up (by linarith) (by linarith),
    iack_max (by linarith)]
  simp only [pct]; ring

/-- From about € 45.588,59 to € 45.592: 43,958%, with the arbeidskorting at its maximum. -/
lemma iack_tarief_45588_45592 {x y : Euro} (hx : 1777955 / 39 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 45592) :
    verschuldigd jaar2026 (werknemerMetIack y) - verschuldigd jaar2026 (werknemerMetIack x)
      = pct 43.958 * (y - x) := by
  refine iack_helling (a := -721940729 / 50000) hxy fun z h0 h1 =>
    ⟨?_, by norm_num [pct]; linarith⟩
  rw [tariff_second_row (by linarith) (by linarith), pb_high (by linarith),
    ahk_phase_out (by linarith) (by linarith), arbeidskorting_maximum (by linarith) (by linarith),
    iack_max (by linarith)]
  simp only [pct]; ring

/-- From € 45.592 to € 51.335: 50,468%, with the arbeidskorting falling by 6,51%. -/
lemma iack_tarief_45592_51335 {x y : Euro} (hx : 45592 ≤ x) (hxy : x ≤ y) (hy : y ≤ 51335) :
    verschuldigd jaar2026 (werknemerMetIack y) - verschuldigd jaar2026 (werknemerMetIack x)
      = pct 50.468 * (y - x) := by
  refine iack_helling (a := -870342689 / 50000) hxy fun z h0 h1 =>
    ⟨?_, by norm_num [pct]; linarith⟩
  rw [tariff_second_row (by linarith) (by linarith), pb_high (by linarith),
    ahk_phase_out (by linarith) (by linarith), arbeidskorting_phase_out (by linarith) (by linarith),
    iack_max (by linarith)]
  simp only [pct]; ring

/-- What the single parent has to spend before rounding, rent from € 600, wage € 31.500 to
€ 51.335: the wage minus the tax with the IACK, plus the zorgtoeslag, the kindgebonden budget for
two children with the € 3.416, and twelve months of huurtoeslag for three persons. -/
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
  rw [besteedbaarVoorAfronding, toeslagenVoorAfronding, zorgtoeslagVoorAfronding,
    kindgebondenBudgetVoorAfronding, huurtoeslagVoorAfronding,
    kinderopvangtoeslag_zonder_opvang _ rfl, t1, t2, t3, hti, htax, hp]
  simp only [↓reduceIte, alleenstaandeOuder, Option.isSome_none, Option.getD_none]
  rw [Zorgtoeslag.jaarbedrag_alleenstaande, KindgebondenBudget.jaarbedrag_alleenstaande 2 0 0
    (by norm_num), huurtoeslag_drie_personen hR h0 h1,
    max_eq_right (by linarith : (0 : ℚ) ≤ x - 29736),
    max_eq_right (show (0 : ℚ) ≤ ((2 : ℕ) : ℚ) * 2580 + ((0 : ℕ) : ℚ) * 724 + ((0 : ℕ) : ℚ) * 964
      + 3416 - pct 7.60 * (x - 29736) by norm_num [pct]; linarith)]
  push_cast
  ring

/-- The hours and prices of care do not depend on income, so two incomes with the same two
percentages give the same kinderopvangtoeslag. -/
lemma kinderopvangtoeslag_zelfde_percentages (h : Werknemershuishouden) {x y : Euro}
    (h1 : Kinderopvangtoeslag.percentageEersteKind Kinderopvangtoeslag.p2026 (toetsingsinkomen h x)
      = Kinderopvangtoeslag.percentageEersteKind Kinderopvangtoeslag.p2026 (toetsingsinkomen h y))
    (h2 : Kinderopvangtoeslag.percentageVolgendKind Kinderopvangtoeslag.p2026 (toetsingsinkomen h x)
      = Kinderopvangtoeslag.percentageVolgendKind Kinderopvangtoeslag.p2026
        (toetsingsinkomen h y)) :
    kinderopvangtoeslagVoorAfronding h x = kinderopvangtoeslagVoorAfronding h y := by
  have hg : ∀ w m, Awir.gezamenlijkInkomen (awirHuishouden h w) m = toetsingsinkomen h w :=
    fun _ _ => rfl
  have hm : Kinderopvangtoeslag.bedragInMaand Kinderopvangtoeslag.p2026 (awirHuishouden h x)
        { kinderen := h.opvang }
      = Kinderopvangtoeslag.bedragInMaand Kinderopvangtoeslag.p2026 (awirHuishouden h y)
        { kinderen := h.opvang } := by
    funext m
    simp only [Kinderopvangtoeslag.bedragInMaand, hg, h1, h2]
  rw [kinderopvangtoeslagVoorAfronding, kinderopvangtoeslagVoorAfronding,
    Kinderopvangtoeslag.somMaandbedragen, Kinderopvangtoeslag.somMaandbedragen, hm]

/-- A joint income from € 61.896 to € 65.695 is in the row of 92,4% and 95,6% (Besluit
kinderopvangtoeslag bijlage I). -/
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

/-- Without savings, the income that the toeslagen look at is the wage, plus the partner's wage:
the verzamelinkomen of an employee is his wage (Wet IB art. 2.18; Awir art. 7 lid 1 and 8; AWR
art. 21 e). -/
theorem toetsingsinkomen_is_loon (h : Werknemershuishouden) (hs : h.spaargeld = 0) (x : Euro) :
    toetsingsinkomen h x = x + h.partner.getD 0 := by
  rw [toetsingsinkomen, aangifte_eq h hs, aangiftePartner_eq h hs, verzamelinkomen_loon,
    verzamelinkomen_loon]
  rcases h.partner with _ | p <;> simp

-- Partners share both heffingvrije vermogens (Wet IB art. 2.17 lid 3 and 5.2 lid 5). With € 118.714
-- in the bank, twice € 59.357, the couple has no box 3 income; € 2 more adds 2 × 1,37% × € 1 to
-- the toetsingsinkomen.
example : toetsingsinkomen { paarMetOpvang with spaargeld := 118714 } 20000 = 60000 ∧
    toetsingsinkomen { paarMetOpvang with spaargeld := 118716 } 20000 = 60000 + 274 / 10000 := by
  decide +kernel

/-- Above € 29.736 every extra euro of toetsingsinkomen costs 13,73 cents of zorgtoeslag, with or
without a partner, as long as some is left (Wzt art. 2 lid 2 and 3). -/
theorem afbouw_per_euro_zorgtoeslag (metPartner : Bool) {x y : Euro} (hx : 29736 ≤ x)
    (hxy : x ≤ y) (hy : 0 < Zorgtoeslag.zorgtoeslagJaarbedrag Zorgtoeslag.p2026 metPartner true y) :
    Zorgtoeslag.zorgtoeslagJaarbedrag Zorgtoeslag.p2026 metPartner true x
      - Zorgtoeslag.zorgtoeslagJaarbedrag Zorgtoeslag.p2026 metPartner true y
      = pct 13.730 * (y - x) := by
  have hr : (0 : ℚ) ≤ pct 13.730 := by norm_num [pct]
  cases metPartner
  · simp only [Zorgtoeslag.jaarbedrag_alleenstaande] at hy ⊢
    exact Awir.afbouw_lineair hr hx hxy hy
  · simp only [Zorgtoeslag.jaarbedrag_partners] at hy ⊢
    exact Awir.afbouw_lineair hr hx hxy hy

/-- Above € 29.736 (without a partner) or a joint € 39.141 (with one) every extra euro of
toetsingsinkomen costs 7,60 cents of kindgebonden budget, as long as some is left (Wkb art. 2 lid 7
and 8). -/
theorem afbouw_per_euro_kindgebonden_budget (metPartner : Bool) (n : ℕ) (hn : n ≠ 0) {x y : Euro}
    (hx : (if metPartner then 39141 else 29736) ≤ x) (hxy : x ≤ y)
    (hy : 0 < KindgebondenBudget.kindgebondenBudgetJaarbedrag KindgebondenBudget.p2026
      metPartner n 0 0 y) :
    KindgebondenBudget.kindgebondenBudgetJaarbedrag KindgebondenBudget.p2026 metPartner n 0 0 x
      - KindgebondenBudget.kindgebondenBudgetJaarbedrag KindgebondenBudget.p2026 metPartner n 0 0 y
      = pct 7.60 * (y - x) := by
  have hr : (0 : ℚ) ≤ pct 7.60 := by norm_num [pct]
  cases metPartner
  · simp only [KindgebondenBudget.jaarbedrag_alleenstaande n 0 0 hn] at hy ⊢
    exact Awir.afbouw_lineair hr hx hxy hy
  · simp only [KindgebondenBudget.jaarbedrag_partners n 0 0 hn] at hy ⊢
    exact Awir.afbouw_lineair hr hx hxy hy

/-- Above € 23.425 (one person) or € 31.500 (more persons) every extra euro of income costs 27 or
22 cents of huurtoeslag a year, as long as some is left (Wht art. 21 lid 2). -/
theorem afbouw_per_euro_huurtoeslag (n : ℕ) (huur : Euro) {x y : Euro}
    (hx : Huurtoeslag.minimumInkomensijkpunt Huurtoeslag.p2026 n ≤ x) (hxy : x ≤ y)
    (hy : 0 < Huurtoeslag.huurtoeslagInMaand Huurtoeslag.p2026 n false huur y) :
    12 * (Huurtoeslag.huurtoeslagInMaand Huurtoeslag.p2026 n false huur x
      - Huurtoeslag.huurtoeslagInMaand Huurtoeslag.p2026 n false huur y)
      = Huurtoeslag.afbouwpercentage Huurtoeslag.p2026 n * (y - x) :=
  Huurtoeslag.afbouw_per_euro n false huur hx hxy hy

/-- With two children under 12 a single parent gets kindgebonden budget (at least € 24) up to a
toetsingsinkomen of € 142.268, and partners up to a joint € 106.726; one euro more and it is gone.
Wkb art. 2 lid 2 and 6 to 8; Awir art. 14 lid 4 and 5. These ends rest on the order the model
chooses for Awir art. 14 (round first, then test against € 24). Testing the amount before rounding
would give € 142.262 and € 106.719. -/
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
  have daalt := KindgebondenBudget.jaarbedrag_antitoon KindgebondenBudget.p2026 (by decide +kernel)
  have h1 := Awir.eindinkomen (daalt false 2 0 0)
    (a := 142268) (b := 142269) (by decide +kernel) (by decide +kernel) x
  have h2 := Awir.eindinkomen (daalt true 2 0 0)
    (a := 106726) (b := 106727) (by decide +kernel) (by decide +kernel) x
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- Rounding to whole euros changes a toeslag of at least € 23,50 by at most 50 cents. So while
each toeslag stays that high, the awards move as the rates below say, give or take € 1 per toeslag.
For `a ≥ 23,50`: `|award − a| ≤ 0,50` (Awir art. 14 lid 4 and 5). The € 23,50 rests on the order
the model chooses (round first, then test against € 24); the other order would give € 24. -/
theorem afronding_hoogstens_50_cent {a : Euro} (ha : 47 / 2 ≤ a) :
    |((Awir.tegemoetkoming a : ℤ) : ℚ) - a| ≤ 1 / 2 := by
  have h24 : 24 ≤ Awir.afgerond a := (Awir.afgerond_ge_24_iff a).mpr ha
  simp only [Awir.tegemoetkoming, show ¬ Awir.afgerond a < 24 by omega, ↓reduceIte]
  rw [Awir.afgerond, heleEuroRekenkundig]
  have h1 := Int.floor_le (a + 1 / 2)
  have h2 := Int.lt_floor_add_one (a + 1 / 2)
  rw [abs_le]
  constructor <;> linarith

/-! ## Results: what one more euro of wage leaves -/

/-- A parent with the IACK whose only income is a wage pays no income tax or premiums up to about
€ 31.651,48: the algemene heffingskorting, the arbeidskorting and the IACK cover it all.
For `x ≤ 227479157/7187`: due = 0 (Wet IB art. 2.10, 8.8, 8.10, 8.11, 8.14a; Wfsv art. 10). The
second sentence of art. 8.11 lid 2, not in the model, can only raise the arbeidskorting («ten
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

/-- A single renter aged 21 or older and under the AOW age (rent at least € 600 a month) keeps less
than 20 cents of each extra euro of wage from € 29.736 to € 39.507, apart from a one-off € 0,52 at
€ 38.883.

* € 25.845 to € 29.736: 39,2 cents.
* € 29.736 to € 38.883: 19,072 cents; the zorgtoeslag and the algemene heffingskorting now fall.
* € 38.883 to € 39.507: 17,262 cents; tax and premium go from 35,75% to 37,56%.

The zorgtoeslag falls by 13,73% and the algemene heffingskorting by 6,398%. Throughout, the
arbeidskorting rises by 1,95% and the huurtoeslag falls by 27%. Amounts before rounding; Wet IB
art. 2.10, 8.10, 8.11; Wfsv art. 10; Wzt art. 2; Wht art. 21. -/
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

/-- A single parent with two children under 12 who rents (at least € 600 a month) keeps less than
30 cents of each extra euro of wage from about € 31.651, where tax starts, to € 51.335, and less
than 17 cents from about € 32.719 to € 41.028, apart from a one-off € 0,52 at € 38.883.

* € 31.651,48 to € 32.719,35: 27,922 cents (the IACK still rises).
* € 32.719,35 to € 38.883: 16,472 cents.
* € 38.883 to € 41.028,41: 14,662 cents (the second tax bracket).
* € 41.028,41 to € 45.588,59: 28,392 cents (the zorgtoeslag is gone).
* € 45.588,59 to € 45.592: 26,442 cents (the arbeidskorting is at its maximum).
* € 45.592 to € 51.335: 19,932 cents (the arbeidskorting falls).

Besides tax and credits: zorgtoeslag 13,73%, kindgebonden budget 7,60%, huurtoeslag 22%. Amounts
before rounding; Wet IB art. 2.10, 8.10, 8.11, 8.14a; Wfsv art. 10; Wzt art. 2; Wkb art. 2 lid 7;
Wht art. 21. -/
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

/-- A couple with two children in a day nursery, one partner earning € 40.000: the other keeps
92,4 cents of each extra euro of wage from € 21.896 to € 25.695. There is no tax yet (the IACK), no
zorgtoeslag left, the kinderopvangtoeslag stays in one row of its table, and only the kindgebonden
budget falls, by 7,60%. Amounts before rounding; Wet IB art. 8.14a; Wkb art. 2 lid 8; Besluit
kinderopvangtoeslag art. 6 and bijlage I. -/
theorem paar_met_opvang_binnen_een_rij {x y : Euro} (hx : 21896 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 25695) :
    besteedbaarVoorAfronding paarMetOpvang y - besteedbaarVoorAfronding paarMetOpvang x
      = pct 92.4 * (y - x) := by
  have hs : paarMetOpvang.spaargeld = 0 := rfl
  have hti : ∀ w, toetsingsinkomen paarMetOpvang w = w + 40000 := fun w => by
    rw [toetsingsinkomen_is_loon _ hs]; rfl
  have hkot : kinderopvangtoeslagVoorAfronding paarMetOpvang x
      = kinderopvangtoeslagVoorAfronding paarMetOpvang y := by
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
          + kinderopvangtoeslagVoorAfronding paarMetOpvang w := by
    intro w hw
    obtain ⟨t1, t2, t3⟩ := vermogenstoetsen _ hs w
    have ha : aangifte paarMetOpvang w = werknemerMetIack w := by
      rw [aangifte_eq _ hs]
      simp [aangifte, paarMetOpvang, werknemerMetIack, show w < 40000 by linarith]
    have hp : aangiftePartner paarMetOpvang w = aangiftePartner paarMetOpvang 0 := by
      simp [aangiftePartner, paarMetOpvang, show ¬ (40000 : ℚ) ≤ w by linarith]
    rw [besteedbaarVoorAfronding, toeslagenVoorAfronding, zorgtoeslagVoorAfronding,
      kindgebondenBudgetVoorAfronding, huurtoeslagVoorAfronding, t1, t2, t3, hti, belasting, ha, hp,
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

/-- At the edge of a row of the childcare table one more euro of wage leaves a household worse
off. The couple of `paar_met_opvang_binnen_een_rij` has € 201 less when the joint income reaches
€ 61.896 (first child 93,9% to 92,4%), and € 228 less when it reaches € 69.493 (91,6% and 95,2% to
90,5% and 94,6%), with the toeslagen as awarded. Besluit kinderopvangtoeslag art. 8 and bijlage I;
Awir art. 14 lid 4. -/
theorem paar_met_opvang_rand_van_een_rij :
    overVanExtraEuro paarMetOpvang 21895 = -201 ∧
      overVanExtraEuro paarMetOpvang 29492 = -228 := by
  decide +kernel

/-! ## Results: cliffs -/

/-- The € 24 minimum is a cliff: at a wage of € 40.857 a single renter (rent € 713,02) still gets
€ 24 zorgtoeslag, at € 40.858 nothing, so that one euro of wage costs him € 23,42.
Awir art. 14 lid 5: «Een tegemoetkoming wordt niet toegekend indien deze minder dan € 24 zou
bedragen.» The amount before rounding at € 40.857 is € 23,53, so this rests on the order the model
chooses (round first). The official end income of € 40.857 confirms that order. -/
theorem minimum_van_24_euro :
    Awir.tegemoetkoming (zorgtoeslagVoorAfronding (alleenstaandeHuurder 713.02) 40857) = 24 ∧
      Awir.tegemoetkoming (zorgtoeslagVoorAfronding (alleenstaandeHuurder 713.02) 40858) = 0 ∧
      overVanExtraEuro (alleenstaandeHuurder 713.02) 40857 = -292751 / 12500 := by
  decide +kernel

/-- One euro of savings can cost a whole year of huurtoeslag: a single renter (rent € 713,02, wage
€ 20.000) with € 38.480 in the bank on 1 January has € 5.224 less to spend than with € 38.479
(Awir art. 7 lid 3). -/
theorem vermogensgrens_huurtoeslag :
    besteedbaar { alleenstaandeHuurder 713.02 with spaargeld := 38479 } 20000
      - besteedbaar { alleenstaandeHuurder 713.02 with spaargeld := 38480 } 20000 = 5224 := by
  decide +kernel

/-- One euro of savings can cost a single parent both the zorgtoeslag and the kindgebonden budget:
with two young children, rent € 713,02 and a wage of € 20.000, € 146.012 in the bank leaves
€ 10.126 less than € 146.011 (€ 1.550 zorgtoeslag and € 8.576 kindgebonden budget). The huurtoeslag
is already gone at these savings. Wzt art. 3 lid 1 and Wkb art. 1 lid 4 (limit € 146.011). -/
theorem vermogensgrens_zorgtoeslag_en_kindgebonden_budget :
    besteedbaar { alleenstaandeOuder 713.02 with spaargeld := 146011 } 20000
      - besteedbaar { alleenstaandeOuder 713.02 with spaargeld := 146012 } 20000 = 10126 := by
  decide +kernel

/-- Turning 21 can add € 227,597 or more a month of huurtoeslag. A tenant alone under 21 without a
handicap gets at most € 295,68 a month, because the maximale huurgrens is then € 498,20. From 21
the limit is € 932,93, and at that rent and an income up to € 23.425 he gets € 523,277.
Wht art. 13 lid 1, 21. The statement is about the low limit (`jongeren := true`), which applies
to a household all under 21, without a child or foster child and without a handicap. -/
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
