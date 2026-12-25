import NlTax.Toeslagen.Awir

/-!
# Zorgtoeslag (Wet op de zorgtoeslag, Wzt)

The zorgtoeslag pays part of the premium for basic health insurance. The law compares two amounts:
the standaardpremie, a fixed average premium, and the normpremie, the part of it that someone with
this income is held to pay himself. The zorgtoeslag is the difference.

In this file
* The figures of 2026 and 2027 (`p2026`, `p2027`).
* The normpremie and the yearly amount for one situation (art. 2): `zorgtoeslagJaarbedrag`.
* The award for a household, month by month: `zorgtoeslag`. Partners have one zorgtoeslag together.
* Results for 2026: the maximum, 13,73 cents less per euro of income, the incomes at which it ends,
  and that partners never get more than two singles. Results for 2027 are in the last section.

Quotes and amounts in the docstrings are those of 2026, unless another year is named.

Left out
* People insured abroad (art. 4a, woonlandfactor), detainees (Zvw art. 24), and advances.
* Who is insured and who has a partner in which month: the caller says so.

Open legal questions, answered in `NlTax.Toeslagen.Awir`
* The drempelinkomen of € 29.736 against € 29.735,424 in the law (`Awir.drempelinkomen2026`), and
  in 2027 € 30.910 against € 30.909,60 (`Awir.drempelinkomen2027`).
* With a partner all year only the joint wealth limit applies (`Awir.binnenVermogensgrens`).
* A twelfth per month, and the € 24 test after rounding (`Awir.jaarbedrag`, `Awir.tegemoetkoming`).
-/

namespace NlTax.Toeslagen.Zorgtoeslag

open Awir

/-! ## The figures of the year -/

/-- The figures of the zorgtoeslag that change every year. -/
@[artikel "Wet op de zorgtoeslag" "1 lid 1 onderdeel f, 2 lid 3, 3 lid 1, 4"]
structure Parameters where
  /-- The standaardpremie (art. 4 and the yearly regeling) (2026: 2.119). -/
  standaardpremie : Euro
  /-- The drempelinkomen (art. 1 lid 1 f) (2026: 29.736 as applied). -/
  drempelinkomen : Euro
  /-- Percentage of the drempelinkomen without a partner (2026: 1,912%). -/
  percentageAlleenstaande : ℚ
  /-- Percentage of the drempelinkomen with a partner (2026: 4,289%). -/
  percentagePartners : ℚ
  /-- Percentage of the income above the drempelinkomen (2026: 13,730%). -/
  percentageBovenDrempel : ℚ
  /-- Wealth limit without a partner all year (art. 3 lid 1) (2026: 146.011). -/
  vermogensgrens : Euro
  /-- Joint wealth limit with the same partner all year (art. 3 lid 1) (2026: 184.633). -/
  vermogensgrensPartners : Euro

attribute [artikel "Wet op de zorgtoeslag" "4"] Parameters.standaardpremie
attribute [artikel "Wet op de zorgtoeslag" "1 lid 1 onderdeel f"] Parameters.drempelinkomen
attribute [artikel "Wet op de zorgtoeslag" "2 lid 3"] Parameters.percentageAlleenstaande
  Parameters.percentagePartners Parameters.percentageBovenDrempel
attribute [artikel "Wet op de zorgtoeslag" "3 lid 1"] Parameters.vermogensgrens
  Parameters.vermogensgrensPartners

/-- The 2026 figures.

Regeling standaardpremie 2026 art. 1: «De standaardpremie, bedoeld in de Wet op de zorgtoeslag,
bedraagt voor het berekeningsjaar 2026 € 2.119,–.» Art. 2 lid 3: «De percentages worden voor
verzekerden met een partner vastgesteld op 4,289% van het drempelinkomen, vermeerderd met 13,730%
van het toetsingsinkomen voor zover dat boven het drempelinkomen uitgaat en voor een verzekerde
zonder partner op 1,912% van het drempelinkomen, vermeerderd met 13,730% [...]». Art. 3 lid 1:
«[...] meer bedraagt dan € 146.011 of, [...] meer bedraagt dan € 184.633.» -/
@[artikel "Wet op de zorgtoeslag" "2 lid 3, 3 lid 1 (tekst per 2026-01-01)"]
def p2026 : Parameters where
  standaardpremie := 2119
  drempelinkomen := drempelinkomen2026
  percentageAlleenstaande := pct 1.912
  percentagePartners := pct 4.289
  percentageBovenDrempel := pct 13.730
  vermogensgrens := 146011
  vermogensgrensPartners := 184633

/-- The 2027 figures.

Regeling standaardpremie 2027 (Stcrt. 2026, 41699), art. 1: «De standaardpremie, bedoeld in de Wet
op de zorgtoeslag, bedraagt voor het berekeningsjaar 2027 € 2.286,–.» The percentages: 1,930% and
4,307%, and 13,760% above the drempelinkomen (Stb. 2025, 412, the row for 2027). The wealth limits
fell by € 29.908 before they were indexed (Stb. 2026, 326, art. IV): «‘€ 119.122’» and «‘€ 158.748’»
(Stcrt. 2026, 40523, art. I). -/
@[artikel "Wet op de zorgtoeslag" "2 lid 3, 3 lid 1, 4 (2027); Besluit percentages 1"]
def p2027 : Parameters where
  standaardpremie := 2286
  drempelinkomen := drempelinkomen2027
  percentageAlleenstaande := pct 1.930
  percentagePartners := pct 4.307
  percentageBovenDrempel := pct 13.760
  vermogensgrens := 119122
  vermogensgrensPartners := 158748

/-! ## The amount for one situation (art. 2) -/

/-- The normpremie: the yearly premium that someone with this income is held to pay himself. With a
partner, `toetsingsinkomen` is the joint income.

Art. 2 lid 2: «De normpremie bedraagt een percentage van het drempelinkomen in het berekeningsjaar,
vermeerderd met een percentage van het toetsingsinkomen van de verzekerde in dat jaar voorzover dat
toetsingsinkomen het drempelinkomen te boven gaat. Voor een verzekerde met een partner wordt daarbij
het gezamenlijke toetsingsinkomen in aanmerking genomen.» -/
@[artikel "Wet op de zorgtoeslag" "2 lid 2 en 3"]
def normpremie (p : Parameters) (metPartner : Bool) (toetsingsinkomen : Euro) : Euro :=
  let percentage := if metPartner then p.percentagePartners else p.percentageAlleenstaande
  percentage * p.drempelinkomen
    + p.percentageBovenDrempel * voorZoverMeerDan toetsingsinkomen p.drempelinkomen

/-- The zorgtoeslag for a whole year in one situation: with or without a partner, the partner
insured or not, and the income that counts. If the partner is not insured, the couple gets half.

Art. 2 lid 1: «Indien de normpremie voor een verzekerde in het berekeningsjaar minder bedraagt dan
de standaardpremie in dat jaar, heeft de verzekerde aanspraak op een zorgtoeslag ter grootte van dat
verschil. Voor een verzekerde met een partner wordt daarbij tweemaal de standaardpremie in
aanmerking genomen; [...]». Lid 4: «In afwijking van het eerste lid bedraagt de aanspraak op een
zorgtoeslag voor een verzekerde met een partner die geen verzekerde is, vijftig procent van het op
grond van het eerste lid berekende bedrag.» -/
@[artikel "Wet op de zorgtoeslag" "2 lid 1 en 4"]
def zorgtoeslagJaarbedrag (p : Parameters) (metPartner partnerVerzekerd : Bool)
    (toetsingsinkomen : Euro) : Euro :=
  let standaard := if metPartner then 2 * p.standaardpremie else p.standaardpremie
  let verschil := voorZoverMeerDan standaard (normpremie p metPartner toetsingsinkomen)
  if metPartner && !partnerVerzekerd then verschil / 2 else verschil

/-! ## The household, month by month -/

/-- Who is insured (verzekerde) in each month, the claimant and the partner (art. 1 lid 1 c).
Default: both all year. -/
@[modelkeuze "verzekerd zijn per maand is een feit"]
structure Verzekering where
  /-- The claimant is insured in month `m`. -/
  aanvrager : ℕ → Bool := fun _ => true
  /-- The partner is insured in month `m`. -/
  partner : ℕ → Bool := fun _ => true

attribute [artikel "Wet op de zorgtoeslag" "1 lid 1 onderdeel c, 2 lid 4"] Verzekering.aanvrager
  Verzekering.partner

/-- Someone counts as insured from the month after the one in which he turns 18. `maandVan18` is the
month of 2026 of that birthday (0 if earlier, 12 if later). A birthday on the 1st also counts from
the next month.

Art. 1 lid 1 c: «verzekerde: de persoon, bedoeld in artikel 1, onder f, van de
Zorgverzekeringswet, [...] steeds vanaf de eerste dag van de kalendermaand volgende op de maand
waarin hij achttien jaar wordt, [...]». -/
@[artikel "Wet op de zorgtoeslag" "1 lid 1 onderdeel c"]
def verzekerdVanaf18 (maandVan18 : ℕ) (m : ℕ) : Bool := decide (maandVan18 < m)

/-- The yearly amount that fits month `m`. Partners have one amount together: in full if both are
insured, half if only one of them is, whichever of the two applies (art. 2 lid 1 and 4).

Art. 2 lid 5: «De aanspraak op een zorgtoeslag wordt voor iedere kalendermaand afzonderlijk
bepaald.» -/
@[artikel "Wet op de zorgtoeslag" "2 lid 1, 4 en 5"]
def bedragInMaand (p : Parameters) (h : Huishouden) (v : Verzekering) (m : ℕ) : Euro :=
  if h.partnerInMaand m then
    if v.aanvrager m && v.partner m then zorgtoeslagJaarbedrag p true true (gezamenlijkInkomen h m)
    else if v.aanvrager m || v.partner m then
      zorgtoeslagJaarbedrag p true false (gezamenlijkInkomen h m)
    else 0
  else if v.aanvrager m then zorgtoeslagJaarbedrag p false true (gezamenlijkInkomen h m)
  else 0

/-- The wealth test of the zorgtoeslag: that of the Awir with higher limits.

Art. 3 lid 1: «In afwijking van artikel 7, derde lid, van de Algemene wet inkomensafhankelijke
regelingen, bestaat geen aanspraak op een zorgtoeslag indien de rendementsgrondslag [...] van de
verzekerde aan het begin van het berekeningsjaar meer bedraagt dan € 146.011 of, indien de
verzekerde het gehele berekeningsjaar dezelfde partner heeft, de gezamenlijke rendementsgrondslag
[...] meer bedraagt dan € 184.633.» -/
@[artikel "Wet op de zorgtoeslag" "3 lid 1"]
def vermogenstoets (p : Parameters) (h : Huishouden) : Bool :=
  binnenVermogensgrens p.vermogensgrens p.vermogensgrensPartners h

/-- The zorgtoeslag awarded to a household for the year: the months added up, rounded, nil below
€ 24, and nil for the whole year with too much wealth (Wzt art. 2 and 3, Awir art. 14). Partners
get one award together. -/
@[artikel "Wet op de zorgtoeslag" "2, 3; Awir 14 lid 4 en 5"]
def zorgtoeslag (p : Parameters) (h : Huishouden) (v : Verzekering) : ℤ :=
  if vermogenstoets p h then tegemoetkoming (jaarbedrag (bedragInMaand p h v)) else 0

/-- Short form: the award for someone without a partner who is insured all year. -/
@[modelkeuze "afkorting: het hele jaar zonder partner"]
def zorgtoeslagAlleenstaande (p : Parameters) (toetsingsinkomen : Euro) : ℤ :=
  tegemoetkoming (zorgtoeslagJaarbedrag p false true toetsingsinkomen)

/-- Short form: the award for partners all year, both insured, with joint income `inkomen`. -/
@[modelkeuze "afkorting: het hele jaar met een verzekerde partner"]
def zorgtoeslagPartners (p : Parameters) (inkomen : Euro) : ℤ :=
  tegemoetkoming (zorgtoeslagJaarbedrag p true true inkomen)

/-! ## Helpers: the 2026 formula with its figures filled in -/

/-- The yearly amount without a partner in 2026. -/
lemma jaarbedrag_alleenstaande (x : Euro) :
    zorgtoeslagJaarbedrag p2026 false true x
      = max 0 (1550.44768 - pct 13.730 * max 0 (x - 29736)) := by
  simp only [zorgtoeslagJaarbedrag, normpremie, voorZoverMeerDan, p2026, drempelinkomen2026]
  norm_num [pct]
  ring_nf

/-- The yearly amount with an insured partner in 2026. -/
lemma jaarbedrag_partners (x : Euro) :
    zorgtoeslagJaarbedrag p2026 true true x
      = max 0 (2962.62296 - pct 13.730 * max 0 (x - 29736)) := by
  simp only [zorgtoeslagJaarbedrag, normpremie, voorZoverMeerDan, p2026, drempelinkomen2026]
  norm_num [pct]
  ring_nf

/-- The yearly amount never rises with income. -/
lemma jaarbedrag_antitoon (metPartner : Bool) :
    Antitone (zorgtoeslagJaarbedrag p2026 metPartner true) := by
  intro x y hxy
  have hr : (0 : ℚ) ≤ pct 13.730 := by norm_num [pct]
  cases metPartner
  · simpa only [jaarbedrag_alleenstaande] using afbouw_antitoon hr hxy
  · simpa only [jaarbedrag_partners] using afbouw_antitoon hr hxy

/-! ## Results -/

/-- Up to an income of € 29.736 a single person gets the maximum: € 1.550,44768 a year, awarded as
€ 1.550 (art. 2 lid 1 to 3). -/
theorem maximum_alleenstaande {x : Euro} (hx : x ≤ 29736) :
    zorgtoeslagJaarbedrag p2026 false true x = 1550.44768 ∧
      zorgtoeslagAlleenstaande p2026 x = 1550 := by
  have h : zorgtoeslagJaarbedrag p2026 false true x = 1550.44768 := by
    rw [jaarbedrag_alleenstaande, max_eq_left (by linarith : x - 29736 ≤ 0)]
    norm_num
  exact ⟨h, by rw [zorgtoeslagAlleenstaande, h]; decide +kernel⟩

/-- Up to a joint income of € 29.736 partners get the maximum: € 2.962,62296 a year together,
awarded as € 2.963 (art. 2 lid 1 to 3). -/
theorem maximum_partners {x : Euro} (hx : x ≤ 29736) :
    zorgtoeslagJaarbedrag p2026 true true x = 2962.62296 ∧
      zorgtoeslagPartners p2026 x = 2963 := by
  have h : zorgtoeslagJaarbedrag p2026 true true x = 2962.62296 := by
    rw [jaarbedrag_partners, max_eq_left (by linarith : x - 29736 ≤ 0)]
    norm_num
  exact ⟨h, by rw [zorgtoeslagPartners, h]; decide +kernel⟩

/-- Above € 29.736 every extra euro of income costs 13,73 cents of zorgtoeslag, until nothing is
left (art. 2 lid 2 and 3). -/
theorem afbouw {x : Euro} (hx : 29736 ≤ x) :
    zorgtoeslagJaarbedrag p2026 false true x = max 0 (1550.44768 - pct 13.730 * (x - 29736)) ∧
      zorgtoeslagJaarbedrag p2026 true true x = max 0 (2962.62296 - pct 13.730 * (x - 29736)) := by
  rw [jaarbedrag_alleenstaande, jaarbedrag_partners, max_eq_right (by linarith : 0 ≤ x - 29736)]
  exact ⟨rfl, rfl⟩

/-- More income never gives more zorgtoeslag, with or without a partner. -/
theorem daalt_met_inkomen {x y : Euro} (hxy : x ≤ y) :
    zorgtoeslagAlleenstaande p2026 y ≤ zorgtoeslagAlleenstaande p2026 x ∧
      zorgtoeslagPartners p2026 y ≤ zorgtoeslagPartners p2026 x :=
  ⟨tegemoetkoming_monotoon (jaarbedrag_antitoon false hxy),
    tegemoetkoming_monotoon (jaarbedrag_antitoon true hxy)⟩

/-- A single person gets zorgtoeslag (at least € 24) up to an income of € 40.857, and nothing from
€ 40.858. This is the official end income. -/
theorem eindinkomen_alleenstaande {x : Euro} :
    (x ≤ 40857 → 24 ≤ zorgtoeslagAlleenstaande p2026 x) ∧
      (40858 ≤ x → zorgtoeslagAlleenstaande p2026 x = 0) :=
  eindinkomen (jaarbedrag_antitoon false) (by decide +kernel) (by decide +kernel) x

/-- Partners get zorgtoeslag (at least € 24) up to a joint income of € 51.142, and nothing from
€ 51.143. This is the official end income. -/
theorem eindinkomen_partners {x : Euro} :
    (x ≤ 51142 → 24 ≤ zorgtoeslagPartners p2026 x) ∧
      (51143 ≤ x → zorgtoeslagPartners p2026 x = 0) :=
  eindinkomen (jaarbedrag_antitoon true) (by decide +kernel) (by decide +kernel) x

/-- Two people with incomes of nil or more never get more zorgtoeslag as partners than as two
singles. This is about the yearly amounts before rounding (art. 2 lid 1 to 3). With a negative
income partners can get more, so the condition is needed. -/
theorem partners_niet_meer_dan_twee_alleenstaanden {a b : Euro} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    zorgtoeslagJaarbedrag p2026 true true (a + b)
      ≤ zorgtoeslagJaarbedrag p2026 false true a + zorgtoeslagJaarbedrag p2026 false true b := by
  rw [jaarbedrag_partners, jaarbedrag_alleenstaande, jaarbedrag_alleenstaande]
  simp only [pct, max_def]
  split_ifs <;> linarith

/-! ## Helpers: the 2027 formula with its figures filled in -/

/-- The yearly amount without a partner in 2027. -/
lemma jaarbedrag_alleenstaande_2027 (x : Euro) :
    zorgtoeslagJaarbedrag p2027 false true x
      = max 0 (1689.437 - pct 13.760 * max 0 (x - 30910)) := by
  simp only [zorgtoeslagJaarbedrag, normpremie, voorZoverMeerDan, p2027, drempelinkomen2027]
  norm_num [pct]
  ring_nf

/-- The yearly amount with an insured partner in 2027. -/
lemma jaarbedrag_partners_2027 (x : Euro) :
    zorgtoeslagJaarbedrag p2027 true true x
      = max 0 (3240.7063 - pct 13.760 * max 0 (x - 30910)) := by
  simp only [zorgtoeslagJaarbedrag, normpremie, voorZoverMeerDan, p2027, drempelinkomen2027]
  norm_num [pct]
  ring_nf

/-- The yearly amount of 2027 never rises with income. -/
lemma jaarbedrag_antitoon_2027 (metPartner : Bool) :
    Antitone (zorgtoeslagJaarbedrag p2027 metPartner true) := by
  intro x y hxy
  have hr : (0 : ℚ) ≤ pct 13.760 := by norm_num [pct]
  cases metPartner
  · simpa only [jaarbedrag_alleenstaande_2027] using afbouw_antitoon hr hxy
  · simpa only [jaarbedrag_partners_2027] using afbouw_antitoon hr hxy

/-! ## Results for 2027 -/

/-- In 2027 a single person with an income up to € 30.910 gets the maximum: € 1.689,437 a year,
awarded as € 1.689 (art. 2 lid 1 to 3). -/
theorem maximum_alleenstaande_2027 {x : Euro} (hx : x ≤ 30910) :
    zorgtoeslagJaarbedrag p2027 false true x = 1689.437 ∧
      zorgtoeslagAlleenstaande p2027 x = 1689 := by
  have h : zorgtoeslagJaarbedrag p2027 false true x = 1689.437 := by
    rw [jaarbedrag_alleenstaande_2027, max_eq_left (by linarith : x - 30910 ≤ 0)]
    norm_num
  exact ⟨h, by rw [zorgtoeslagAlleenstaande, h]; decide +kernel⟩

/-- In 2027 partners with a joint income up to € 30.910 get the maximum: € 3.240,7063 a year
together, awarded as € 3.241 (art. 2 lid 1 to 3). -/
theorem maximum_partners_2027 {x : Euro} (hx : x ≤ 30910) :
    zorgtoeslagJaarbedrag p2027 true true x = 3240.7063 ∧
      zorgtoeslagPartners p2027 x = 3241 := by
  have h : zorgtoeslagJaarbedrag p2027 true true x = 3240.7063 := by
    rw [jaarbedrag_partners_2027, max_eq_left (by linarith : x - 30910 ≤ 0)]
    norm_num
  exact ⟨h, by rw [zorgtoeslagPartners, h]; decide +kernel⟩

/-- In 2027 a single person gets zorgtoeslag (at least € 24) up to an income of € 43.017, and
nothing from € 43.018. This is the official end income. -/
theorem eindinkomen_alleenstaande_2027 {x : Euro} :
    (x ≤ 43017 → 24 ≤ zorgtoeslagAlleenstaande p2027 x) ∧
      (43018 ≤ x → zorgtoeslagAlleenstaande p2027 x = 0) :=
  eindinkomen (jaarbedrag_antitoon_2027 false) (by decide +kernel) (by decide +kernel) x

/-- In 2027 partners get zorgtoeslag (at least € 24) up to a joint income of € 54.290, and nothing
from € 54.291. This is the official end income. -/
theorem eindinkomen_partners_2027 {x : Euro} :
    (x ≤ 54290 → 24 ≤ zorgtoeslagPartners p2027 x) ∧
      (54291 ≤ x → zorgtoeslagPartners p2027 x = 0) :=
  eindinkomen (jaarbedrag_antitoon_2027 true) (by decide +kernel) (by decide +kernel) x

end NlTax.Toeslagen.Zorgtoeslag
