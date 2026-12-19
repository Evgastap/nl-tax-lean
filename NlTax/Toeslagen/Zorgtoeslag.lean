import NlTax.Toeslagen.Awir

/-!
# Zorgtoeslag 2026 (Wet op de zorgtoeslag)

In this file
* `Parameters` with `p2026`: the standaardpremie (Regeling standaardpremie 2026), the percentages
  of art. 2 lid 3, the wealth limits of art. 3 lid 1, and the drempelinkomen 29.736 (a model
  choice, see `Awir.drempelinkomen2026`).
* The normpremie (art. 2 lid 2 and 3) and the yearly amount for one situation (art. 2 lid 1 and
  4): `zorgtoeslagJaarbedrag`.
* Who is verzekerde: a fact per month, with the 18th birthday rule of art. 1 lid 1 c. Partners
  have one joint right when either of them is verzekerde, half when only one is (art. 2 lid 4).
* The award for a household: month by month, then the Awir rounding, € 24 minimum and the wealth
  test of art. 3 (`zorgtoeslag`).
* Results: the maximum, the phase-out of 13,73 cents per euro, the end incomes € 40.857 and
  € 51.142, and that partners never get more than two singles with the same incomes.

Left out
* Persons insured abroad (art. 4a, woonlandfactor), detainees (Zvw art. 24), advances.
* Facts the caller gives: insurance per month, partner per month, the incomes and wealth.

Open legal questions
* The drempelinkomen 29.736 against the statutory 29.735,424 (`Awir.drempelinkomen2026`).
* With a full-year partner only the joint wealth limit applies (`Awir.binnenVermogensgrens`).
* Month shares of 1/12 and the € 24 test after rounding (`Awir.jaarbedrag`,
  `Awir.tegemoetkoming`).
-/

namespace NlTax.Toeslagen.Zorgtoeslag

open Awir

/-! ## Parameters -/

/-- The year-dependent figures of the zorgtoeslag. -/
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
  /-- Wealth limit without a full-year partner (art. 3 lid 1) (2026: 146.011). -/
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

/-! ## The amount for one situation (art. 2) -/

/-- The normpremie for a yearly `toetsingsinkomen` (the joint income with a partner).

Art. 2 lid 2: «De normpremie bedraagt een percentage van het drempelinkomen in het berekeningsjaar,
vermeerderd met een percentage van het toetsingsinkomen van de verzekerde in dat jaar voorzover dat
toetsingsinkomen het drempelinkomen te boven gaat. Voor een verzekerde met een partner wordt daarbij
het gezamenlijke toetsingsinkomen in aanmerking genomen.» -/
@[artikel "Wet op de zorgtoeslag" "2 lid 2 en 3"]
def normpremie (p : Parameters) (metPartner : Bool) (toetsingsinkomen : Euro) : Euro :=
  let percentage := if metPartner then p.percentagePartners else p.percentageAlleenstaande
  percentage * p.drempelinkomen
    + p.percentageBovenDrempel * voorZoverMeerDan toetsingsinkomen p.drempelinkomen

/-- The yearly zorgtoeslag for one situation: with or without a partner, the partner insured or
not, and the income that counts.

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

/-- Who is verzekerde in each month (art. 1 lid 1 c): the claimant and the partner. Default: both
insured all year. -/
@[modelkeuze "verzekerd zijn per maand is een feit"]
structure Verzekering where
  /-- The claimant is verzekerde in month `m`. -/
  aanvrager : ℕ → Bool := fun _ => true
  /-- The partner is verzekerde in month `m`. -/
  partner : ℕ → Bool := fun _ => true

attribute [artikel "Wet op de zorgtoeslag" "1 lid 1 onderdeel c, 2 lid 4"] Verzekering.aanvrager
  Verzekering.partner

/-- Insured from the month after the month of the 18th birthday. `maandVan18` is the month of
2026 in which the person turns 18 (0 if earlier, 12 if later).

Art. 1 lid 1 c: «verzekerde: de persoon, bedoeld in artikel 1, onder f, van de
Zorgverzekeringswet, [...] steeds vanaf de eerste dag van de kalendermaand volgende op de maand
waarin hij achttien jaar wordt, [...]». A birthday on the 1st also counts from the next month. -/
@[artikel "Wet op de zorgtoeslag" "1 lid 1 onderdeel c"]
def verzekerdVanaf18 (maandVan18 : ℕ) (m : ℕ) : Bool := decide (maandVan18 < m)

/-- The yearly amount that fits month `m`. Without a partner: the claimant's amount if he is
verzekerde. With a partner: the one joint amount if either of them is verzekerde, halved if only
one of them is (art. 2 lid 1 and 4), whichever of the two applies.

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

/-- The wealth test of the Wzt: the Awir shape with the Wzt limits, green investments included.

Art. 3 lid 1: «In afwijking van artikel 7, derde lid, van de Algemene wet inkomensafhankelijke
regelingen, bestaat geen aanspraak op een zorgtoeslag indien de rendementsgrondslag [...] van de
verzekerde aan het begin van het berekeningsjaar meer bedraagt dan € 146.011 of, indien de
verzekerde het gehele berekeningsjaar dezelfde partner heeft, de gezamenlijke rendementsgrondslag
[...] meer bedraagt dan € 184.633.» -/
@[artikel "Wet op de zorgtoeslag" "3 lid 1"]
def vermogenstoets (p : Parameters) (h : Huishouden) : Bool :=
  binnenVermogensgrens p.vermogensgrens p.vermogensgrensPartners h

/-- The zorgtoeslag awarded for the year: the monthly shares added up, rounded, nil below € 24,
and nil for the whole year if the wealth test fails (Awir art. 14, Wzt art. 2 and 3). With a
partner this is the one joint award (art. 2 lid 1). -/
@[artikel "Wet op de zorgtoeslag" "2, 3; Awir 14 lid 4 en 5"]
def zorgtoeslag (p : Parameters) (h : Huishouden) (v : Verzekering) : ℤ :=
  if vermogenstoets p h then tegemoetkoming (jaarbedrag (bedragInMaand p h v)) else 0

/-- Short form: the award for a whole year without a partner, insured all year. -/
@[modelkeuze "afkorting: het hele jaar zonder partner"]
def zorgtoeslagAlleenstaande (p : Parameters) (toetsingsinkomen : Euro) : ℤ :=
  tegemoetkoming (zorgtoeslagJaarbedrag p false true toetsingsinkomen)

/-- Short form: the award for a whole year with an insured partner; `inkomen` is the joint
toetsingsinkomen. -/
@[modelkeuze "afkorting: het hele jaar met een verzekerde partner"]
def zorgtoeslagPartners (p : Parameters) (inkomen : Euro) : ℤ :=
  tegemoetkoming (zorgtoeslagJaarbedrag p true true inkomen)

/-! ## Helpers -/

/-- The 2026 yearly amount without a partner, in closed form. -/
lemma jaarbedrag_alleenstaande (x : Euro) :
    zorgtoeslagJaarbedrag p2026 false true x
      = max 0 (1550.44768 - pct 13.730 * max 0 (x - 29736)) := by
  simp only [zorgtoeslagJaarbedrag, normpremie, voorZoverMeerDan, p2026, drempelinkomen2026]
  norm_num [pct]
  ring_nf

/-- The 2026 yearly amount with an insured partner, in closed form. -/
lemma jaarbedrag_partners (x : Euro) :
    zorgtoeslagJaarbedrag p2026 true true x
      = max 0 (2962.62296 - pct 13.730 * max 0 (x - 29736)) := by
  simp only [zorgtoeslagJaarbedrag, normpremie, voorZoverMeerDan, p2026, drempelinkomen2026]
  norm_num [pct]
  ring_nf

/-- The full model, for a single person insured all year whose wealth passes, is the short
form. -/
lemma zorgtoeslag_alleenstaande_heleJaar (p : Parameters) (h : Huishouden)
    (hp : h.partnerInMaand = fun _ => false) (hw : h.rendementsgrondslag ≤ p.vermogensgrens) :
    zorgtoeslag p h {} = zorgtoeslagAlleenstaande p h.toetsingsinkomen := by
  have hv : vermogenstoets p h = true := by
    simp [vermogenstoets, binnenVermogensgrens, partnerHeleJaar, hp, maanden, hw]
  have hm : bedragInMaand p h {}
      = fun _ => zorgtoeslagJaarbedrag p false true h.toetsingsinkomen := by
    funext m
    simp [bedragInMaand, gezamenlijkInkomen, hp]
  rw [zorgtoeslag, hv, hm, jaarbedrag_constant]
  rfl

/-! ## Results -/

/-- Up to the drempelinkomen a single person gets the maximum: € 1.550,44768 a year, awarded as
€ 1.550 (art. 2 lid 1 to 3). -/
theorem maximum_alleenstaande {x : Euro} (hx : x ≤ 29736) :
    zorgtoeslagJaarbedrag p2026 false true x = 1550.44768 ∧
      zorgtoeslagAlleenstaande p2026 x = 1550 := by
  have h : zorgtoeslagJaarbedrag p2026 false true x = 1550.44768 := by
    rw [jaarbedrag_alleenstaande, max_eq_left (by linarith : x - 29736 ≤ 0)]
    norm_num
  refine ⟨h, ?_⟩
  rw [zorgtoeslagAlleenstaande, h]
  decide +kernel

/-- Up to the drempelinkomen (joint income) partners get the maximum: € 2.962,62296, awarded as
€ 2.963 (art. 2 lid 1 to 3). -/
theorem maximum_partners {x : Euro} (hx : x ≤ 29736) :
    zorgtoeslagJaarbedrag p2026 true true x = 2962.62296 ∧
      zorgtoeslagPartners p2026 x = 2963 := by
  have h : zorgtoeslagJaarbedrag p2026 true true x = 2962.62296 := by
    rw [jaarbedrag_partners, max_eq_left (by linarith : x - 29736 ≤ 0)]
    norm_num
  refine ⟨h, ?_⟩
  rw [zorgtoeslagPartners, h]
  decide +kernel

/-- Above the drempelinkomen every extra euro of income costs 13,73 cents of zorgtoeslag, until
nothing is left (art. 2 lid 2 and 3). -/
theorem afbouw {x : Euro} (hx : 29736 ≤ x) :
    zorgtoeslagJaarbedrag p2026 false true x = max 0 (1550.44768 - pct 13.730 * (x - 29736)) ∧
      zorgtoeslagJaarbedrag p2026 true true x = max 0 (2962.62296 - pct 13.730 * (x - 29736)) := by
  rw [jaarbedrag_alleenstaande, jaarbedrag_partners, max_eq_right (by linarith : 0 ≤ x - 29736)]
  exact ⟨rfl, rfl⟩

/-- More income never gives more zorgtoeslag, with or without a partner. -/
theorem daalt_met_inkomen {x y : Euro} (hxy : x ≤ y) :
    zorgtoeslagAlleenstaande p2026 y ≤ zorgtoeslagAlleenstaande p2026 x ∧
      zorgtoeslagPartners p2026 y ≤ zorgtoeslagPartners p2026 x := by
  have hr : (0 : ℚ) ≤ pct 13.730 := by norm_num [pct]
  constructor
  · apply tegemoetkoming_monotoon
    rw [jaarbedrag_alleenstaande, jaarbedrag_alleenstaande]
    exact afbouw_antitoon hr hxy
  · apply tegemoetkoming_monotoon
    rw [jaarbedrag_partners, jaarbedrag_partners]
    exact afbouw_antitoon hr hxy

/-- A single person gets zorgtoeslag (at least € 24) up to an income of € 40.857, and nothing from
€ 40.858: the official end income. -/
theorem eindinkomen_alleenstaande {x : Euro} :
    (x ≤ 40857 → 24 ≤ zorgtoeslagAlleenstaande p2026 x) ∧
      (40858 ≤ x → zorgtoeslagAlleenstaande p2026 x = 0) := by
  have h1 : zorgtoeslagAlleenstaande p2026 40857 = 24 := by decide +kernel
  have h2 : zorgtoeslagAlleenstaande p2026 40858 = 0 := by decide +kernel
  constructor
  · intro hx
    have := (daalt_met_inkomen hx).1
    omega
  · intro hx
    have := (daalt_met_inkomen hx).1
    rcases tegemoetkoming_nul_of_minstens_24
      (zorgtoeslagJaarbedrag p2026 false true x) with h | h
    · exact h
    · unfold zorgtoeslagAlleenstaande at this h2; omega

/-- Partners get zorgtoeslag (at least € 24) up to a joint income of € 51.142, and nothing from
€ 51.143: the official end income. -/
theorem eindinkomen_partners {x : Euro} :
    (x ≤ 51142 → 24 ≤ zorgtoeslagPartners p2026 x) ∧
      (51143 ≤ x → zorgtoeslagPartners p2026 x = 0) := by
  have h1 : zorgtoeslagPartners p2026 51142 = 24 := by decide +kernel
  have h2 : zorgtoeslagPartners p2026 51143 = 0 := by decide +kernel
  constructor
  · intro hx
    have := (daalt_met_inkomen hx).2
    omega
  · intro hx
    have := (daalt_met_inkomen hx).2
    rcases tegemoetkoming_nul_of_minstens_24
      (zorgtoeslagJaarbedrag p2026 true true x) with h | h
    · exact h
    · unfold zorgtoeslagPartners at this h2; omega

/-- Two people with incomes of nil or more never get more zorgtoeslag as partners than as two
singles: the joint yearly amount is at most the sum of the two single amounts (art. 2 lid 1 to
3). With a negative income it can be more, so the condition is needed. -/
theorem partners_niet_meer_dan_twee_alleenstaanden {a b : Euro} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    zorgtoeslagJaarbedrag p2026 true true (a + b)
      ≤ zorgtoeslagJaarbedrag p2026 false true a + zorgtoeslagJaarbedrag p2026 false true b := by
  rw [jaarbedrag_partners, jaarbedrag_alleenstaande, jaarbedrag_alleenstaande]
  simp only [pct, max_def]
  split_ifs <;> linarith

end NlTax.Toeslagen.Zorgtoeslag
