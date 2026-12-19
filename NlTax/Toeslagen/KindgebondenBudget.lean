import NlTax.Toeslagen.Awir

/-!
# Kindgebonden budget 2026 (Wet op het kindgebonden budget), with the 2026 kinderbijslag

In this file
* `Parameters` with `p2026`: the amounts of art. 2 lid 2 and 4 to 8, the rate of art. 3 lid 5,
  the wealth limits of art. 1 lid 4, and the drempelinkomen 29.736 (a model choice, see
  `Awir.drempelinkomen2026`).
* The yearly amount for one situation (art. 2 lid 2 to 8): `kindgebondenBudgetJaarbedrag`.
* Children as facts (`Kind`): birth month and kinderbijslag per month; from these the right per
  month (art. 2 lid 1) and the age increases (art. 2 lid 3 to 5).
* The award for a household: month by month, then the Awir rounding, € 24 minimum and the wealth
  test of art. 1 lid 4 (`kindgebondenBudget`).
* The kinderbijslag amounts of 2026 (AKW art. 12 lid 3), which change on 1 July.
* Results: the maximum, the loss of the € 3.416 for a single parent who gets a partner, the
  phase-out falls with income, and two end incomes.

Left out
* Children abroad (art. 2 lid 12 to 14, woonlandfactor), art. 1 lid 5 (residence), advances.
* Two parents who share one kinderbijslag (art. 2 lid 10): the caller gives the children for
  which this parent has the right.
* Kinderbijslag: double amounts (AKW art. 7 lid 6, 7a), the extra amount of art. 7a lid 2, the
  school condition for 16 and 17 year olds (a fact), country percentages (art. 12 lid 2).

Open legal questions
* The drempelinkomen 29.736 against the statutory 29.735,424 (`Awir.drempelinkomen2026`).
* The floor at nil is not written in art. 2 lid 7 and 8; the handbook has it
  (`kindgebondenBudgetJaarbedrag`).
* In the month of the 16th birthday the € 724 still applies, the € 964 from the next month
  (`isZestienOfZeventien`); no official number example.
-/

namespace NlTax.Toeslagen.KindgebondenBudget

open Awir

/-! ## Parameters -/

/-- The year-dependent figures of the kindgebonden budget. -/
@[artikel "Wet op het kindgebonden budget" "1 lid 4, 2 lid 2 en 4 tot en met 8, 3 lid 5"]
structure Parameters where
  /-- The calendar year the amounts are for (2026). -/
  berekeningsjaar : ℕ
  /-- The amount per child (art. 2 lid 2) (2026: 2.580). -/
  bedragPerKind : Euro
  /-- The increase for a child of 12 to 15 (art. 2 lid 4) (2026: 724). -/
  verhoging12Tot16 : Euro
  /-- The increase for a child of 16 or 17 (art. 2 lid 5) (2026: 964). -/
  verhoging16En17 : Euro
  /-- The increase for a parent without a partner (art. 2 lid 6) (2026: 3.416). -/
  verhogingAlleenstaandeOuder : Euro
  /-- The drempelinkomen (art. 1 lid 1 d) (2026: 29.736 as applied). -/
  drempelinkomen : Euro
  /-- The amount added to the drempelinkomen for partners (art. 2 lid 8) (2026: 9.405). -/
  verhogingDrempelPartners : Euro
  /-- The phase-out rate (art. 2 lid 7 and 8, art. 3 lid 5) (2026: 7,60%). -/
  afbouwpercentage : ℚ
  /-- Wealth limit without a full-year partner (art. 1 lid 4) (2026: 146.011). -/
  vermogensgrens : Euro
  /-- Joint wealth limit with the same partner all year (art. 1 lid 4) (2026: 184.633). -/
  vermogensgrensPartners : Euro

attribute [modelkeuze "het berekeningsjaar, voor de leeftijd van de kinderen"]
  Parameters.berekeningsjaar
attribute [artikel "Wet op het kindgebonden budget" "2 lid 2"] Parameters.bedragPerKind
attribute [artikel "Wet op het kindgebonden budget" "2 lid 4"] Parameters.verhoging12Tot16
attribute [artikel "Wet op het kindgebonden budget" "2 lid 5"] Parameters.verhoging16En17
attribute [artikel "Wet op het kindgebonden budget" "2 lid 6"]
  Parameters.verhogingAlleenstaandeOuder
attribute [artikel "Wet op het kindgebonden budget" "1 lid 1 onderdeel d"] Parameters.drempelinkomen
attribute [artikel "Wet op het kindgebonden budget" "2 lid 8"] Parameters.verhogingDrempelPartners
attribute [artikel "Wet op het kindgebonden budget" "2 lid 7 en 8, 3 lid 5"]
  Parameters.afbouwpercentage
attribute [artikel "Wet op het kindgebonden budget" "1 lid 4"] Parameters.vermogensgrens
  Parameters.vermogensgrensPartners

/-- The 2026 figures (text in force on 1 January 2026; Stcrt. 2025, 43553).

Art. 2 lid 2: «a. indien de ouder aanspraak heeft voor een kind: € 2.580;» Lid 4: «[...] bedraagt
de verhoging van het kindgebonden budget € 724.» Lid 5: «[...] € 964,00.» Lid 6: «[...] heeft
aanspraak op een verhoging van het kindgebonden budget van € 3.416.» Lid 8: «[...] het met € 9.405
verhoogde drempelinkomen [...]». Art. 3 lid 5: «a. met ingang van 1 januari 2026 7,60%;» Art. 1 lid
4: «[...] meer bedraagt dan € 146.011 of, [...] meer bedraagt dan € 184.633.» -/
@[artikel "Wet op het kindgebonden budget" "1 lid 4, 2, 3 lid 5 (tekst per 2026-01-01)"]
def p2026 : Parameters where
  berekeningsjaar := 2026
  bedragPerKind := 2580
  verhoging12Tot16 := 724
  verhoging16En17 := 964
  verhogingAlleenstaandeOuder := 3416
  drempelinkomen := drempelinkomen2026
  verhogingDrempelPartners := 9405
  afbouwpercentage := pct 7.60
  vermogensgrens := 146011
  vermogensgrensPartners := 184633

/-! ## The amount for one situation (art. 2 lid 2 to 8) -/

/-- The sum of the amounts for `kinderen` children, of whom `kinderen12Tot16` are 12 to 15 and
`kinderen16En17` are 16 or 17.

Art. 2 lid 2: «Het kindgebonden budget bedraagt voor een berekeningsjaar: a. indien de ouder
aanspraak heeft voor een kind: € 2.580; b. indien de ouder aanspraak heeft voor twee of meer
kinderen: € 2.580 per kind voor het tweede of volgende kind.» Lid 4 and 5 add € 724 and € 964 per
child in those age groups. -/
@[artikel "Wet op het kindgebonden budget" "2 lid 2, 4 en 5"]
def somBedragen (p : Parameters) (kinderen kinderen12Tot16 kinderen16En17 : ℕ) : Euro :=
  kinderen * p.bedragPerKind + kinderen12Tot16 * p.verhoging12Tot16
    + kinderen16En17 * p.verhoging16En17

/-- The yearly kindgebonden budget for one situation: with or without a partner, the children,
and the income that counts (the joint income with a partner).

Art. 2 lid 7: «Bij een toetsingsinkomen van de ouder die geen partner heeft, van meer dan het
drempelinkomen wordt de som van de bedragen waarop recht bestaat op grond van het tweede, vierde,
vijfde en zesde lid verminderd met 7,60% van het verschil tussen het toetsingsinkomen en het
drempelinkomen.» Lid 8: «Bij een gezamenlijk toetsingsinkomen van de ouder en zijn partner van meer
dan het met € 9.405 verhoogde drempelinkomen wordt de som van de bedragen waarop recht bestaat op
grond van het tweede, vierde en vijfde lid verminderd met 7,60% van het verschil [...]».
The € 3.416 of lid 6 goes to a parent without a partner and is phased out with the rest. Model
choice: the result stops at nil; the law does not say so, the handbook does («Dit leidt bij een
hoger toetsingsinkomen uiteindelijk dus tot een kindgebonden budget van € 0.»). -/
@[artikel "Wet op het kindgebonden budget" "2 lid 6, 7 en 8",
  modelkeuze "niet lager dan nihil (handboek; de wet zwijgt)"]
def kindgebondenBudgetJaarbedrag (p : Parameters) (metPartner : Bool)
    (kinderen kinderen12Tot16 kinderen16En17 : ℕ) (toetsingsinkomen : Euro) : Euro :=
  let som := somBedragen p kinderen kinderen12Tot16 kinderen16En17
  if kinderen = 0 then 0
  else if metPartner then
    verminderdTotNihil som (p.afbouwpercentage
      * voorZoverMeerDan toetsingsinkomen (p.drempelinkomen + p.verhogingDrempelPartners))
  else
    verminderdTotNihil (som + p.verhogingAlleenstaandeOuder)
      (p.afbouwpercentage * voorZoverMeerDan toetsingsinkomen p.drempelinkomen)

/-! ## Children, month by month -/

/-- A child, as facts: year and month of birth (1 = January), and in which months kinderbijslag
is paid to this parent for it, or would be but for the school condition of AKW art. 7 lid 2.
A child that joins the household: set `kinderbijslag` false up to and including the month it
joins. -/
@[modelkeuze "kinderen als feiten: geboortemaand en kinderbijslag per maand"]
structure Kind where
  /-- The year of birth. -/
  geboortejaar : ℕ
  /-- The month of birth, 1 = January. -/
  geboortemaand : ℕ
  /-- Kinderbijslag is paid to this parent for the child in month `m`. Default: all year. -/
  kinderbijslag : ℕ → Bool := fun _ => true

attribute [artikel "Wet op het kindgebonden budget" "2 lid 1"] Kind.geboortejaar Kind.geboortemaand
  Kind.kinderbijslag

/-- How many months month `m` of the berekeningsjaar lies after the birth month. In the month of
the child's `a`th birthday this is `12 * a`. -/
@[modelkeuze "hulpfunctie: leeftijd in maanden"]
def maandenSindsGeboorte (p : Parameters) (k : Kind) (m : ℕ) : ℤ :=
  ((p.berekeningsjaar : ℤ) - k.geboortejaar) * 12 + m - k.geboortemaand

/-- Whether the parent has a right for child `k` in month `m`.

Art. 2 lid 1: «Aanspraak op een kindgebonden budget heeft de ouder voor een kind voor wie aan die
ouder op grond van artikel 18 van de Algemene Kinderbijslagwet kinderbijslag wordt betaald of zou
worden betaald indien artikel 7, tweede lid van die wet niet van toepassing zou zijn, met dien
verstande dat de aanspraak op een kindgebonden budget bestaat met ingang van de kalendermaand na de
maand waarin het kind is geboren dan wel tot het huishouden is gaan behoren tot en met de
kalendermaand waarin het kind de leeftijd van 18 jaar bereikt.» -/
@[artikel "Wet op het kindgebonden budget" "2 lid 1"]
def aanspraakVoorKind (p : Parameters) (k : Kind) (m : ℕ) : Bool :=
  k.kinderbijslag m && decide (0 < maandenSindsGeboorte p k m)
    && decide (maandenSindsGeboorte p k m ≤ 18 * 12)

/-- Whether child `k` gets the € 724 in month `m`: from the month after its 12th birthday up to and
including the month of its 16th birthday.

Art. 2 lid 3: «Een ouder heeft aanspraak op een verhoging van het kindgebonden budget in een
berekeningsjaar voor een kind met ingang van de kalendermaand na de maand waarin dat kind de
leeftijd van 12 jaar heeft bereikt.» Lid 4: «Voor een kind dat 12 jaar of ouder is, maar jonger is
dan 16 jaar bedraagt de verhoging van het kindgebonden budget € 724.» -/
@[artikel "Wet op het kindgebonden budget" "2 lid 3 en 4"]
def isTwaalfTotZestien (p : Parameters) (k : Kind) (m : ℕ) : Bool :=
  decide (12 * 12 < maandenSindsGeboorte p k m) && decide (maandenSindsGeboorte p k m ≤ 16 * 12)

/-- Whether child `k` gets the € 964 in month `m`: from the month after its 16th birthday.

Art. 2 lid 5: «Voor een kind dat 16 of 17 jaar is, bedraagt de verhoging van het kindgebonden
budget met ingang van de kalendermaand na de maand waarin het kind de leeftijd van 16 jaar heeft
bereikt € 964,00.» Model choice: in the month of the 16th birthday the € 724 still applies (lid 5
and handbook hoofdstuk 23 par. 1.10). -/
@[artikel "Wet op het kindgebonden budget" "2 lid 5",
  modelkeuze "in de maand van de 16e verjaardag nog € 724"]
def isZestienOfZeventien (p : Parameters) (k : Kind) (m : ℕ) : Bool :=
  decide (16 * 12 < maandenSindsGeboorte p k m)

/-- The yearly amount that fits month `m`, from the children with a right that month and the
household's partner and income that month.

Art. 2 lid 11: «De aanspraak op een kindgebonden budget wordt voor iedere kalendermaand afzonderlijk
bepaald.» With a partner this is the one joint right of art. 2 lid 9; `kinderen` then holds the
children of both. -/
@[artikel "Wet op het kindgebonden budget" "2 lid 9 en 11"]
def bedragInMaand (p : Parameters) (h : Huishouden) (kinderen : List Kind) (m : ℕ) : Euro :=
  let metAanspraak := kinderen.filter fun k => aanspraakVoorKind p k m
  kindgebondenBudgetJaarbedrag p (h.partnerInMaand m) metAanspraak.length
    (metAanspraak.filter fun k => isTwaalfTotZestien p k m).length
    (metAanspraak.filter fun k => isZestienOfZeventien p k m).length
    (gezamenlijkInkomen h m)

/-- The wealth test of the Wkb: the Awir shape with the Wkb limits, green investments included.

Art. 1 lid 4: «In afwijking van artikel 7, derde lid, van de Algemene wet inkomensafhankelijke
regelingen, bestaat geen aanspraak op kindgebonden budget indien de rendementsgrondslag [...] van de
ouder aan het begin van het berekeningsjaar meer bedraagt dan € 146.011 of, indien de ouder het
gehele berekeningsjaar dezelfde partner heeft, de gezamenlijke rendementsgrondslag [...] meer
bedraagt dan € 184.633.» -/
@[artikel "Wet op het kindgebonden budget" "1 lid 4"]
def vermogenstoets (p : Parameters) (h : Huishouden) : Bool :=
  binnenVermogensgrens p.vermogensgrens p.vermogensgrensPartners h

/-- The kindgebonden budget awarded for the year: the monthly shares added up, rounded, nil below
€ 24, and nil for the whole year if the wealth test fails (Awir art. 14, Wkb art. 1 lid 4 and
2). -/
@[artikel "Wet op het kindgebonden budget" "1 lid 4, 2; Awir 14 lid 4 en 5"]
def kindgebondenBudget (p : Parameters) (h : Huishouden) (kinderen : List Kind) : ℤ :=
  if vermogenstoets p h then tegemoetkoming (jaarbedrag (bedragInMaand p h kinderen)) else 0

/-! ## Kinderbijslag 2026 (AKW) -/

/-- The kinderbijslag per quarter for the three age groups of AKW art. 12 lid 3. -/
@[artikel "AKW" "12 lid 3"]
structure KinderbijslagBedragen where
  /-- Under 6 on the first day of the quarter. -/
  jongerDan6 : Euro
  /-- 6 to 11 on the first day of the quarter. -/
  van6Tot12 : Euro
  /-- 12 to 17 on the first day of the quarter. -/
  van12Tot18 : Euro

attribute [artikel "AKW" "12 lid 3"] KinderbijslagBedragen.jongerDan6
  KinderbijslagBedragen.van6Tot12 KinderbijslagBedragen.van12Tot18

/-- The amounts for the first and second quarter of 2026 (Stcrt. 2025, 44508).

AKW art. 12 lid 3: «a. jonger is dan 6 jaar: € 295,07 b. 6 jaar of ouder, maar jonger is dan 12
jaar: € 358,30 en c. 12 jaar en ouder, maar jonger is dan 18 jaar: € 421,53» -/
@[artikel "AKW" "12 lid 3 (tekst per 2026-01-01)"]
def kinderbijslagJanuari2026 : KinderbijslagBedragen := ⟨295.07, 358.30, 421.53⟩

/-- The amounts for the third and fourth quarter of 2026 (text in force on 1 July 2026): € 298,40,
€ 362,35 and € 426,29. -/
@[artikel "AKW" "12 lid 3 (tekst per 2026-07-01)"]
def kinderbijslagJuli2026 : KinderbijslagBedragen := ⟨298.40, 362.35, 426.29⟩

/-- The kinderbijslag for one quarter, by the child's age on the first day of that quarter.

AKW art. 12 lid 3: «Het aan een verzekerde over een kalenderkwartaal te betalen bedrag aan
kinderbijslag bedraagt voor een kind, dat op de eerste dag van dat kwartaal: [...]». Art. 7 lid 1:
the child is «jonger [...] dan 18 jaar»; from 18 it is nil. -/
@[artikel "AKW" "7 lid 1, 12 lid 3"]
def kinderbijslagPerKwartaal (b : KinderbijslagBedragen) (leeftijd : ℕ) : Euro :=
  if leeftijd < 6 then b.jongerDan6
  else if leeftijd < 12 then b.van6Tot12
  else if leeftijd < 18 then b.van12Tot18
  else 0

/-- The kinderbijslag for 2026, from the child's age on 1 January, 1 April, 1 July and 1 October.

AKW art. 11 lid 2: «Recht op kinderbijslag over een kalenderkwartaal voor een kind bestaat indien op
de eerste dag van dat kalenderkwartaal is voldaan aan de voorwaarden, bedoeld in artikel 7, [...]».
-/
@[artikel "AKW" "11 lid 2, 12 lid 3"]
def kinderbijslag2026 (leeftijdQ1 leeftijdQ2 leeftijdQ3 leeftijdQ4 : ℕ) : Euro :=
  kinderbijslagPerKwartaal kinderbijslagJanuari2026 leeftijdQ1
    + kinderbijslagPerKwartaal kinderbijslagJanuari2026 leeftijdQ2
    + kinderbijslagPerKwartaal kinderbijslagJuli2026 leeftijdQ3
    + kinderbijslagPerKwartaal kinderbijslagJuli2026 leeftijdQ4

/-! ## Helpers -/

/-- The 2026 yearly amount for a parent without a partner, in closed form. -/
lemma jaarbedrag_alleenstaande (n a b : ℕ) (hn : n ≠ 0) (x : Euro) :
    kindgebondenBudgetJaarbedrag p2026 false n a b x
      = max 0 (n * 2580 + a * 724 + b * 964 + 3416 - pct 7.60 * max 0 (x - 29736)) := by
  simp [kindgebondenBudgetJaarbedrag, somBedragen, verminderdTotNihil, voorZoverMeerDan, p2026,
    drempelinkomen2026, hn]

/-- The 2026 yearly amount for a parent with a partner, in closed form. -/
lemma jaarbedrag_partners (n a b : ℕ) (hn : n ≠ 0) (x : Euro) :
    kindgebondenBudgetJaarbedrag p2026 true n a b x
      = max 0 (n * 2580 + a * 724 + b * 964 - pct 7.60 * max 0 (x - 39141)) := by
  simp [kindgebondenBudgetJaarbedrag, somBedragen, verminderdTotNihil, voorZoverMeerDan, p2026,
    drempelinkomen2026, hn]
  norm_num

/-! ## Results -/

/-- A single parent with income up to € 29.736 gets the full amounts: € 2.580 per child, € 724 or
€ 964 per older child, plus € 3.416 (art. 2 lid 2 to 7). -/
theorem maximum_alleenstaande_ouder {n a b : ℕ} (hn : n ≠ 0) {x : Euro} (hx : x ≤ 29736) :
    kindgebondenBudgetJaarbedrag p2026 false n a b x = n * 2580 + a * 724 + b * 964 + 3416 := by
  rw [jaarbedrag_alleenstaande n a b hn, max_eq_left (by linarith : x - 29736 ≤ 0)]
  simp only [mul_zero, sub_zero]
  exact max_eq_right (by positivity)

/-- Partners with joint income up to € 39.141 get the full amounts, without the € 3.416 (art. 2
lid 2 to 5 and 8). -/
theorem maximum_partners {n a b : ℕ} (hn : n ≠ 0) {x : Euro} (hx : x ≤ 39141) :
    kindgebondenBudgetJaarbedrag p2026 true n a b x = n * 2580 + a * 724 + b * 964 := by
  rw [jaarbedrag_partners n a b hn, max_eq_left (by linarith : x - 39141 ≤ 0)]
  simp only [mul_zero, sub_zero]
  exact max_eq_right (by positivity)

/-- A single parent with income up to € 29.736 who gets a partner without income loses exactly the
€ 3.416 of art. 2 lid 6, whatever the children. -/
theorem partner_kost_alleenstaande_ouderkop {n a b : ℕ} (hn : n ≠ 0) {x : Euro}
    (hx : x ≤ 29736) :
    kindgebondenBudgetJaarbedrag p2026 false n a b x
      - kindgebondenBudgetJaarbedrag p2026 true n a b x = 3416 := by
  rw [maximum_alleenstaande_ouder hn hx, maximum_partners hn (by linarith)]
  ring

/-- More income never gives a higher kindgebonden budget, with or without a partner (art. 2 lid 7
and 8, Awir art. 14). -/
theorem daalt_met_inkomen (metPartner : Bool) (n a b : ℕ) {x y : Euro} (hxy : x ≤ y) :
    tegemoetkoming (kindgebondenBudgetJaarbedrag p2026 metPartner n a b y)
      ≤ tegemoetkoming (kindgebondenBudgetJaarbedrag p2026 metPartner n a b x) := by
  apply tegemoetkoming_monotoon
  have hr : (0 : ℚ) ≤ pct 7.60 := by norm_num [pct]
  by_cases hn : n = 0
  · simp [kindgebondenBudgetJaarbedrag, hn]
  · cases metPartner
    · rw [jaarbedrag_alleenstaande n a b hn, jaarbedrag_alleenstaande n a b hn]
      exact afbouw_antitoon hr hxy
    · rw [jaarbedrag_partners n a b hn, jaarbedrag_partners n a b hn]
      exact afbouw_antitoon hr hxy

/-- A single parent with one child under 12 gets kindgebonden budget (at least € 24) up to an income
of € 108.321, and nothing from € 108.322. -/
theorem eindinkomen_alleenstaande_een_kind {x : Euro} :
    (x ≤ 108321 → 24 ≤ tegemoetkoming (kindgebondenBudgetJaarbedrag p2026 false 1 0 0 x)) ∧
      (108322 ≤ x → tegemoetkoming (kindgebondenBudgetJaarbedrag p2026 false 1 0 0 x) = 0) := by
  have h1 : tegemoetkoming (kindgebondenBudgetJaarbedrag p2026 false 1 0 0 108321) = 24 := by
    decide +kernel
  have h2 : tegemoetkoming (kindgebondenBudgetJaarbedrag p2026 false 1 0 0 108322) = 0 := by
    decide +kernel
  constructor
  · intro hx
    have := daalt_met_inkomen false 1 0 0 hx
    omega
  · intro hx
    have := daalt_met_inkomen false 1 0 0 hx
    rcases tegemoetkoming_nul_of_minstens_24 (kindgebondenBudgetJaarbedrag p2026 false 1 0 0 x)
      with h | h <;> omega

/-- Partners with one child under 12 get kindgebonden budget (at least € 24) up to a joint income
of € 72.779, and nothing from € 72.780. -/
theorem eindinkomen_partners_een_kind {x : Euro} :
    (x ≤ 72779 → 24 ≤ tegemoetkoming (kindgebondenBudgetJaarbedrag p2026 true 1 0 0 x)) ∧
      (72780 ≤ x → tegemoetkoming (kindgebondenBudgetJaarbedrag p2026 true 1 0 0 x) = 0) := by
  have h1 : tegemoetkoming (kindgebondenBudgetJaarbedrag p2026 true 1 0 0 72779) = 24 := by
    decide +kernel
  have h2 : tegemoetkoming (kindgebondenBudgetJaarbedrag p2026 true 1 0 0 72780) = 0 := by
    decide +kernel
  constructor
  · intro hx
    have := daalt_met_inkomen true 1 0 0 hx
    omega
  · intro hx
    have := daalt_met_inkomen true 1 0 0 hx
    rcases tegemoetkoming_nul_of_minstens_24 (kindgebondenBudgetJaarbedrag p2026 true 1 0 0 x)
      with h | h <;> omega

end NlTax.Toeslagen.KindgebondenBudget
