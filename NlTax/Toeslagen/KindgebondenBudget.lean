import NlTax.Toeslagen.Awir

/-!
# Kindgebonden budget (Wkb), with the 2026 kinderbijslag (AKW)

The kindgebonden budget is an amount per child for parents with a low or middle income, on top of
the kinderbijslag, which every parent gets whatever the income.

In this file
* The figures of 2026 and 2027 (`p2026`, `p2027`).
* The yearly amount for one situation (art. 2 lid 2 to 8): `kindgebondenBudgetJaarbedrag`.
* Children as facts (`Kind`): for which months there is a right, and when the higher amounts for
  older children start (art. 2 lid 1 and 3 to 5).
* The award for a household, month by month: `kindgebondenBudget`.
* The kinderbijslag per quarter, which changes on 1 July (AKW art. 12 lid 3).
* Results for 2026: the maximum, what a single parent loses with a new partner, and the incomes at
  which the budget for one child ends. For two children see `NlTax.Theorems.Toeslagen`. Results for
  2027 are in the last section.

Quotes and amounts in the docstrings are those of 2026, unless another year is named.

Left out
* Children abroad (art. 2 lid 12 to 14, woonlandfactor), residence (art. 1 lid 5), and advances.
* Two parents who share one kinderbijslag (art. 2 lid 10): the caller gives the children for whom
  this parent has the right.
* Kinderbijslag: double amounts (AKW art. 7 lid 6, 7a), the extra amount of art. 7a lid 2, the
  school condition at 16 and 17, and country percentages (art. 12 lid 2).

Open legal questions
* The drempelinkomen of € 29.736 against € 29.735,424 in the law (`Awir.drempelinkomen2026`), and
  in 2027 € 30.910 against € 30.909,60 (`Awir.drempelinkomen2027`).
* The law does not say that the amount stops at nil; the Handboek Toeslagen does
  (`kindgebondenBudgetJaarbedrag`).
* In the month of the 16th birthday the € 724 still applies, and the € 964 from the next month. We
  found no official example with numbers (`isZestienOfZeventien`).
-/

namespace NlTax.Toeslagen.KindgebondenBudget

open Awir

/-! ## The figures of the year -/

/-- The figures of the kindgebonden budget that change every year. -/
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
  /-- Wealth limit without a partner all year (art. 1 lid 4) (2026: 146.011). -/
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

/-- The 2027 figures (Mededeling, Stcrt. 2026, 43045, onderdeel X).

Art. 2 lid 2: «in onderdeel a: € 2.716 en» «in onderdeel b: € 2.716.» Lid 4: «bedraagt € 743.» Lid
5: «bedraagt € 990.» Lid 6: «bedraagt € 3.505.» Lid 8: «bedragen € 9.650.» Art. 3 lid 5: «met ingang
van 1 januari 2027 8,05%;». Art. 1 lid 4: «bedragen € 119.122, respectievelijk € 158.748», after the
cut of € 29.908 in Stb. 2026, 326, art. VI. The kinderbijslag of 2027 was not published on
24 December 2026, so this file has none. -/
@[artikel "Wet op het kindgebonden budget" "1 lid 4, 2, 3 lid 5 (bedragen per 2027-01-01)"]
def p2027 : Parameters where
  berekeningsjaar := 2027
  bedragPerKind := 2716
  verhoging12Tot16 := 743
  verhoging16En17 := 990
  verhogingAlleenstaandeOuder := 3505
  drempelinkomen := drempelinkomen2027
  verhogingDrempelPartners := 9650
  afbouwpercentage := pct 8.05
  vermogensgrens := 119122
  vermogensgrensPartners := 158748

/-! ## The amount for one situation (art. 2 lid 2 to 8) -/

/-- The amounts per child added up, for `kinderen` children, of whom `kinderen12Tot16` are 12 to 15
and `kinderen16En17` are 16 or 17.

Art. 2 lid 2: «Het kindgebonden budget bedraagt voor een berekeningsjaar: a. indien de ouder
aanspraak heeft voor een kind: € 2.580; b. indien de ouder aanspraak heeft voor twee of meer
kinderen: € 2.580 per kind voor het tweede of volgende kind.» Lid 4 and 5 add € 724 and € 964 per
child in those age groups. -/
@[artikel "Wet op het kindgebonden budget" "2 lid 2, 4 en 5"]
def somBedragen (p : Parameters) (kinderen kinderen12Tot16 kinderen16En17 : ℕ) : Euro :=
  kinderen * p.bedragPerKind + kinderen12Tot16 * p.verhoging12Tot16
    + kinderen16En17 * p.verhoging16En17

/-- The kindgebonden budget for a whole year in one situation: with or without a partner, the
children, and the income that counts (with a partner the joint income). A parent without a partner
gets € 3.416 more (2027: € 3.505; lid 6), which falls with income like the rest.

Art. 2 lid 7: «Bij een toetsingsinkomen van de ouder die geen partner heeft, van meer dan het
drempelinkomen wordt de som van de bedragen waarop recht bestaat op grond van het tweede, vierde,
vijfde en zesde lid verminderd met 7,60% van het verschil tussen het toetsingsinkomen en het
drempelinkomen.» Lid 8: «Bij een gezamenlijk toetsingsinkomen van de ouder en zijn partner van meer
dan het met € 9.405 verhoogde drempelinkomen wordt de som van de bedragen waarop recht bestaat op
grond van het tweede, vierde en vijfde lid verminderd met 7,60% van het verschil [...]».
Model choice: the amount stops at nil. The law does not say so, the Handboek Toeslagen does
(hoofdstuk 23: «Dit leidt bij een hoger toetsingsinkomen uiteindelijk dus tot een kindgebonden
budget van € 0.»). -/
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

/-- A child, as facts: the year and month of birth, and in which months this parent gets
kinderbijslag for it, or would but for the school condition of AKW art. 7 lid 2. For a child that
joins the household later, `kinderbijslag` is false up to and including the month it joins. -/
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

/-- How many months month `m` of the berekeningsjaar lies after the month of birth. In the month of
the child's `a`th birthday this is `12 * a`. -/
@[modelkeuze "hulpfunctie: leeftijd in maanden"]
def maandenSindsGeboorte (p : Parameters) (k : Kind) (m : ℕ) : ℤ :=
  ((p.berekeningsjaar : ℤ) - k.geboortejaar) * 12 + m - k.geboortemaand

/-- Whether the parent has a right for child `k` in month `m`: from the month after the birth up to
and including the month of the 18th birthday.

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
bereikt € 964,00.» Model choice: in the month of the 16th birthday the € 724 still applies (lid 5,
and Handboek Toeslagen hoofdstuk 23 par. 1.10). -/
@[artikel "Wet op het kindgebonden budget" "2 lid 5",
  modelkeuze "in de maand van de 16e verjaardag nog € 724"]
def isZestienOfZeventien (p : Parameters) (k : Kind) (m : ℕ) : Bool :=
  decide (16 * 12 < maandenSindsGeboorte p k m)

/-- The yearly amount that fits month `m`, from the children with a right in that month and the
partner and income of that month. Partners have one right together (art. 2 lid 9), so `kinderen`
holds the children of both.

Art. 2 lid 11: «De aanspraak op een kindgebonden budget wordt voor iedere kalendermaand afzonderlijk
bepaald.» -/
@[artikel "Wet op het kindgebonden budget" "2 lid 9 en 11"]
def bedragInMaand (p : Parameters) (h : Huishouden) (kinderen : List Kind) (m : ℕ) : Euro :=
  let metAanspraak := kinderen.filter fun k => aanspraakVoorKind p k m
  kindgebondenBudgetJaarbedrag p (h.partnerInMaand m) metAanspraak.length
    (metAanspraak.filter fun k => isTwaalfTotZestien p k m).length
    (metAanspraak.filter fun k => isZestienOfZeventien p k m).length
    (gezamenlijkInkomen h m)

/-- The wealth test of the kindgebonden budget: that of the Awir with higher limits.

Art. 1 lid 4: «In afwijking van artikel 7, derde lid, van de Algemene wet inkomensafhankelijke
regelingen, bestaat geen aanspraak op kindgebonden budget indien de rendementsgrondslag [...] van de
ouder aan het begin van het berekeningsjaar meer bedraagt dan € 146.011 of, indien de ouder het
gehele berekeningsjaar dezelfde partner heeft, de gezamenlijke rendementsgrondslag [...] meer
bedraagt dan € 184.633.» -/
@[artikel "Wet op het kindgebonden budget" "1 lid 4"]
def vermogenstoets (p : Parameters) (h : Huishouden) : Bool :=
  binnenVermogensgrens p.vermogensgrens p.vermogensgrensPartners h

/-- The kindgebonden budget awarded to a household for the year: the months added up, rounded, nil
below € 24, and nil for the whole year with too much wealth (Wkb art. 1 lid 4 and 2, Awir
art. 14). -/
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
de eerste dag van dat kalenderkwartaal is voldaan aan de voorwaarden, bedoeld in artikel 7,
[...]». -/
@[artikel "AKW" "11 lid 2, 12 lid 3"]
def kinderbijslag2026 (leeftijdQ1 leeftijdQ2 leeftijdQ3 leeftijdQ4 : ℕ) : Euro :=
  kinderbijslagPerKwartaal kinderbijslagJanuari2026 leeftijdQ1
    + kinderbijslagPerKwartaal kinderbijslagJanuari2026 leeftijdQ2
    + kinderbijslagPerKwartaal kinderbijslagJuli2026 leeftijdQ3
    + kinderbijslagPerKwartaal kinderbijslagJuli2026 leeftijdQ4

/-! ## Helpers: the 2026 formula with its figures filled in -/

/-- The yearly amount for a parent without a partner in 2026. -/
lemma jaarbedrag_alleenstaande (n a b : ℕ) (hn : n ≠ 0) (x : Euro) :
    kindgebondenBudgetJaarbedrag p2026 false n a b x
      = max 0 (n * 2580 + a * 724 + b * 964 + 3416 - pct 7.60 * max 0 (x - 29736)) := by
  simp [kindgebondenBudgetJaarbedrag, somBedragen, verminderdTotNihil, voorZoverMeerDan, p2026,
    drempelinkomen2026, hn]

/-- The yearly amount for a parent with a partner in 2026. -/
lemma jaarbedrag_partners (n a b : ℕ) (hn : n ≠ 0) (x : Euro) :
    kindgebondenBudgetJaarbedrag p2026 true n a b x
      = max 0 (n * 2580 + a * 724 + b * 964 - pct 7.60 * max 0 (x - 39141)) := by
  simp [kindgebondenBudgetJaarbedrag, somBedragen, verminderdTotNihil, voorZoverMeerDan, p2026,
    drempelinkomen2026, hn]
  norm_num

/-- The yearly amount never rises with income. -/
lemma jaarbedrag_antitoon (metPartner : Bool) (n a b : ℕ) :
    Antitone (kindgebondenBudgetJaarbedrag p2026 metPartner n a b) := by
  intro x y hxy
  have hr : (0 : ℚ) ≤ pct 7.60 := by norm_num [pct]
  by_cases hn : n = 0
  · simp [kindgebondenBudgetJaarbedrag, hn]
  cases metPartner
  · simpa only [jaarbedrag_alleenstaande n a b hn] using afbouw_antitoon hr hxy
  · simpa only [jaarbedrag_partners n a b hn] using afbouw_antitoon hr hxy

/-! ## Results -/

/-- A single parent with an income up to € 29.736 gets the full amounts: € 2.580 per child, € 724 or
€ 964 more per older child, plus € 3.416 (art. 2 lid 2 to 7). -/
theorem maximum_alleenstaande_ouder {n a b : ℕ} (hn : n ≠ 0) {x : Euro} (hx : x ≤ 29736) :
    kindgebondenBudgetJaarbedrag p2026 false n a b x = n * 2580 + a * 724 + b * 964 + 3416 := by
  rw [jaarbedrag_alleenstaande n a b hn, max_eq_left (by linarith : x - 29736 ≤ 0), mul_zero,
    sub_zero]
  exact max_eq_right (by positivity)

/-- Partners with a joint income up to € 39.141 get the full amounts, without the € 3.416 (art. 2
lid 2 to 5 and 8). -/
theorem maximum_partners {n a b : ℕ} (hn : n ≠ 0) {x : Euro} (hx : x ≤ 39141) :
    kindgebondenBudgetJaarbedrag p2026 true n a b x = n * 2580 + a * 724 + b * 964 := by
  rw [jaarbedrag_partners n a b hn, max_eq_left (by linarith : x - 39141 ≤ 0), mul_zero, sub_zero]
  exact max_eq_right (by positivity)

/-- A single parent with an income up to € 29.736 who gets a partner without income loses exactly
€ 3.416 a year, whatever the number and age of the children (art. 2 lid 6). -/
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
      ≤ tegemoetkoming (kindgebondenBudgetJaarbedrag p2026 metPartner n a b x) :=
  tegemoetkoming_monotoon (jaarbedrag_antitoon metPartner n a b hxy)

/-- A single parent with one child under 12 gets kindgebonden budget (at least € 24) up to an income
of € 108.321, and nothing from € 108.322. -/
theorem eindinkomen_alleenstaande_een_kind {x : Euro} :
    (x ≤ 108321 → 24 ≤ tegemoetkoming (kindgebondenBudgetJaarbedrag p2026 false 1 0 0 x)) ∧
      (108322 ≤ x → tegemoetkoming (kindgebondenBudgetJaarbedrag p2026 false 1 0 0 x) = 0) :=
  eindinkomen (jaarbedrag_antitoon false 1 0 0) (by decide +kernel) (by decide +kernel) x

/-- Partners with one child under 12 get kindgebonden budget (at least € 24) up to a joint income
of € 72.779, and nothing from € 72.780. -/
theorem eindinkomen_partners_een_kind {x : Euro} :
    (x ≤ 72779 → 24 ≤ tegemoetkoming (kindgebondenBudgetJaarbedrag p2026 true 1 0 0 x)) ∧
      (72780 ≤ x → tegemoetkoming (kindgebondenBudgetJaarbedrag p2026 true 1 0 0 x) = 0) :=
  eindinkomen (jaarbedrag_antitoon true 1 0 0) (by decide +kernel) (by decide +kernel) x

/-! ## Helpers: the 2027 formula with its figures filled in -/

/-- The yearly amount for a parent without a partner in 2027. -/
lemma jaarbedrag_alleenstaande_2027 (n a b : ℕ) (hn : n ≠ 0) (x : Euro) :
    kindgebondenBudgetJaarbedrag p2027 false n a b x
      = max 0 (n * 2716 + a * 743 + b * 990 + 3505 - pct 8.05 * max 0 (x - 30910)) := by
  simp [kindgebondenBudgetJaarbedrag, somBedragen, verminderdTotNihil, voorZoverMeerDan, p2027,
    drempelinkomen2027, hn]

/-- The yearly amount for a parent with a partner in 2027. -/
lemma jaarbedrag_partners_2027 (n a b : ℕ) (hn : n ≠ 0) (x : Euro) :
    kindgebondenBudgetJaarbedrag p2027 true n a b x
      = max 0 (n * 2716 + a * 743 + b * 990 - pct 8.05 * max 0 (x - 40560)) := by
  simp [kindgebondenBudgetJaarbedrag, somBedragen, verminderdTotNihil, voorZoverMeerDan, p2027,
    drempelinkomen2027, hn]
  norm_num

/-- The yearly amount of 2027 never rises with income. -/
lemma jaarbedrag_antitoon_2027 (metPartner : Bool) (n a b : ℕ) :
    Antitone (kindgebondenBudgetJaarbedrag p2027 metPartner n a b) := by
  intro x y hxy
  have hr : (0 : ℚ) ≤ pct 8.05 := by norm_num [pct]
  by_cases hn : n = 0
  · simp [kindgebondenBudgetJaarbedrag, hn]
  cases metPartner
  · simpa only [jaarbedrag_alleenstaande_2027 n a b hn] using afbouw_antitoon hr hxy
  · simpa only [jaarbedrag_partners_2027 n a b hn] using afbouw_antitoon hr hxy

/-! ## Results for 2027 -/

/-- In 2027 a single parent with an income up to € 30.910 gets the full amounts: € 2.716 per child,
€ 743 or € 990 more per older child, plus € 3.505 (art. 2 lid 2 to 7). -/
theorem maximum_alleenstaande_ouder_2027 {n a b : ℕ} (hn : n ≠ 0) {x : Euro} (hx : x ≤ 30910) :
    kindgebondenBudgetJaarbedrag p2027 false n a b x = n * 2716 + a * 743 + b * 990 + 3505 := by
  rw [jaarbedrag_alleenstaande_2027 n a b hn, max_eq_left (by linarith : x - 30910 ≤ 0), mul_zero,
    sub_zero]
  exact max_eq_right (by positivity)

/-- In 2027 partners with a joint income up to € 40.560 get the full amounts, without the € 3.505
(art. 2 lid 2 to 5 and 8). -/
theorem maximum_partners_2027 {n a b : ℕ} (hn : n ≠ 0) {x : Euro} (hx : x ≤ 40560) :
    kindgebondenBudgetJaarbedrag p2027 true n a b x = n * 2716 + a * 743 + b * 990 := by
  rw [jaarbedrag_partners_2027 n a b hn, max_eq_left (by linarith : x - 40560 ≤ 0), mul_zero,
    sub_zero]
  exact max_eq_right (by positivity)

/-- In 2027 a single parent with an income up to € 30.910 who gets a partner without income loses
exactly € 3.505 a year, whatever the number and age of the children (art. 2 lid 6). -/
theorem partner_kost_alleenstaande_ouderkop_2027 {n a b : ℕ} (hn : n ≠ 0) {x : Euro}
    (hx : x ≤ 30910) :
    kindgebondenBudgetJaarbedrag p2027 false n a b x
      - kindgebondenBudgetJaarbedrag p2027 true n a b x = 3505 := by
  rw [maximum_alleenstaande_ouder_2027 hn hx, maximum_partners_2027 hn (by linarith)]
  ring

/-- In 2027 a single parent with one child under 12 gets kindgebonden budget (at least € 24) up to
an income of € 107.897, and nothing from € 107.898. That is € 424 of income less than in 2026,
because the amount falls by 8,05 instead of 7,60 cents per euro (art. 2 lid 7, 3 lid 5). -/
theorem eindinkomen_alleenstaande_een_kind_2027 {x : Euro} :
    (x ≤ 107897 → 24 ≤ tegemoetkoming (kindgebondenBudgetJaarbedrag p2027 false 1 0 0 x)) ∧
      (107898 ≤ x → tegemoetkoming (kindgebondenBudgetJaarbedrag p2027 false 1 0 0 x) = 0) :=
  eindinkomen (jaarbedrag_antitoon_2027 false 1 0 0) (by decide +kernel) (by decide +kernel) x

/-- In 2027 partners with one child under 12 get kindgebonden budget (at least € 24) up to a joint
income of € 74.007, and nothing from € 74.008. -/
theorem eindinkomen_partners_een_kind_2027 {x : Euro} :
    (x ≤ 74007 → 24 ≤ tegemoetkoming (kindgebondenBudgetJaarbedrag p2027 true 1 0 0 x)) ∧
      (74008 ≤ x → tegemoetkoming (kindgebondenBudgetJaarbedrag p2027 true 1 0 0 x) = 0) :=
  eindinkomen (jaarbedrag_antitoon_2027 true 1 0 0) (by decide +kernel) (by decide +kernel) x

end NlTax.Toeslagen.KindgebondenBudget
