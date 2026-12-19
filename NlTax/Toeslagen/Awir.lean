import NlTax.Basic

/-!
# Awir: the rules all toeslagen share (berekeningsjaar 2026)

In this file
* `Parameters` with `p2026` and `p2025` (all law): the wealth limits of art. 7 lid 3 and 4 and
  the € 6.218 of art. 7 lid 6.
* The toetsingsinkomen (art. 8 lid 1 and 2, AWR art. 21 e): the verzamelinkomen if there is an
  assessment, otherwise the belastbaar loon, plus income not taxable in the Netherlands.
* `Huishouden`: the facts of one household for one year, as inputs.
* Whose income counts (art. 7 lid 1, 2 and 6): the claimant, the partner in the months with a
  partner, and for a regeling that says so the medebewoners, given as one sum per month.
* The month rule (art. 5), the yearly amount as twelve monthly shares, the rounding to whole
  euros (art. 14 lid 4) and the € 24 minimum (art. 14 lid 5).
* The wealth test of art. 7 lid 3 and 4, and its shape, which the Wzt and the Wkb reuse with
  their own limits.
* The drempelinkomen that the Wzt and the Wkb share, with the official 29.736 as a model choice.

Left out (the caller passes values that already reflect them)
* Who is a partner or medebewoner (art. 2 lid 1 e, art. 3): a fact per month.
* The verzamelinkomen itself: computed by `NlTax.Inkomstenbelasting`, passed in here.
* Art. 8 lid 3 to 7 (income after a partnership ends, death, debt relief), art. 9 (residence),
  Uitvoeringsregeling Awir art. 9 (wealth left out on request).
* Advances, payment per month, recovery (art. 16 to 26a).

Open legal questions (the docstring named gives the choice made)
* Months: each month counts for a twelfth of the yearly amount; the law does not say so
  (`jaarbedrag`).
* The € 24 test looks at the rounded amount (`tegemoetkoming`).
* With a full-year partner only the joint limit applies, and green investments count in the joint
  test too (`binnenVermogensgrens`).
* At most one partner in a year (`Huishouden`).
* The drempelinkomen: the law gives 29.735,424, Dienst Toeslagen uses 29.736
  (`drempelinkomen2026`).
-/

namespace NlTax.Toeslagen.Awir

/-! ## Parameters -/

/-- The year-dependent Awir amounts: the wealth limits of art. 7 lid 3 and 4 and the exempt part of
a child's income of art. 7 lid 6. -/
@[artikel "Awir" "7 lid 3, 4 en 6"]
structure Parameters where
  /-- The limit for one person (art. 7 lid 3, first sentence, and lid 4) (2026: 38.479). -/
  vermogensgrens : Euro
  /-- The joint limit with the same partner all year (art. 7 lid 3, second sentence)
  (2026: 76.958). -/
  vermogensgrensPartners : Euro
  /-- The part of a young child's income that does not count (art. 7 lid 6) (2026: 6.218). -/
  vrijgesteldInkomenKind : Euro

attribute [artikel "Awir" "7 lid 3 en 4"] Parameters.vermogensgrens
attribute [artikel "Awir" "7 lid 3"] Parameters.vermogensgrensPartners
attribute [artikel "Awir" "7 lid 6"] Parameters.vrijgesteldInkomenKind

/-- The 2026 amounts (Stcrt. 2025, 40487). Art. 7 lid 3: «[...] meer bedraagt dan € 38.479 [...]
een gezamenlijke rendementsgrondslag [...] van meer dan € 76.958.» Art. 7 lid 6: «[...] slechts in
aanmerking genomen voor zover het meer bedraagt dan € 6.218.» -/
@[artikel "Awir" "7 lid 3, 4 en 6 (tekst per 2026-01-01)"]
def p2026 : Parameters where
  vermogensgrens := 38479
  vermogensgrensPartners := 76958
  vrijgesteldInkomenKind := 6218

/-- The 2025 amounts, all law (text in force on 1 January 2025): € 37.395, € 74.790 and
€ 6.042. -/
@[artikel "Awir" "7 lid 3, 4 en 6 (tekst per 2025-01-01)"]
def p2025 : Parameters where
  vermogensgrens := 37395
  vermogensgrensPartners := 74790
  vrijgesteldInkomenKind := 6042

/-! ## Toetsingsinkomen (art. 8) -/

/-- The inkomensgegeven of one person for the year.

AWR art. 21 e: «1°. indien over een kalenderjaar een aanslag of navorderingsaanslag
inkomstenbelasting is of wordt vastgesteld: het na afloop van dat kalenderjaar van betrokkene over
dat kalenderjaar laatst bepaalde verzamelinkomen; 2°. indien over een kalenderjaar geen aanslag
[...]: het na afloop van dat kalenderjaar van betrokkene over dat kalenderjaar laatst bepaalde
belastbare loon;»
Boxes 1 and 2 enter before loss set-off, because the verzamelinkomen (Wet IB art. 2.18) adds the
income, not the belastbaar inkomen. The amount can be negative. -/
@[artikel "AWR" "21 onderdeel e"]
def inkomensgegeven (heeftAanslag : Bool) (verzamelinkomen belastbaarLoon : Euro) : Euro :=
  if heeftAanslag then verzamelinkomen else belastbaarLoon

/-- The toetsingsinkomen of one person.

Art. 8 lid 1: «Toetsingsinkomen is: het op het berekeningsjaar betrekking hebbende
inkomensgegeven.» Lid 2: «Niet in Nederland belastbaar inkomen, zoals dat bij beschikking is
vastgesteld, wordt in aanvulling op het eerste lid mede als toetsingsinkomen in aanmerking
genomen.»
It is always the income of the whole calendar year, also for a right in only some months. -/
@[artikel "Awir" "8 lid 1 en 2"]
def toetsingsinkomen (inkomensgegeven nietInNederlandBelastbaarInkomen : Euro) : Euro :=
  inkomensgegeven + nietInNederlandBelastbaarInkomen

/-- The part of a medebewoner's toetsingsinkomen that counts.

Art. 7 lid 6: «Het toetsingsinkomen van een medebewoner die een eerstegraads bloed- of aanverwant in
de neergaande lijn of een pleegkind is van de belanghebbende, [...] en die bij de aanvang van het
berekeningsjaar de leeftijd van 23 jaar niet heeft bereikt, wordt voor de toepassing van het tweede
lid slechts in aanmerking genomen voor zover het meer bedraagt dan € 6.218.»
`kindJongerDan23` says the medebewoner is such a child and under 23 on 1 January. -/
@[artikel "Awir" "7 lid 6"]
def inkomenMedebewoner (p : Parameters) (kindJongerDan23 : Bool) (toetsingsinkomen : Euro) :
    Euro :=
  if kindJongerDan23 then voorZoverMeerDan toetsingsinkomen p.vrijgesteldInkomenKind
  else toetsingsinkomen

/-! ## The household and its months -/

/-- The months of the berekeningsjaar, 1 = January. -/
@[modelkeuze "maanden genummerd 1 tot en met 12"]
def maanden : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

/-- The first month in which a change counts.

Art. 5: «[...] wordt een wijziging in de omstandigheden en van de leeftijd van de belanghebbende,
de partner of een medebewoner die zich voordoet na de eerste dag van de maand, in aanmerking
genomen vanaf de eerste dag van de daaropvolgende maand.»
A change on day `dag` of month `maand` counts from that month if it is the 1st, else from the
next month (13 means: not in this year). -/
@[artikel "Awir" "5"]
def ingangsmaand (maand dag : ℕ) : ℕ := if dag = 1 then maand else maand + 1

/-- True in month `k` and every later month: a fact that starts in month `k`. -/
@[modelkeuze "hulpfunctie: vanaf maand k"]
def vanafMaand (k m : ℕ) : Bool := decide (k ≤ m)

/-- The facts of one household for one berekeningsjaar.

Incomes are toetsingsinkomens of the whole year (art. 8). Wealth is the rendementsgrondslag (Wet IB
art. 5.3) on 1 January, with the exempt green investments of art. 5.13 added back.
Model choice: the claimant has at most one partner in the year, so "the same partner all year"
means a partner in all twelve months. Who is a partner (art. 3) or a medebewoner (art. 2 lid 1 e)
is a fact. -/
@[modelkeuze "feiten van het huishouden als invoer; ten hoogste één partner per jaar"]
structure Huishouden where
  /-- The toetsingsinkomen of the belanghebbende. -/
  toetsingsinkomen : Euro
  /-- The toetsingsinkomen of the partner (0 if there is none). -/
  toetsingsinkomenPartner : Euro := 0
  /-- Whether there is a partner on the first day of month `m` (art. 3 and 5). -/
  partnerInMaand : ℕ → Bool := fun _ => false
  /-- The sum of the toetsingsinkomens of the medebewoners in month `m`, each after
  `inkomenMedebewoner` (art. 7 lid 2 and 6). Only the huurtoeslag uses it. -/
  inkomenMedebewoners : ℕ → Euro := fun _ => 0
  /-- The rendementsgrondslag of the belanghebbende on 1 January. -/
  rendementsgrondslag : Euro := 0
  /-- The rendementsgrondslag of the partner on 1 January. -/
  rendementsgrondslagPartner : Euro := 0
  /-- The rendementsgrondslag of each medebewoner who lived there all year (art. 7 lid 4). -/
  rendementsgrondslagMedebewoners : List Euro := []

attribute [artikel "Awir" "8"] Huishouden.toetsingsinkomen Huishouden.toetsingsinkomenPartner
attribute [artikel "Awir" "3, 5, 7 lid 1"] Huishouden.partnerInMaand
attribute [artikel "Awir" "7 lid 2 en 6"] Huishouden.inkomenMedebewoners
attribute [artikel "Awir" "7 lid 3"] Huishouden.rendementsgrondslag
  Huishouden.rendementsgrondslagPartner
attribute [artikel "Awir" "7 lid 4"] Huishouden.rendementsgrondslagMedebewoners

/-- Whether the claimant has the same partner for the whole year (one partner, all twelve
months). -/
@[modelkeuze "dezelfde partner het hele jaar = partner in alle twaalf maanden"]
def partnerHeleJaar (h : Huishouden) : Bool := maanden.all h.partnerInMaand

/-- The income that counts in month `m`: the claimant's, plus the partner's in a month with a
partner.

Art. 7 lid 1: «Ter bepaling van de draagkracht voor de toepassing van een inkomensafhankelijke
regeling wordt het toetsingsinkomen, bedoeld in artikel 8, van de belanghebbende en dat van zijn
partner in aanmerking genomen.» A partner for part of the year adds the full-year income in the
months with a partner and nothing in the other months. -/
@[artikel "Awir" "7 lid 1"]
def gezamenlijkInkomen (h : Huishouden) (m : ℕ) : Euro :=
  h.toetsingsinkomen + (if h.partnerInMaand m then h.toetsingsinkomenPartner else 0)

/-- The income that counts in month `m` for a regeling that counts medebewoners too.

Art. 7 lid 2: «Indien in een inkomensafhankelijke regeling is bepaald dat naast de draagkracht van
de belanghebbende en diens partner ook de draagkracht van medebewoners van belang is [...], wordt
mede het toetsingsinkomen van de medebewoners in aanmerking genomen.» -/
@[artikel "Awir" "7 lid 2"]
def inkomenMetMedebewoners (h : Huishouden) (m : ℕ) : Euro :=
  gezamenlijkInkomen h m + h.inkomenMedebewoners m

/-! ## Wealth (art. 7 lid 3 to 5) -/

/-- The shape of the wealth test: with the same partner all year the joint wealth against
`grensPartners`, otherwise the claimant's own wealth against `grens`. Art. 7 lid 3 (Awir limits),
Wzt art. 3 lid 1 and Wkb art. 1 lid 4 (their own limits) all have this shape.

Art. 7 lid 3: «[...] bestaat geen aanspraak op een tegemoetkoming, indien de rendementsgrondslag
[...] van de belanghebbende aan het begin van het berekeningsjaar meer bedraagt dan € 38.479 [...].
Indien de belanghebbende het gehele berekeningsjaar dezelfde partner heeft, bestaat geen aanspraak
op een tegemoetkoming indien de belanghebbende en zijn partner aan het begin van het
berekeningsjaar een gezamenlijke rendementsgrondslag [...] hebben van meer dan € 76.958.»
Exactly on the limit passes. Model choice: with a full-year partner only the joint test applies,
however the wealth is divided (Handboek Toeslagen hoofdstuk 13: «Het maakt hierbij niet uit hoe het
vermogen onderling over de aanvrager en partner verdeeld is»); read literally, the first sentence
would test the claimant alone as well. The joint test of the Awir does not mention art. 5.13; the
model adds green investments back in both tests. -/
@[artikel "Awir" "7 lid 3",
  modelkeuze "met partner het hele jaar alleen de gezamenlijke grens (handboek hoofdstuk 13)"]
def binnenVermogensgrens (grens grensPartners : Euro) (h : Huishouden) : Bool :=
  if partnerHeleJaar h then
    decide (h.rendementsgrondslag + h.rendementsgrondslagPartner ≤ grensPartners)
  else decide (h.rendementsgrondslag ≤ grens)

/-- The Awir wealth test with the Awir limits, for a regeling that has a wealth test without
limits of its own (in 2026: the huurtoeslag). -/
@[artikel "Awir" "7 lid 3"]
def vermogenstoets (p : Parameters) (h : Huishouden) : Bool :=
  binnenVermogensgrens p.vermogensgrens p.vermogensgrensPartners h

/-- The wealth test for medebewoners, for a regeling that makes their wealth count.

Art. 7 lid 4: «[...] bestaat tevens geen aanspraak op een tegemoetkoming indien de
rendementsgrondslag van een medebewoner aan het begin van het berekeningsjaar meer bedraagt dan
€ 38.479 [...]. Het bepaalde in de eerste en tweede volzin geldt alleen ten aanzien van degenen van
wie het medebewonerschap het gehele berekeningsjaar heeft geduurd.» -/
@[artikel "Awir" "7 lid 4"]
def vermogenstoetsMedebewoners (p : Parameters) (h : Huishouden) : Bool :=
  h.rendementsgrondslagMedebewoners.all fun w => decide (w ≤ p.vermogensgrens)

/-! ## From months to the award (art. 14) -/

/-- The yearly amount: each month adds a twelfth of the yearly amount that fits that month's
situation (0 in a month without a right).

The law fixes the right per month (Wzt art. 2 lid 5, Wkb art. 2 lid 11) and awards per year (art.
2 lid 1 b, art. 14). Model choice: the factor 1/12 is not in the law; it follows the explanatory
memorandum and the handbook (hoofdstuk 23: «iedere maand 1/12 e van de jaarbedragen»). Nothing is
rounded per month (MvT Awir, Kamerstukken II 2004/05, 29 764, nr. 3, p. 47). -/
@[modelkeuze "maandaandeel 1/12 van het jaarbedrag (MvT en handboek; de wet zwijgt)"]
def jaarbedrag (bedragInMaand : ℕ → Euro) : Euro :=
  (maanden.map fun m => bedragInMaand m / 12).sum

/-- The amount rounded to whole euros, halves up.

Art. 14 lid 4: «Het bedrag van de tegemoetkoming wordt rekenkundig afgerond op hele euro’s.»
This is a legal rule here, applied once to the yearly amount. -/
@[artikel "Awir" "14 lid 4"]
def afgerond (x : Euro) : ℤ := heleEuroRekenkundig x

/-- The award for a yearly amount: rounded, and nil below € 24.

Art. 14 lid 5: «Een tegemoetkoming wordt niet toegekend indien deze minder dan € 24 zou bedragen.»
Model choice: the € 24 test looks at the rounded amount, so 23,50 becomes 24 and is paid. The law
does not give the order; the official end incomes of the zorgtoeslag (€ 40.857 and € 51.142) only
come out this way. -/
@[artikel "Awir" "14 lid 4 en 5",
  modelkeuze "de toets aan € 24 na de afronding (volgt uit de officiële eindinkomens)"]
def tegemoetkoming (jaarbedrag : Euro) : ℤ :=
  if afgerond jaarbedrag < 24 then 0 else afgerond jaarbedrag

/-! ## The drempelinkomen of the Wzt and the Wkb -/

/-- The Wml amount per month on 1 January 2026.

Wml art. 8 lid 1 b: «voor de toepassing van wetten die ten aanzien van de berekening van uitkeringen
of tegemoetkomingen naar deze wet verwijzen: over elke uitbetalingstermijn van een maand [...] per 1
januari 2026: € 2.294,40;» (Stcrt. 2025, 34131). -/
@[artikel "Wml" "8 lid 1 onderdeel b (bedrag per 2026-01-01)"]
def minimumloonPerMaandJanuari2026 : Euro := 2294.40

/-- The drempelinkomen as the statute defines it. Wkb art. 1 lid 1 d has the same words.

Wzt art. 1 lid 1 f: «drempelinkomen: 108% van het twaalfvoud van het voor de maand januari van het
berekeningsjaar geldende in artikel 8, eerste lid, onderdeel b, van de Wet minimumloon en
minimumvakantiebijslag bedoelde bedrag per maand;» -/
@[artikel "Wet op de zorgtoeslag" "1 lid 1 onderdeel f"]
def drempelinkomenVolgensWet (minimumloonPerMaand : Euro) : Euro :=
  pct 108 * (12 * minimumloonPerMaand)

/-- The drempelinkomen for 2026 as Dienst Toeslagen applies it: € 29.736.

"Berekening zorgtoeslag 2026" (Dienst Toeslagen, TG 082 - 1Z61FD): «Het drempelinkomen is voor
2026 vastgesteld op € 29.736.» The Wkb calculation sheet and handbook use the same figure.
Model choice: the statute gives 29.735,424 (`drempelinkomen2026_verschil`) and no rule rounds
it. The official tables and end incomes need 29.736, so the model uses it. -/
@[modelkeuze "drempelinkomen 29.736 zoals Dienst Toeslagen; geen wettelijke afrondingsregel"]
def drempelinkomen2026 : Euro := 29736

/-! ## Helpers -/

/-- A constant monthly amount gives that amount for the year. -/
lemma jaarbedrag_constant (x : Euro) : jaarbedrag (fun _ => x) = x := by
  simp [jaarbedrag, maanden]; ring

/-- The rounded amount is at least 24 exactly when the amount is at least 23,50. -/
lemma afgerond_ge_24_iff (x : Euro) : 24 ≤ afgerond x ↔ (47 / 2 : ℚ) ≤ x := by
  unfold afgerond heleEuroRekenkundig
  rw [Int.le_floor]
  push_cast
  constructor <;> intro h <;> linarith

/-- A phase-out `max 0 (a - r * max 0 (x - d))` falls as the income `x` rises. -/
lemma afbouw_antitoon {a r d x y : ℚ} (hr : 0 ≤ r) (hxy : x ≤ y) :
    max 0 (a - r * max 0 (y - d)) ≤ max 0 (a - r * max 0 (x - d)) := by
  have h : max 0 (x - d) ≤ max 0 (y - d) := max_le_max (le_refl 0) (by linarith)
  exact max_le_max (le_refl 0) (by nlinarith)

/-! ## Results -/

/-- No toeslag is ever between € 1 and € 23: the award is nil or at least € 24. -/
theorem tegemoetkoming_nul_of_minstens_24 (x : Euro) :
    tegemoetkoming x = 0 ∨ 24 ≤ tegemoetkoming x := by
  unfold tegemoetkoming
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr (not_lt.mp h)

/-- A higher yearly amount never gives a lower award (art. 14 lid 4 and 5). -/
theorem tegemoetkoming_monotoon {x y : Euro} (hxy : x ≤ y) :
    tegemoetkoming x ≤ tegemoetkoming y := by
  have h : afgerond x ≤ afgerond y := by
    unfold afgerond heleEuroRekenkundig
    exact Int.floor_mono (by linarith)
  unfold tegemoetkoming
  split_ifs <;> omega

/-- A toeslag is paid exactly when the yearly amount is at least € 23,50 (art. 14 lid 4 and 5). -/
theorem tegemoetkoming_pos_iff (x : Euro) : 0 < tegemoetkoming x ↔ (47 / 2 : ℚ) ≤ x := by
  rw [← afgerond_ge_24_iff]
  unfold tegemoetkoming
  split_ifs with h <;> omega

/-- The official drempelinkomen 2026 is 57,6 cents above the statutory formula (Wzt art. 1 lid 1 f,
Wml art. 8 lid 1 b). -/
theorem drempelinkomen2026_verschil :
    drempelinkomenVolgensWet minimumloonPerMaandJanuari2026 = 29735.424 ∧
      drempelinkomen2026 - drempelinkomenVolgensWet minimumloonPerMaandJanuari2026 = 0.576 := by
  decide +kernel

end NlTax.Toeslagen.Awir
