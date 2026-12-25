import NlTax.Basic

/-!
# The rules all four toeslagen share (Awir)

A toeslag is a grant from Dienst Toeslagen that falls as income rises. The law on each toeslag says
how much it is. The Algemene wet inkomensafhankelijke regelingen (Awir) says whose income and wealth
count, from which month a change counts, and how the amount of the year is rounded.

Words
* Belanghebbende: the person who claims the toeslag.
* Medebewoner: someone else in the home who is not the partner, such as a child or a parent.
* Berekeningsjaar: the calendar year the toeslag is for.
* Toetsingsinkomen: the income of the whole year that counts for a toeslag.
* Rendementsgrondslag: the wealth of box 3 on 1 January.

In this file
* The amounts of 2026 and 2027 (`p2026`, `p2027`).
* The toetsingsinkomen (art. 8) and whose income counts (art. 7 lid 1, 2 and 6).
* The month rule (art. 5) and the facts of one household (`Huishouden`).
* The wealth test (art. 7 lid 3 and 4). The zorgtoeslag and the kindgebonden budget use the same
  test with limits of their own.
* From months to the award of the year: rounding and the € 24 minimum (art. 14 lid 4 and 5).
* The drempelinkomen, the income from which the zorgtoeslag and the kindgebonden budget fall.

Two ways from months to a year
* Zorgtoeslag and kindgebonden budget are amounts per year. Each month counts for a twelfth of the
  yearly amount that fits that month (`jaarbedrag`).
* Huurtoeslag and kinderopvangtoeslag are amounts per month. The year is the sum of the months.

Left out
* Who is a partner or medebewoner (art. 2 lid 1 e, art. 3): the caller says so per month. The rule
  for partners changes in 2027; `NlTax.Toeslagen.Partnerbegrip` has it for both years.
* The verzamelinkomen: `NlTax.Inkomstenbelasting` computes it, here it is an input.
* Income after a partnership ends, after a death or from forgiven debts (art. 8 lid 3 to 7),
  residence (art. 9), and wealth left out on request (Uitvoeringsregeling Awir art. 9).
* Advances, payment per month and recovery (art. 16 to 26a).

Open legal questions (the choice made is in the docstring of the definition named)
* A month counts for a twelfth of the yearly amount: the law does not say so (`jaarbedrag`).
* The € 24 test looks at the rounded amount (`tegemoetkoming`).
* With a partner all year only the joint wealth limit applies, and green investments count in the
  joint test too (`binnenVermogensgrens`).
* The drempelinkomen is € 29.735,424 by law, and Dienst Toeslagen uses € 29.736
  (`drempelinkomen2026`). In 2027: € 30.909,60 and € 30.910.
-/

namespace NlTax.Toeslagen.Awir

/-! ## The amounts of the year -/

/-- The amounts of art. 7 that change every year: two wealth limits and the part of a child's income
that does not count. -/
@[artikel "Awir" "7 lid 3, 4 en 6"]
structure Parameters where
  /-- The wealth limit for one person (art. 7 lid 3, first sentence, and lid 4) (2026: 38.479). -/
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

/-- The 2027 amounts (Stcrt. 2026, 43889, art. VI onderdeel A). Art. 7 lid 3: «wordt ‘€ 38.479’
vervangen door ‘€ 39.480’ en wordt ‘€ 76.958’ vervangen door ‘€ 78.960’». Art. 7 lid 6: «wordt
‘€ 6.218’ vervangen door ‘€ 6.380’». -/
@[artikel "Awir" "7 lid 3, 4 en 6 (tekst per 2027-01-01)"]
def p2027 : Parameters where
  vermogensgrens := 39480
  vermogensgrensPartners := 78960
  vrijgesteldInkomenKind := 6380

/-! ## The income of one person (art. 8) -/

/-- The inkomensgegeven, the income the tax office reports for one person for the year: the
verzamelinkomen if there is an income tax assessment, otherwise the belastbaar loon.

AWR art. 21 e: «1°. indien over een kalenderjaar een aanslag of navorderingsaanslag
inkomstenbelasting is of wordt vastgesteld: het [...] laatst bepaalde verzamelinkomen; 2°. indien
over een kalenderjaar geen aanslag [...]: het [...] laatst bepaalde belastbare loon;»
The verzamelinkomen is taken before losses of other years (Wet IB art. 2.18). It can be negative. -/
@[artikel "AWR" "21 onderdeel e"]
def inkomensgegeven (heeftAanslag : Bool) (verzamelinkomen belastbaarLoon : Euro) : Euro :=
  if heeftAanslag then verzamelinkomen else belastbaarLoon

/-- The toetsingsinkomen of one person: the inkomensgegeven plus income that the Netherlands does
not tax. It is the income of the whole year, also when the toeslag is for only some months.

Art. 8 lid 1: «Toetsingsinkomen is: het op het berekeningsjaar betrekking hebbende
inkomensgegeven.» Lid 2: «Niet in Nederland belastbaar inkomen, zoals dat bij beschikking is
vastgesteld, wordt in aanvulling op het eerste lid mede als toetsingsinkomen in aanmerking
genomen.» -/
@[artikel "Awir" "8 lid 1 en 2"]
def toetsingsinkomen (inkomensgegeven nietInNederlandBelastbaarInkomen : Euro) : Euro :=
  inkomensgegeven + nietInNederlandBelastbaarInkomen

/-- The part of a medebewoner's toetsingsinkomen that counts: for a child under 23 only the part
above € 6.218 (2027: € 6.380). `kindJongerDan23` says that the medebewoner is such a child on 1
January.

Art. 7 lid 6: «Het toetsingsinkomen van een medebewoner die een eerstegraads bloed- of aanverwant in
de neergaande lijn of een pleegkind is van de belanghebbende, [...] en die bij de aanvang van het
berekeningsjaar de leeftijd van 23 jaar niet heeft bereikt, wordt voor de toepassing van het tweede
lid slechts in aanmerking genomen voor zover het meer bedraagt dan € 6.218.» -/
@[artikel "Awir" "7 lid 6"]
def inkomenMedebewoner (p : Parameters) (kindJongerDan23 : Bool) (toetsingsinkomen : Euro) :
    Euro :=
  if kindJongerDan23 then voorZoverMeerDan toetsingsinkomen p.vrijgesteldInkomenKind
  else toetsingsinkomen

/-! ## The household and its months -/

/-- The months of the year, 1 = January. Facts per month are functions from month numbers; only 1 to
12 are ever read. -/
@[modelkeuze "maanden genummerd 1 tot en met 12"]
def maanden : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

/-- The first month in which a change on day `dag` of month `maand` counts: that month if the day is
the 1st, otherwise the next month (13 means: not this year).

Art. 5: «[...] wordt een wijziging in de omstandigheden en van de leeftijd van de belanghebbende,
de partner of een medebewoner die zich voordoet na de eerste dag van de maand, in aanmerking
genomen vanaf de eerste dag van de daaropvolgende maand.» -/
@[artikel "Awir" "5"]
def ingangsmaand (maand dag : ℕ) : ℕ := if dag = 1 then maand else maand + 1

/-- The facts of one household for one year: incomes, wealth, and the months with a partner.

Incomes are toetsingsinkomens of the whole year (art. 8). Wealth is the rendementsgrondslag on 1
January (Wet IB art. 5.3), with the exempt green investments of art. 5.13 added back.
Model choice: at most one partner in the year, so "the same partner all year" means a partner in all
twelve months. -/
@[modelkeuze "feiten van het huishouden als invoer; ten hoogste één partner per jaar"]
structure Huishouden where
  /-- The toetsingsinkomen of the claimant. -/
  toetsingsinkomen : Euro
  /-- The toetsingsinkomen of the partner (0 if there is none). -/
  toetsingsinkomenPartner : Euro := 0
  /-- Whether there is a partner on the first day of month `m` (art. 3 and 5). -/
  partnerInMaand : ℕ → Bool := fun _ => false
  /-- The sum of the incomes of the medebewoners in month `m`, each after `inkomenMedebewoner`
  (art. 7 lid 2 and 6). Only the huurtoeslag uses it. -/
  inkomenMedebewoners : ℕ → Euro := fun _ => 0
  /-- The wealth of the claimant on 1 January. -/
  rendementsgrondslag : Euro := 0
  /-- The wealth of the partner on 1 January. -/
  rendementsgrondslagPartner : Euro := 0
  /-- The wealth of each medebewoner who lived there all year (art. 7 lid 4). -/
  rendementsgrondslagMedebewoners : List Euro := []

attribute [artikel "Awir" "8"] Huishouden.toetsingsinkomen Huishouden.toetsingsinkomenPartner
attribute [artikel "Awir" "3, 5, 7 lid 1"] Huishouden.partnerInMaand
attribute [artikel "Awir" "7 lid 2 en 6"] Huishouden.inkomenMedebewoners
attribute [artikel "Awir" "7 lid 3"] Huishouden.rendementsgrondslag
  Huishouden.rendementsgrondslagPartner
attribute [artikel "Awir" "7 lid 4"] Huishouden.rendementsgrondslagMedebewoners

/-- Whether the claimant has the same partner for the whole year. -/
@[modelkeuze "dezelfde partner het hele jaar = partner in alle twaalf maanden"]
def partnerHeleJaar (h : Huishouden) : Bool := maanden.all h.partnerInMaand

/-- The income that counts in month `m`: the claimant's, plus the partner's in a month with a
partner. It is the partner's income of the whole year, also when he was there for one month.

Art. 7 lid 1: «Ter bepaling van de draagkracht voor de toepassing van een inkomensafhankelijke
regeling wordt het toetsingsinkomen, bedoeld in artikel 8, van de belanghebbende en dat van zijn
partner in aanmerking genomen.» -/
@[artikel "Awir" "7 lid 1"]
def gezamenlijkInkomen (h : Huishouden) (m : ℕ) : Euro :=
  h.toetsingsinkomen + (if h.partnerInMaand m then h.toetsingsinkomenPartner else 0)

/-- The income that counts in month `m` for a toeslag that looks at the medebewoners too.

Art. 7 lid 2: «Indien in een inkomensafhankelijke regeling is bepaald dat naast de draagkracht van
de belanghebbende en diens partner ook de draagkracht van medebewoners van belang is [...], wordt
mede het toetsingsinkomen van de medebewoners in aanmerking genomen.» -/
@[artikel "Awir" "7 lid 2"]
def inkomenMetMedebewoners (h : Huishouden) (m : ℕ) : Euro :=
  gezamenlijkInkomen h m + h.inkomenMedebewoners m

/-! ## Wealth (art. 7 lid 3 to 5) -/

/-- Whether the wealth of the household is within the limits: with the same partner all year the
joint wealth against `grensPartners`, otherwise the claimant's own wealth against `grens`. Wealth of
exactly the limit passes.

Art. 7 lid 3: «[...] bestaat geen aanspraak op een tegemoetkoming, indien de rendementsgrondslag
[...] van de belanghebbende aan het begin van het berekeningsjaar meer bedraagt dan € 38.479 [...].
Indien de belanghebbende het gehele berekeningsjaar dezelfde partner heeft, bestaat geen aanspraak
op een tegemoetkoming indien de belanghebbende en zijn partner aan het begin van het
berekeningsjaar een gezamenlijke rendementsgrondslag [...] hebben van meer dan € 76.958.»
Model choice: with a partner all year only the joint limit applies, however the wealth is divided
(Handboek Toeslagen, hoofdstuk 13: «Het maakt hierbij niet uit hoe het vermogen onderling over de
aanvrager en partner verdeeld is»). Read literally, the first sentence would test the claimant alone
as well. The second sentence does not mention green investments; the model counts them in both. -/
@[artikel "Awir" "7 lid 3",
  modelkeuze "met partner het hele jaar alleen de gezamenlijke grens (handboek hoofdstuk 13)"]
def binnenVermogensgrens (grens grensPartners : Euro) (h : Huishouden) : Bool :=
  if partnerHeleJaar h then
    decide (h.rendementsgrondslag + h.rendementsgrondslagPartner ≤ grensPartners)
  else decide (h.rendementsgrondslag ≤ grens)

/-- The wealth test with the limits of the Awir. Only the huurtoeslag uses these; the zorgtoeslag
and the kindgebonden budget have higher ones. -/
@[artikel "Awir" "7 lid 3"]
def vermogenstoets (p : Parameters) (h : Huishouden) : Bool :=
  binnenVermogensgrens p.vermogensgrens p.vermogensgrensPartners h

/-- The wealth test for medebewoners, for a toeslag that makes their wealth count: each of them who
lived there all year against the limit for one person.

Art. 7 lid 4: «[...] bestaat tevens geen aanspraak op een tegemoetkoming indien de
rendementsgrondslag van een medebewoner aan het begin van het berekeningsjaar meer bedraagt dan
€ 38.479 [...]. Het bepaalde in de eerste en tweede volzin geldt alleen ten aanzien van degenen van
wie het medebewonerschap het gehele berekeningsjaar heeft geduurd.» -/
@[artikel "Awir" "7 lid 4"]
def vermogenstoetsMedebewoners (p : Parameters) (h : Huishouden) : Bool :=
  h.rendementsgrondslagMedebewoners.all fun w => decide (w ≤ p.vermogensgrens)

/-! ## From months to the award of the year (art. 14) -/

/-- The amount of the year for a toeslag with yearly amounts: each month adds a twelfth of the
yearly amount that fits that month (0 in a month without a right). Nothing is rounded per month.

Model choice: the law fixes the right per month (Wzt art. 2 lid 5, Wkb art. 2 lid 11) and awards it
per year (art. 14), but does not give the factor 1/12. The explanatory memorandum (Kamerstukken II
2004/05, 29 764, nr. 3) and the Handboek Toeslagen do (hoofdstuk 23: «iedere maand 1/12 e van de
jaarbedragen»). -/
@[modelkeuze "maandaandeel 1/12 van het jaarbedrag (MvT en handboek; de wet zwijgt)"]
def jaarbedrag (bedragInMaand : ℕ → Euro) : Euro :=
  (maanden.map fun m => bedragInMaand m / 12).sum

/-- The amount rounded to whole euros, halves up. The law orders this once, for the whole year.

Art. 14 lid 4: «Het bedrag van de tegemoetkoming wordt rekenkundig afgerond op hele euro’s.» -/
@[artikel "Awir" "14 lid 4"]
def afgerond (x : Euro) : ℤ := heleEuroRekenkundig x

/-- The award for a yearly amount: rounded, and nil below € 24.

Art. 14 lid 5: «Een tegemoetkoming wordt niet toegekend indien deze minder dan € 24 zou bedragen.»
Model choice: round first and then test against € 24, so 23,50 becomes 24 and is paid. The law does
not give the order. The official incomes at which the zorgtoeslag ends only come out this way:
€ 40.857 and € 51.142 in 2026, € 43.017 and € 54.290 in 2027. -/
@[artikel "Awir" "14 lid 4 en 5",
  modelkeuze "de toets aan € 24 na de afronding (volgt uit de officiële eindinkomens)"]
def tegemoetkoming (jaarbedrag : Euro) : ℤ :=
  if afgerond jaarbedrag < 24 then 0 else afgerond jaarbedrag

/-! ## The drempelinkomen of the zorgtoeslag and the kindgebonden budget -/

/-- The monthly minimum wage amount of January 2026 that other laws refer to: € 2.294,40.

Wml art. 8 lid 1 b: «voor de toepassing van wetten die ten aanzien van de berekening van uitkeringen
of tegemoetkomingen naar deze wet verwijzen: over elke uitbetalingstermijn van een maand [...] per 1
januari 2026: € 2.294,40;» (Stcrt. 2025, 34131). -/
@[artikel "Wml" "8 lid 1 onderdeel b (bedrag per 2026-01-01)"]
def minimumloonPerMaandJanuari2026 : Euro := 2294.40

/-- The same amount for January 2027: «€ 2.385,00» (Stcrt. 2026, 38817, art. 1 onderdeel b). -/
@[artikel "Wml" "8 lid 1 onderdeel b (bedrag per 2027-01-01)"]
def minimumloonPerMaandJanuari2027 : Euro := 2385

/-- The drempelinkomen as the law defines it: 108% of twelve times the monthly minimum wage amount
of January. Wkb art. 1 lid 1 d has the same words.

Wzt art. 1 lid 1 f: «drempelinkomen: 108% van het twaalfvoud van het voor de maand januari van het
berekeningsjaar geldende in artikel 8, eerste lid, onderdeel b, van de Wet minimumloon en
minimumvakantiebijslag bedoelde bedrag per maand;» -/
@[artikel "Wet op de zorgtoeslag" "1 lid 1 onderdeel f"]
def drempelinkomenVolgensWet (minimumloonPerMaand : Euro) : Euro :=
  pct 108 * (12 * minimumloonPerMaand)

/-- The drempelinkomen for 2026 that Dienst Toeslagen uses: € 29.736.

"Berekening zorgtoeslag 2026" (Dienst Toeslagen, TG 082 - 1Z61FD): «Het drempelinkomen is voor
2026 vastgesteld op € 29.736.»
Model choice: the law gives € 29.735,424 (`drempelinkomen2026_verschil`) and has no rule that rounds
it. The official tables and end incomes need € 29.736, so the model uses it. -/
@[modelkeuze "drempelinkomen 29.736 zoals Dienst Toeslagen; geen wettelijke afrondingsregel"]
def drempelinkomen2026 : Euro := 29736

/-- The drempelinkomen for 2027 that Dienst Toeslagen uses: € 30.910.

Model choice: the law gives € 30.909,60 and has no rule that rounds it. The official month table and
the end income of € 43.017 for the zorgtoeslag in 2027 need € 30.910. -/
@[modelkeuze "drempelinkomen 30.910 zoals Dienst Toeslagen; geen wettelijke afrondingsregel"]
def drempelinkomen2027 : Euro := 30910

/-! ## Helpers -/

/-- The rounded amount is at least 24 exactly when the amount is at least 23,50. -/
lemma afgerond_ge_24_iff (x : Euro) : 24 ≤ afgerond x ↔ (47 / 2 : ℚ) ≤ x := by
  rw [afgerond, heleEuroRekenkundig, Int.le_floor]
  push_cast
  constructor <;> intro h <;> linarith

/-! ## Results -/

/-- No toeslag is ever between € 1 and € 23: the award is nil or at least € 24 (art. 14 lid 5). -/
theorem tegemoetkoming_nul_of_minstens_24 (x : Euro) :
    tegemoetkoming x = 0 ∨ 24 ≤ tegemoetkoming x := by
  unfold tegemoetkoming
  split_ifs <;> omega

/-- A higher yearly amount never gives a lower award (art. 14 lid 4 and 5). -/
theorem tegemoetkoming_monotoon {x y : Euro} (hxy : x ≤ y) :
    tegemoetkoming x ≤ tegemoetkoming y := by
  have h : afgerond x ≤ afgerond y := Int.floor_mono (by linarith)
  unfold tegemoetkoming
  split_ifs <;> omega

/-- A toeslag is paid exactly when the yearly amount is at least € 23,50 (art. 14 lid 4 and 5). -/
theorem tegemoetkoming_pos_iff (x : Euro) : 0 < tegemoetkoming x ↔ (47 / 2 : ℚ) ≤ x := by
  rw [← afgerond_ge_24_iff]
  unfold tegemoetkoming
  split_ifs <;> omega

/-- The drempelinkomen that Dienst Toeslagen uses for 2026 is 57,6 cents above the one in the law
(Wzt art. 1 lid 1 f, Wml art. 8 lid 1 b). -/
theorem drempelinkomen2026_verschil :
    drempelinkomenVolgensWet minimumloonPerMaandJanuari2026 = 29735.424 ∧
      drempelinkomen2026 - drempelinkomenVolgensWet minimumloonPerMaandJanuari2026 = 0.576 := by
  decide +kernel

/-- The drempelinkomen that Dienst Toeslagen uses for 2027 is 40 cents above the one in the law
(Wzt art. 1 lid 1 f, Wml art. 8 lid 1 b). -/
theorem drempelinkomen2027_verschil :
    drempelinkomenVolgensWet minimumloonPerMaandJanuari2027 = 30909.60 ∧
      drempelinkomen2027 - drempelinkomenVolgensWet minimumloonPerMaandJanuari2027 = 0.40 := by
  decide +kernel

/-! ## Helpers for the files of the toeslagen

Each of them, except the kinderopvangtoeslag, has the form `max 0 (a - r * max 0 (x - d))` for an
income `x`: an amount `a` that falls by `r` per euro above the threshold `d`, down to nil. -/

/-- Such an amount never rises with income. -/
lemma afbouw_antitoon {a r d x y : ℚ} (hr : 0 ≤ r) (hxy : x ≤ y) :
    max 0 (a - r * max 0 (y - d)) ≤ max 0 (a - r * max 0 (x - d)) := by
  have h : max 0 (x - d) ≤ max 0 (y - d) := max_le_max le_rfl (by linarith)
  exact max_le_max le_rfl (by nlinarith)

/-- Such an amount falls by exactly `r` per euro above `d`, as long as some is left. -/
lemma afbouw_lineair {a r d x y : ℚ} (hr : 0 ≤ r) (hx : d ≤ x) (hxy : x ≤ y)
    (hy : 0 < max 0 (a - r * max 0 (y - d))) :
    max 0 (a - r * max 0 (x - d)) - max 0 (a - r * max 0 (y - d)) = r * (y - x) := by
  rw [max_eq_right (by linarith : 0 ≤ x - d), max_eq_right (by linarith : 0 ≤ y - d)] at *
  have hy' : 0 < a - r * (y - d) := (lt_max_iff.mp hy).resolve_left (lt_irrefl 0)
  rw [max_eq_right (by nlinarith), max_eq_right hy'.le]
  ring

/-- Where a toeslag ends: if the yearly amount `f` never rises with income, the award is € 24 at
income `a` and nothing at income `b`, then there is an award up to `a` and none from `b`. -/
lemma eindinkomen {f : Euro → Euro} (hf : Antitone f) {a b : Euro}
    (ha : tegemoetkoming (f a) = 24) (hb : tegemoetkoming (f b) = 0) (x : Euro) :
    (x ≤ a → 24 ≤ tegemoetkoming (f x)) ∧ (b ≤ x → tegemoetkoming (f x) = 0) := by
  refine ⟨fun h => ha ▸ tegemoetkoming_monotoon (hf h), fun h => ?_⟩
  have := tegemoetkoming_monotoon (hf h)
  rcases tegemoetkoming_nul_of_minstens_24 (f x) with h' | h' <;> omega

end NlTax.Toeslagen.Awir
