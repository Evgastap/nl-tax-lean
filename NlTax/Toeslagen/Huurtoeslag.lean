import NlTax.Toeslagen.Awir

/-!
# Huurtoeslag (Wet op de huurtoeslag, Wht)

The huurtoeslag pays part of the rent. The tenant always pays the first part himself, the basishuur
(€ 200,71 or € 202,52 a month in 2026, € 210,89 or € 212,70 in 2027). Above it the toeslag covers
100%, then 65%, then 40% of the rent, up to the maximale huurgrens. From that amount it takes off a
part that grows with income.

In this file
* The figures of 2026 and 2027 (`p2026`, `p2027`), from the law, the Besluit op de huurtoeslag and
  the Wet verlaging eigen bijdrage huurtoeslag (Wvebh).
* The amount for one month (art. 13 to 21): `huurtoeslagInMaand`.
* The award for a household, month by month: `huurtoeslag`. The income of medebewoners counts too.
* Results for 2026: the highest amount, the income from which nobody gets anything, 27 or 22 cents
  less per euro of income, rent above the limit, the end incomes, and the wealth limit. Results for
  2027 are in the last section.

Quotes and amounts in the docstrings are those of 2026, unless another year is named.

Left out
* A lower rent after advice of the huurcommissie (art. 5 lid 2): the caller passes the rent.
* The conditions that are facts, as one yes or no per month: an adult tenant, registered at the
  address, an independent home, one toeslag per home (art. 1, 7 lid 2, 8, 9, 11, Awir art. 9, 15).
* Rules on request: Besluit op de huurtoeslag art. 2, 2a and 2b, Awir art. 8 lid 3 and 4,
  Verzamelbesluit Toeslagen 2.4 (through 2026) and 4.3.
* Art. 14 (norminkomens): no calculation article uses it since 2020.

Open legal questions
* The law does not say that the monthly amount stops at nil (`huurtoeslagInMaand`).
* The € 24 test after rounding (`Awir.tegemoetkoming`).
* A rent that changes in the middle of a month: the caller gives the rent of each month.
-/

namespace NlTax.Toeslagen.Huurtoeslag

open Awir

/-! ## The figures of the year -/

/-- The figures of the huurtoeslag that change every year. All amounts of rent are per month. -/
@[artikel "Wet op de huurtoeslag" "13, 16, 17, 20, 21"]
structure Parameters where
  /-- The Awir amounts: wealth limits and the exempt income of a child (Awir art. 7). -/
  awir : Awir.Parameters
  /-- The maximale huurgrens (art. 13 lid 1 a) (2026: 932,93). -/
  maximaleHuurgrens : Euro
  /-- The maximale huurgrens for young households (art. 13 lid 1 b) (2026: 498,20). -/
  maximaleHuurgrensJongeren : Euro
  /-- The kwaliteitskortingsgrens (art. 20 lid 1) (2026: 498,20). -/
  kwaliteitskortingsgrens : Euro
  /-- The aftoppingsgrens for one or two persons (art. 20 lid 2 a) (2026: 713,02). -/
  aftoppingsgrensEenOfTwee : Euro
  /-- The aftoppingsgrens for three or more persons (art. 20 lid 2 b) (2026: 764,14). -/
  aftoppingsgrensDrieOfMeer : Euro
  /-- The normhuur (art. 17 lid 2) (2026: 252,49). -/
  normhuur : Euro
  /-- The reduction of the normhuur for one person (art. 17 lid 3 a) (1,82). -/
  verlagingEenpersoons : Euro
  /-- The reduction of the normhuur for more persons (art. 17 lid 3 b) (3,63). -/
  verlagingMeerpersoons : Euro
  /-- The reduction of the basishuur (Wvebh art. 1) (2026: 48,15). -/
  verlagingBasishuur : Euro
  /-- The percentage for the part up to the aftoppingsgrens (art. 21 lid 1 b) (65%). -/
  percentageTotAftoppingsgrens : ℚ
  /-- The percentage for the part above the aftoppingsgrens (art. 21 lid 1 c) (40%). -/
  percentageBovenAftoppingsgrens : ℚ
  /-- The minimum-inkomensijkpunt for one person (art. 17 lid 1 a) (2026: 23.425). -/
  ijkpuntEenpersoons : Euro
  /-- The minimum-inkomensijkpunt for more persons (art. 17 lid 1 b) (2026: 31.500). -/
  ijkpuntMeerpersoons : Euro
  /-- The afbouwpercentage for one person (art. 21 lid 2 a) (27%). -/
  afbouwpercentageEenpersoons : ℚ
  /-- The afbouwpercentage for more persons (art. 21 lid 2 b) (22%). -/
  afbouwpercentageMeerpersoons : ℚ

attribute [artikel "Awir" "7"] Parameters.awir
attribute [artikel "Wet op de huurtoeslag" "13 lid 1"] Parameters.maximaleHuurgrens
  Parameters.maximaleHuurgrensJongeren
attribute [artikel "Wet op de huurtoeslag" "20"] Parameters.kwaliteitskortingsgrens
  Parameters.aftoppingsgrensEenOfTwee Parameters.aftoppingsgrensDrieOfMeer
attribute [artikel "Wet op de huurtoeslag" "17 lid 2 en 3"] Parameters.normhuur
  Parameters.verlagingEenpersoons Parameters.verlagingMeerpersoons
attribute [artikel "Wet verlaging eigen bijdrage huurtoeslag" "1"] Parameters.verlagingBasishuur
attribute [artikel "Besluit op de huurtoeslag" "7"] Parameters.percentageTotAftoppingsgrens
  Parameters.percentageBovenAftoppingsgrens
attribute [artikel "Regeling huurtoeslaggrenzen" "3"] Parameters.ijkpuntEenpersoons
  Parameters.ijkpuntMeerpersoons
attribute [artikel "Wet op de huurtoeslag" "21 lid 2"] Parameters.afbouwpercentageEenpersoons
  Parameters.afbouwpercentageMeerpersoons

/-- The 2026 figures.

Art. 13 lid 1: «a. € 932,93 per maand als: [...] b. € 498,20 per maand in andere gevallen dan
bedoeld onder a.» Art. 20: «De kwaliteitskortingsgrens is € 498,20 per maand.» and «a. € 713,02
per maand als het huishouden [...] uit één of twee personen bestaat; b. € 764,14 per maand als het
huishouden [...] uit drie of meer personen bestaat.» Art. 17 lid 2: «Bij het
minimum-inkomensijkpunt behoort een normhuur van € 252,49.» Wvebh art. 1: «c. in 2026 verlaagd met
€ 48,15;» Bht art. 7: «[...] is 65.» and «[...] is 40.» Regeling huurtoeslaggrenzen 2026 art. 3:
«a. voor een eenpersoonshuishouden: € 23.425; b. voor een meerpersoonshuishouden: € 31.500;»
Art. 21 lid 2: «a. 27% voor eenpersoonshuishoudens, of b. 22% voor meerpersoonshuishoudens.» -/
@[artikel "Wet op de huurtoeslag" "13, 16, 17, 20, 21 (tekst per 2026-01-01)"]
def p2026 : Parameters where
  awir := Awir.p2026
  maximaleHuurgrens := 932.93
  maximaleHuurgrensJongeren := 498.20
  kwaliteitskortingsgrens := 498.20
  aftoppingsgrensEenOfTwee := 713.02
  aftoppingsgrensDrieOfMeer := 764.14
  normhuur := 252.49
  verlagingEenpersoons := 1.82
  verlagingMeerpersoons := 3.63
  verlagingBasishuur := 48.15
  percentageTotAftoppingsgrens := pct 65
  percentageBovenAftoppingsgrens := pct 40
  ijkpuntEenpersoons := 23425
  ijkpuntMeerpersoons := 31500
  afbouwpercentageEenpersoons := pct 27
  afbouwpercentageMeerpersoons := pct 22

/-- The 2027 figures: Regeling huurtoeslaggrenzen 2027 (Stcrt. 2026, 39507), art. 1 and 3.

Art. 13 lid 1: «‘€ 959,71’» and «‘€ 517,14’». Art. 17 lid 2: «wordt ‘€ 252,49’ vervangen door
‘€ 262,09’». Art. 20: «‘€ 517,14’», «‘€ 740,12’» and «‘€ 793,18’». Ijkpunt: «voor een
eenpersoonshuishouden: € 24.150;» «voor een meerpersoonshuishouden: € 32.475;» Wvebh art. 1: «d. in
2027 verlaagd met € 47,57;». The reductions of art. 17 lid 3 and the percentages do not change. -/
@[artikel "Wet op de huurtoeslag" "13, 16, 17, 20, 21 (tekst per 2027-01-01)"]
def p2027 : Parameters where
  awir := Awir.p2027
  maximaleHuurgrens := 959.71
  maximaleHuurgrensJongeren := 517.14
  kwaliteitskortingsgrens := 517.14
  aftoppingsgrensEenOfTwee := 740.12
  aftoppingsgrensDrieOfMeer := 793.18
  normhuur := 262.09
  verlagingEenpersoons := 1.82
  verlagingMeerpersoons := 3.63
  verlagingBasishuur := 47.57
  percentageTotAftoppingsgrens := pct 65
  percentageBovenAftoppingsgrens := pct 40
  ijkpuntEenpersoons := 24150
  ijkpuntMeerpersoons := 32475
  afbouwpercentageEenpersoons := pct 27
  afbouwpercentageMeerpersoons := pct 22

/-! ## The amount for one month (art. 13 to 21) -/

/-- Whether the household has more than one person: the tenant, the partner and the medebewoners,
without subtenants.

Art. 2: «a. eenpersoonshuishouden: het huishouden van een huurder die, afgezien van een eventuele
onderhuurder [...], als enige een woning bewoont; b. meerpersoonshuishouden: het huishouden van een
huurder die samen met diens partner of een of meer medebewoners een woning bewoont.» -/
@[artikel "Wet op de huurtoeslag" "2"]
def meerpersoonshuishouden (aantalPersonen : ℕ) : Bool := decide (2 ≤ aantalPersonen)

/-- The maximale huurgrens: rent above it gives no huurtoeslag. `jongeren` is the low limit of
lid 1 b, for a household in which the tenant, the partner and the medebewoners are all under 21,
without a child or foster child and without a handicap.

Art. 13 lid 1: «De maximale huurgrens is: a. € 932,93 per maand als: 1º. de huurder, diens partner
of een van de medebewoners 21 jaar of ouder is, dan wel de woning deelt met een kind of pleegkind
van de huurder, diens partner of een medebewoner of 2º. de huurder, diens partner of de medebewoner
jonger dan 21 jaar is, en een handicap heeft of b. € 498,20 per maand in andere gevallen dan
bedoeld onder a.» -/
@[artikel "Wet op de huurtoeslag" "13 lid 1"]
def maximaleHuurgrens (p : Parameters) (jongeren : Bool) : Euro :=
  if jongeren then p.maximaleHuurgrensJongeren else p.maximaleHuurgrens

/-- The aftoppingsgrens: above it the toeslag covers 40% of the rent instead of 65%.

Art. 20 lid 2: «a. € 713,02 per maand als het huishouden van de huurder, afgezien van eventuele
onderhuurders en personen die tot diens huishouden behoren, uit één of twee personen bestaat; b.
€ 764,14 per maand als het huishouden [...] uit drie of meer personen bestaat.» -/
@[artikel "Wet op de huurtoeslag" "20 lid 2"]
def aftoppingsgrens (p : Parameters) (aantalPersonen : ℕ) : Euro :=
  if aantalPersonen ≤ 2 then p.aftoppingsgrensEenOfTwee else p.aftoppingsgrensDrieOfMeer

/-- The basishuur: the part of the rent the tenant always pays. In 2026 that is € 202,52 a month for
one person and € 200,71 for more.

Art. 16: «De basishuur is het gedeelte van de rekenhuur dat minimaal voor rekening van de huurder
blijft. De basishuur is het overeenkomstig artikel 17 berekende bedrag van de normhuur verhoogd met
€ 12 [...]». The € 12 is € 0 since 2023 (Stb. 2022, 528), so it is not in the formula.
Art. 17 lid 3: «De normhuur, bedoeld in het tweede lid, wordt verlaagd met: a. € 1,82 als sprake is
van een eenpersoonshuishouden, en b. € 3,63 als sprake is van een meerpersoonshuishouden.»
Wvebh art. 1: «De overeenkomstig artikel 16 van de Wet op de huurtoeslag berekende basishuur wordt:
[...] c. in 2026 verlaagd met € 48,15;» -/
@[artikel "Wet op de huurtoeslag" "16, 17 lid 2 en 3; Wvebh 1"]
def basishuur (p : Parameters) (aantalPersonen : ℕ) : Euro :=
  p.normhuur
    - (if meerpersoonshuishouden aantalPersonen then p.verlagingMeerpersoons
       else p.verlagingEenpersoons)
    - p.verlagingBasishuur

/-- "het deel van de rekenhuur boven `ondergrens` tot aan `bovengrens`": the part of `huur` between
the two limits, never negative. -/
@[modelkeuze "de wetsformule 'het deel boven ... tot aan ...'"]
def deelTussen (huur ondergrens bovengrens : Euro) : Euro :=
  max 0 (min huur bovengrens - ondergrens)

/-- The huurtoeslag for one month before the income test.

Art. 21 lid 1: «a. het deel van de rekenhuur boven de basishuur tot aan de kwaliteitskortingsgrens
wordt voor 100 procent gesubsidieerd; b. het deel van de rekenhuur boven de kwaliteitskortingsgrens
tot aan de aftoppingsgrens wordt voor een [...] percentage gesubsidieerd; c. het deel van de
rekenhuur boven de aftoppingsgrens wordt voor een [...] percentage gesubsidieerd; d. het deel van
de rekenhuur boven de maximale huurgrens wordt niet gesubsidieerd.»
The code cuts the rent at the maximale huurgrens first (part d) and then adds parts a to c. With the
low limit for young households only part a is left. -/
@[artikel "Wet op de huurtoeslag" "21 lid 1; Besluit op de huurtoeslag 7"]
def huurtoeslagVoorInkomen (p : Parameters) (aantalPersonen : ℕ) (jongeren : Bool)
    (rekenhuur : Euro) : Euro :=
  let huur := min rekenhuur (maximaleHuurgrens p jongeren)
  deelTussen huur (basishuur p aantalPersonen) p.kwaliteitskortingsgrens
    + p.percentageTotAftoppingsgrens
      * deelTussen huur p.kwaliteitskortingsgrens (aftoppingsgrens p aantalPersonen)
    + p.percentageBovenAftoppingsgrens
      * voorZoverMeerDan huur (aftoppingsgrens p aantalPersonen)

/-- The minimum-inkomensijkpunt: the yearly income from which the huurtoeslag falls. Art. 17 lid 1
says how to derive it, and the Regeling huurtoeslaggrenzen 2026 art. 3 gives the result: € 23.425
for one person and € 31.500 for more. -/
@[artikel "Wet op de huurtoeslag" "17 lid 1"]
def minimumInkomensijkpunt (p : Parameters) (aantalPersonen : ℕ) : Euro :=
  if meerpersoonshuishouden aantalPersonen then p.ijkpuntMeerpersoons else p.ijkpuntEenpersoons

/-- The afbouwpercentage: 27% for one person, 22% for more (art. 21 lid 2). -/
@[artikel "Wet op de huurtoeslag" "21 lid 2"]
def afbouwpercentage (p : Parameters) (aantalPersonen : ℕ) : ℚ :=
  if meerpersoonshuishouden aantalPersonen then p.afbouwpercentageMeerpersoons
  else p.afbouwpercentageEenpersoons

/-- The monthly reduction for income. `rekeninkomen` is the yearly income of the household.

Art. 21 lid 2: «Voor elk rekeninkomen boven het minimum-inkomensijkpunt, bedoeld in artikel 17,
wordt, per type huishouden als bedoeld in artikel 2, de overeenkomstig het eerste lid bepaalde
hoogte van de huurtoeslag, verlaagd met de uitkomst van de formule: Y x (afbouwpercentage/12) in
welke formule voorstelt: Y: het rekeninkomen verminderd met het minimum-inkomensijkpunt [...]» -/
@[artikel "Wet op de huurtoeslag" "21 lid 2"]
def afbouw (p : Parameters) (aantalPersonen : ℕ) (rekeninkomen : Euro) : Euro :=
  voorZoverMeerDan rekeninkomen (minimumInkomensijkpunt p aantalPersonen)
    * (afbouwpercentage p aantalPersonen / 12)

/-- The huurtoeslag for one month: the amount of art. 21 lid 1 less the reduction of lid 2.

Model choice: the result is never below nil. The Wht does not say so; the official calculator works
this way. -/
@[artikel "Wet op de huurtoeslag" "21",
  modelkeuze "niet lager dan nihil (rekenhulp Dienst Toeslagen; de wet zwijgt)"]
def huurtoeslagInMaand (p : Parameters) (aantalPersonen : ℕ) (jongeren : Bool)
    (rekenhuur rekeninkomen : Euro) : Euro :=
  verminderdTotNihil (huurtoeslagVoorInkomen p aantalPersonen jongeren rekenhuur)
    (afbouw p aantalPersonen rekeninkomen)

/-! ## The household, month by month -/

/-- The facts of the home in each month, as they are on the first day of the month (Awir art. 5).
Default: no medebewoners, not a young household, all conditions met. -/
@[modelkeuze "feiten van de woning per maand als invoer"]
structure Woning where
  /-- The rent for the bare use of the home (art. 1 d, 5 lid 1 a); for a caravan with the rent of
  its pitch. Service costs do not count from 2026. -/
  rekenhuur : ℕ → Euro
  /-- The number of medebewoners in month `m` (Awir art. 2 lid 1 e): the other people registered at
  the address, without the partner, and without someone who rents a part of the home from the
  claimant under a written contract and that person's household. A parent or child of the claimant
  or the partner, also by marriage, counts even with such a contract.

  Through 2026 two others do not count: someone from Ukraine with temporary protection, unless the
  claimant has that protection too (Awir art. 3b), and, on request, someone who would be the partner
  only through a child under 18 at the address (Awir art. 3 lid 2 e) and lives there because of
  informal care (Verzamelbesluit Toeslagen 2.4). From 2027 both count (Stb. 2026, 326, art. I
  onderdelen A and B). -/
  aantalMedebewoners : ℕ → ℕ := fun _ => 0
  /-- The low maximale huurgrens applies in month `m` (art. 13 lid 1 b). -/
  jongeren : ℕ → Bool := fun _ => false
  /-- The other conditions hold in month `m`: tenant, main residence, registered at the address,
  independent home (art. 1, 8, 9, 11). -/
  voorwaarden : ℕ → Bool := fun _ => true

attribute [artikel "Wet op de huurtoeslag" "5 lid 1"] Woning.rekenhuur
attribute [artikel "Wet op de huurtoeslag" "2; Awir 2 lid 1 onderdeel e"] Woning.aantalMedebewoners
attribute [artikel "Wet op de huurtoeslag" "13 lid 1 onderdeel b"] Woning.jongeren
attribute [artikel "Wet op de huurtoeslag" "1, 8, 9, 11"] Woning.voorwaarden

/-- The size of the household in month `m`: the tenant, the partner if there is one, and the
medebewoners (art. 2 and 20 lid 2). A partner counts only if registered at the tenant's address
(art. 1a lid 3): the caller takes that into account in `partnerInMaand`. -/
@[artikel "Wet op de huurtoeslag" "1a lid 3, 2, 20 lid 2"]
def aantalPersonen (h : Huishouden) (w : Woning) (m : ℕ) : ℕ :=
  1 + (if h.partnerInMaand m then 1 else 0) + w.aantalMedebewoners m

/-- The huurtoeslag for month `m`, nil if a condition fails in that month. The rekeninkomen is the
income of tenant, partner and medebewoners together (art. 1 i and 7 lid 1, Awir art. 7). -/
@[artikel "Wet op de huurtoeslag" "1 onderdeel i, 7 lid 1, 21"]
def bedragInMaand (p : Parameters) (h : Huishouden) (w : Woning) (m : ℕ) : Euro :=
  if w.voorwaarden m then
    huurtoeslagInMaand p (aantalPersonen h w m) (w.jongeren m) (w.rekenhuur m)
      (inkomenMetMedebewoners h m)
  else 0

/-- The huurtoeslag awarded to a household for the year: the twelve months added up, rounded, nil
below € 24, and nil for the whole year if the tenant (with the partner) or a medebewoner has too
much wealth (Awir art. 7 lid 3 and 4, art. 14 lid 4 and 5). -/
@[artikel "Wet op de huurtoeslag" "7 lid 1, 21; Awir 7 lid 3 en 4, 14 lid 4 en 5"]
def huurtoeslag (p : Parameters) (h : Huishouden) (w : Woning) : ℤ :=
  if vermogenstoets p.awir h && vermogenstoetsMedebewoners p.awir h then
    tegemoetkoming (maanden.map (bedragInMaand p h w)).sum
  else 0

/-- Short form: the award for a year in which the household, the rent and the income stay the same,
with wealth within the limits. -/
@[modelkeuze "afkorting: het hele jaar dezelfde situatie"]
def huurtoeslagHeleJaar (p : Parameters) (aantalPersonen : ℕ) (jongeren : Bool)
    (rekenhuur rekeninkomen : Euro) : ℤ :=
  tegemoetkoming (12 * huurtoeslagInMaand p aantalPersonen jongeren rekenhuur rekeninkomen)

/-! ## Helpers -/

/-- The basishuur 2026 is between 200,71 and 202,52. -/
lemma basishuur_tussen (n : ℕ) : 200.71 ≤ basishuur p2026 n ∧ basishuur p2026 n ≤ 202.52 := by
  unfold basishuur
  split_ifs <;> norm_num [p2026]

/-- The aftoppingsgrens 2026 is between 713,02 and 764,14. -/
lemma aftoppingsgrens_tussen (n : ℕ) :
    713.02 ≤ aftoppingsgrens p2026 n ∧ aftoppingsgrens p2026 n ≤ 764.14 := by
  unfold aftoppingsgrens
  split_ifs <;> norm_num [p2026]

/-- Income never adds to the huurtoeslag: the reduction is at least nil. -/
lemma afbouw_nonneg (n : ℕ) (x : Euro) : 0 ≤ afbouw p2026 n x := by
  unfold afbouw afbouwpercentage voorZoverMeerDan
  split_ifs <;> norm_num [p2026, pct]

/-- Before the income test the 2026 amount is at most 537,867 a month. -/
lemma voorInkomen_le (n : ℕ) (j : Bool) (huur : Euro) :
    huurtoeslagVoorInkomen p2026 n j huur ≤ 537.867 := by
  obtain ⟨hb1, hb2⟩ := basishuur_tussen n
  obtain ⟨ha1, ha2⟩ := aftoppingsgrens_tussen n
  have hr : min huur (maximaleHuurgrens p2026 j) ≤ 932.93 :=
    (min_le_right _ _).trans (by unfold maximaleHuurgrens; split_ifs <;> norm_num [p2026])
  simp only [huurtoeslagVoorInkomen, deelTussen, voorZoverMeerDan]
  generalize min huur (maximaleHuurgrens p2026 j) = r at hr ⊢
  generalize basishuur p2026 n = b at hb1 hb2 ⊢
  generalize aftoppingsgrens p2026 n = a at ha1 ha2 ⊢
  have hA : max 0 (min r 498.20 - b) ≤ 498.20 - b :=
    max_le (by linarith) (by linarith [min_le_right r 498.20])
  have hB : max 0 (min r a - 498.20) ≤ a - 498.20 :=
    max_le (by linarith) (by linarith [min_le_right r a])
  have hC : max 0 (r - a) ≤ 932.93 - a := max_le (by linarith) (by linarith)
  simp only [p2026, pct]
  linarith

/-- The monthly amount in the form that the helpers in `NlTax.Toeslagen.Awir` are about. -/
lemma huurtoeslagInMaand_eq (p : Parameters) (n : ℕ) (j : Bool) (huur x : Euro) :
    huurtoeslagInMaand p n j huur x = max 0 (huurtoeslagVoorInkomen p n j huur
      - afbouwpercentage p n / 12 * max 0 (x - minimumInkomensijkpunt p n)) := by
  rw [huurtoeslagInMaand, verminderdTotNihil, afbouw, voorZoverMeerDan, mul_comm]

/-- The monthly part of the afbouwpercentage of 2026 is not negative. -/
lemma afbouwpercentage_nonneg (n : ℕ) : 0 ≤ afbouwpercentage p2026 n / 12 := by
  unfold afbouwpercentage
  split_ifs <;> norm_num [p2026, pct]

/-- Twelve months of huurtoeslag never rise with income, in any year in which the afbouwpercentage
is not negative (art. 21 lid 2). -/
lemma jaarbedrag_antitoon (p : Parameters) (n : ℕ) (hr : 0 ≤ afbouwpercentage p n / 12) (j : Bool)
    (huur : Euro) : Antitone fun x => 12 * huurtoeslagInMaand p n j huur x := by
  intro x y hxy
  have h : huurtoeslagInMaand p n j huur y ≤ huurtoeslagInMaand p n j huur x := by
    simpa only [huurtoeslagInMaand_eq] using afbouw_antitoon hr hxy
  linarith

/-! ## Results -/

/-- No household gets more than € 537,867 huurtoeslag a month in 2026. A household of three or more
with an income up to € 31.500 and a rent of € 932,93 gets exactly that (art. 13, 17, 20 and 21). -/
theorem hoogste_maandbedrag (n : ℕ) (j : Bool) (huur x : Euro) :
    huurtoeslagInMaand p2026 n j huur x ≤ 537.867 ∧
      (3 ≤ n → x ≤ 31500 → huurtoeslagInMaand p2026 n false 932.93 x = 537.867) := by
  constructor
  · exact max_le (by norm_num) (by linarith [voorInkomen_le n j huur, afbouw_nonneg n x])
  · intro hn hx
    have hm : meerpersoonshuishouden n = true := decide_eq_true (by omega)
    have ha : ¬ n ≤ 2 := by omega
    simp only [huurtoeslagInMaand_eq, minimumInkomensijkpunt, hm, ↓reduceIte]
    rw [max_eq_left (show x - p2026.ijkpuntMeerpersoons ≤ 0 by simp only [p2026]; linarith)]
    norm_num [huurtoeslagVoorInkomen, basishuur, aftoppingsgrens, maximaleHuurgrens, hm, ha,
      deelTussen, voorZoverMeerDan, p2026, pct]

/-- From an income of € 60.838,20 no household gets huurtoeslag (art. 21 lid 2). -/
theorem geen_huurtoeslag_vanaf (n : ℕ) (j : Bool) (huur : Euro) {x : Euro} (hx : 60838.20 ≤ x) :
    huurtoeslagInMaand p2026 n j huur x = 0 := by
  have hd : 537.867 ≤ afbouw p2026 n x := by
    unfold afbouw afbouwpercentage minimumInkomensijkpunt voorZoverMeerDan
    split_ifs <;> norm_num [p2026, pct] at * <;>
      rw [max_eq_right (by linarith)] <;> linarith
  exact max_eq_left (by linarith [voorInkomen_le n j huur])

/-- Above € 23.425 (one person) or € 31.500 (more persons) every extra euro of income costs 27 or
22 cents of huurtoeslag a year, as long as some is left (art. 21 lid 2). -/
theorem afbouw_per_euro (n : ℕ) (j : Bool) (huur : Euro) {x y : Euro}
    (hx : minimumInkomensijkpunt p2026 n ≤ x) (hxy : x ≤ y)
    (hy : 0 < huurtoeslagInMaand p2026 n j huur y) :
    12 * (huurtoeslagInMaand p2026 n j huur x - huurtoeslagInMaand p2026 n j huur y)
      = afbouwpercentage p2026 n * (y - x) := by
  rw [huurtoeslagInMaand_eq] at hy
  rw [huurtoeslagInMaand_eq, huurtoeslagInMaand_eq,
    afbouw_lineair (afbouwpercentage_nonneg n) hx hxy hy]
  ring

/-- More income never gives more huurtoeslag (art. 21 lid 2). -/
theorem daalt_met_inkomen (n : ℕ) (j : Bool) (huur : Euro) {x y : Euro} (hxy : x ≤ y) :
    huurtoeslagInMaand p2026 n j huur y ≤ huurtoeslagInMaand p2026 n j huur x := by
  simpa only [huurtoeslagInMaand_eq] using afbouw_antitoon (afbouwpercentage_nonneg n) hxy

/-- Rent above the maximale huurgrens adds nothing: the tenant pays every euro above it in full
(art. 21 lid 1 d). -/
theorem boven_maximale_huurgrens (p : Parameters) (n : ℕ) (j : Bool) {huur x : Euro}
    (hh : maximaleHuurgrens p j ≤ huur) :
    huurtoeslagInMaand p n j huur x = huurtoeslagInMaand p n j (maximaleHuurgrens p j) x := by
  simp only [huurtoeslagInMaand, huurtoeslagVoorInkomen, min_eq_right hh, min_self]

/-- At a rent of € 932,93 the last income that still gives huurtoeslag is € 46.594 for one person,
€ 60.034 for two and € 60.731 for three or more. With one euro more the last € 24 is gone (art. 21,
Awir art. 14 lid 4 and 5). The claim for three persons holds for more, because the figures are the
same. -/
theorem eindinkomen_hoogste_huur {x : Euro} :
    (x ≤ 46594 → 24 ≤ huurtoeslagHeleJaar p2026 1 false 932.93 x) ∧
      (46595 ≤ x → huurtoeslagHeleJaar p2026 1 false 932.93 x = 0) ∧
      (x ≤ 60034 → 24 ≤ huurtoeslagHeleJaar p2026 2 false 932.93 x) ∧
      (60035 ≤ x → huurtoeslagHeleJaar p2026 2 false 932.93 x = 0) ∧
      (x ≤ 60731 → 24 ≤ huurtoeslagHeleJaar p2026 3 false 932.93 x) ∧
      (60732 ≤ x → huurtoeslagHeleJaar p2026 3 false 932.93 x = 0) := by
  have daalt (n : ℕ) := jaarbedrag_antitoon p2026 n (afbouwpercentage_nonneg n) false 932.93
  have e1 := eindinkomen (daalt 1) (a := 46594) (b := 46595)
    (by decide +kernel) (by decide +kernel) x
  have e2 := eindinkomen (daalt 2) (a := 60034) (b := 60035)
    (by decide +kernel) (by decide +kernel) x
  have e3 := eindinkomen (daalt 3) (a := 60731) (b := 60732)
    (by decide +kernel) (by decide +kernel) x
  exact ⟨e1.1, e1.2, e2.1, e2.2, e3.1, e3.2⟩

/-- One euro of wealth can cost the whole year: someone alone with a rent of € 932,93 and an income
of € 20.000 gets € 6.279 with € 38.479 on 1 January, and nothing with € 38.480 (Awir art. 7
lid 3). -/
theorem vermogensgrens_kost_alles :
    huurtoeslag p2026 { toetsingsinkomen := 20000, rendementsgrondslag := 38479 }
        { rekenhuur := fun _ => 932.93 } = 6279 ∧
      huurtoeslag p2026 { toetsingsinkomen := 20000, rendementsgrondslag := 38480 }
        { rekenhuur := fun _ => 932.93 } = 0 := by
  decide +kernel

/-! ## Helpers: the 2027 bounds -/

/-- The basishuur 2027 is between 210,89 and 212,70. -/
lemma basishuur_tussen_2027 (n : ℕ) :
    210.89 ≤ basishuur p2027 n ∧ basishuur p2027 n ≤ 212.70 := by
  unfold basishuur
  split_ifs <;> norm_num [p2027]

/-- The aftoppingsgrens 2027 is between 740,12 and 793,18. -/
lemma aftoppingsgrens_tussen_2027 (n : ℕ) :
    740.12 ≤ aftoppingsgrens p2027 n ∧ aftoppingsgrens p2027 n ≤ 793.18 := by
  unfold aftoppingsgrens
  split_ifs <;> norm_num [p2027]

/-- In 2027 too income never adds to the huurtoeslag: the reduction is at least nil. -/
lemma afbouw_nonneg_2027 (n : ℕ) (x : Euro) : 0 ≤ afbouw p2027 n x := by
  unfold afbouw afbouwpercentage voorZoverMeerDan
  split_ifs <;> norm_num [p2027, pct]

/-- Before the income test the 2027 amount is at most 552,288 a month. -/
lemma voorInkomen_le_2027 (n : ℕ) (j : Bool) (huur : Euro) :
    huurtoeslagVoorInkomen p2027 n j huur ≤ 552.288 := by
  obtain ⟨hb1, hb2⟩ := basishuur_tussen_2027 n
  obtain ⟨ha1, ha2⟩ := aftoppingsgrens_tussen_2027 n
  have hr : min huur (maximaleHuurgrens p2027 j) ≤ 959.71 :=
    (min_le_right _ _).trans (by unfold maximaleHuurgrens; split_ifs <;> norm_num [p2027])
  simp only [huurtoeslagVoorInkomen, deelTussen, voorZoverMeerDan]
  generalize min huur (maximaleHuurgrens p2027 j) = r at hr ⊢
  generalize basishuur p2027 n = b at hb1 hb2 ⊢
  generalize aftoppingsgrens p2027 n = a at ha1 ha2 ⊢
  have hA : max 0 (min r 517.14 - b) ≤ 517.14 - b :=
    max_le (by linarith) (by linarith [min_le_right r 517.14])
  have hB : max 0 (min r a - 517.14) ≤ a - 517.14 :=
    max_le (by linarith) (by linarith [min_le_right r a])
  have hC : max 0 (r - a) ≤ 959.71 - a := max_le (by linarith) (by linarith)
  simp only [p2027, pct]
  linarith

/-! ## Results for 2027 -/

/-- No household gets more than € 552,288 huurtoeslag a month in 2027. A household of three or more
with an income up to € 32.475 and a rent of € 959,71 gets exactly that (art. 13, 17, 20 and 21). -/
theorem hoogste_maandbedrag_2027 (n : ℕ) (j : Bool) (huur x : Euro) :
    huurtoeslagInMaand p2027 n j huur x ≤ 552.288 ∧
      (3 ≤ n → x ≤ 32475 → huurtoeslagInMaand p2027 n false 959.71 x = 552.288) := by
  constructor
  · exact max_le (by norm_num) (by linarith [voorInkomen_le_2027 n j huur, afbouw_nonneg_2027 n x])
  · intro hn hx
    have hm : meerpersoonshuishouden n = true := decide_eq_true (by omega)
    have ha : ¬ n ≤ 2 := by omega
    simp only [huurtoeslagInMaand_eq, minimumInkomensijkpunt, hm, ↓reduceIte]
    rw [max_eq_left (show x - p2027.ijkpuntMeerpersoons ≤ 0 by simp only [p2027]; linarith)]
    norm_num [huurtoeslagVoorInkomen, basishuur, aftoppingsgrens, maximaleHuurgrens, hm, ha,
      deelTussen, voorZoverMeerDan, p2027, pct]

/-- In 2027 no household gets huurtoeslag from an income of € 62.599,80 (art. 21 lid 2). -/
theorem geen_huurtoeslag_vanaf_2027 (n : ℕ) (j : Bool) (huur : Euro) {x : Euro}
    (hx : 62599.80 ≤ x) : huurtoeslagInMaand p2027 n j huur x = 0 := by
  have hd : 552.288 ≤ afbouw p2027 n x := by
    unfold afbouw afbouwpercentage minimumInkomensijkpunt voorZoverMeerDan
    split_ifs <;> norm_num [p2027, pct] at * <;>
      rw [max_eq_right (by linarith)] <;> linarith
  exact max_eq_left (by linarith [voorInkomen_le_2027 n j huur])

/-- At the highest rent that counts in 2027 (€ 959,71) the last income that still gives huurtoeslag
is € 47.939 for one person, € 61.769 for two and € 62.492 for three or more. With one euro more the
last € 24 is gone (art. 21, Awir art. 14 lid 4 and 5). The claim for three persons holds for more,
because the figures are the same. -/
theorem eindinkomen_hoogste_huur_2027 {x : Euro} :
    (x ≤ 47939 → 24 ≤ huurtoeslagHeleJaar p2027 1 false 959.71 x) ∧
      (47940 ≤ x → huurtoeslagHeleJaar p2027 1 false 959.71 x = 0) ∧
      (x ≤ 61769 → 24 ≤ huurtoeslagHeleJaar p2027 2 false 959.71 x) ∧
      (61770 ≤ x → huurtoeslagHeleJaar p2027 2 false 959.71 x = 0) ∧
      (x ≤ 62492 → 24 ≤ huurtoeslagHeleJaar p2027 3 false 959.71 x) ∧
      (62493 ≤ x → huurtoeslagHeleJaar p2027 3 false 959.71 x = 0) := by
  have daalt (n : ℕ) (hr : 0 ≤ afbouwpercentage p2027 n / 12) :=
    jaarbedrag_antitoon p2027 n hr false 959.71
  have e1 := eindinkomen (daalt 1 (by decide +kernel)) (a := 47939) (b := 47940)
    (by decide +kernel) (by decide +kernel) x
  have e2 := eindinkomen (daalt 2 (by decide +kernel)) (a := 61769) (b := 61770)
    (by decide +kernel) (by decide +kernel) x
  have e3 := eindinkomen (daalt 3 (by decide +kernel)) (a := 62492) (b := 62493)
    (by decide +kernel) (by decide +kernel) x
  exact ⟨e1.1, e1.2, e2.1, e2.2, e3.1, e3.2⟩

/-- In 2027 one euro of wealth can cost € 6.447: someone alone with a rent of € 959,71 and an income
of € 20.000 gets that with € 39.480 on 1 January, and nothing with € 39.481 (Awir art. 7 lid 3). -/
theorem vermogensgrens_kost_alles_2027 :
    huurtoeslag p2027 { toetsingsinkomen := 20000, rendementsgrondslag := 39480 }
        { rekenhuur := fun _ => 959.71 } = 6447 ∧
      huurtoeslag p2027 { toetsingsinkomen := 20000, rendementsgrondslag := 39481 }
        { rekenhuur := fun _ => 959.71 } = 0 := by
  decide +kernel

end NlTax.Toeslagen.Huurtoeslag
