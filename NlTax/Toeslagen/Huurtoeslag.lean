import NlTax.Toeslagen.Awir

/-!
# Huurtoeslag 2026 (Wet op de huurtoeslag)

In this file
* `Parameters` with `p2026`: the rent limits (art. 13 and 20), the normhuur (art. 17), the
  reduction of the Wet verlaging eigen bijdrage huurtoeslag, the percentages of the Besluit op de
  huurtoeslag (art. 7), and the ijkpunten and phase-out rates of art. 21 lid 2.
* The basishuur (art. 16 and 17, Wvebh art. 1) and the amount for one month (art. 21):
  `huurtoeslagInMaand`.
* The household month by month: rent, medebewoners and the low rent limit are facts per month;
  the rekeninkomen is the income of tenant, partner and medebewoners (Awir art. 7 lid 1, 2, 6).
* The award: the twelve months added up, rounded, nil below € 24, and nil if a wealth test fails
  (Awir art. 7 lid 3 and 4, art. 14): `huurtoeslag`.
* Results: the highest monthly amount, nothing from a rekeninkomen of € 60.838,20, 27 or 22 cents
  less per euro of income, rent above the limit adds nothing, the end incomes at the highest
  rent, and the wealth cliff.

Left out
* The lower rent after advice of the huurcommissie (art. 5 lid 2): the caller passes the rent.
* Conditions that are facts (tenant, adult, registered, independent home, one toeslag per home;
  art. 1, 7 lid 2, 8, 9, 11, Awir art. 9 and 15): one Bool per month.
* Rules on request: Besluit op de huurtoeslag art. 2, 2a and 2b, Awir art. 8 lid 3 and 4,
  Verzamelbesluit Toeslagen 4.3.
* Art. 14 (norminkomens): no calculation article uses it since 2020.

Open legal questions
* The monthly amount never goes below nil: the law does not say so (`huurtoeslagInMaand`).
* The € 24 test after rounding (`Awir.tegemoetkoming`).
* A rent that changes in the middle of a month: the rent of each month is a fact.
-/

namespace NlTax.Toeslagen.Huurtoeslag

open Awir

/-! ## Parameters -/

/-- The year-dependent figures of the huurtoeslag. -/
@[artikel "Wet op de huurtoeslag" "13, 16, 17, 20, 21"]
structure Parameters where
  /-- The Awir amounts: wealth limits and the exempt income of a child (Awir art. 7). -/
  awir : Awir.Parameters
  /-- The maximale huurgrens (art. 13 lid 1 a) (2026: 932,93 a month). -/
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
  /-- The amount added to the normhuur in art. 16 (the € 12, € 0 since 2023). -/
  verhogingBasishuur : Euro
  /-- The reduction of the basishuur (Wvebh art. 1) (2026: 48,15). -/
  verlagingBasishuur : Euro
  /-- The percentage for the part up to the aftoppingsgrens (art. 21 lid 1 b) (65). -/
  percentageTotAftoppingsgrens : ℚ
  /-- The percentage for the part above the aftoppingsgrens (art. 21 lid 1 c) (40). -/
  percentageBovenAftoppingsgrens : ℚ
  /-- The minimum-inkomensijkpunt for one person (art. 17 lid 1 a) (2026: 23.425). -/
  ijkpuntEenpersoons : Euro
  /-- The minimum-inkomensijkpunt for more persons (art. 17 lid 1 b) (2026: 31.500). -/
  ijkpuntMeerpersoons : Euro
  /-- The afbouwpercentage for one person (art. 21 lid 2 a) (27). -/
  afbouwpercentageEenpersoons : ℚ
  /-- The afbouwpercentage for more persons (art. 21 lid 2 b) (22). -/
  afbouwpercentageMeerpersoons : ℚ

attribute [artikel "Awir" "7"] Parameters.awir
attribute [artikel "Wet op de huurtoeslag" "13 lid 1"] Parameters.maximaleHuurgrens
  Parameters.maximaleHuurgrensJongeren
attribute [artikel "Wet op de huurtoeslag" "20"] Parameters.kwaliteitskortingsgrens
  Parameters.aftoppingsgrensEenOfTwee Parameters.aftoppingsgrensDrieOfMeer
attribute [artikel "Wet op de huurtoeslag" "17 lid 2 en 3"] Parameters.normhuur
  Parameters.verlagingEenpersoons Parameters.verlagingMeerpersoons
attribute [artikel "Wet op de huurtoeslag" "16"] Parameters.verhogingBasishuur
attribute [artikel "Wet verlaging eigen bijdrage huurtoeslag" "1"] Parameters.verlagingBasishuur
attribute [artikel "Besluit op de huurtoeslag" "7"] Parameters.percentageTotAftoppingsgrens
  Parameters.percentageBovenAftoppingsgrens
attribute [artikel "Regeling huurtoeslaggrenzen 2026" "3"] Parameters.ijkpuntEenpersoons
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
Art. 21 lid 2: «a. 27% voor eenpersoonshuishoudens, of b. 22% voor meerpersoonshuishoudens.»
The € 12 of art. 16 is € 0 since 2023 (Stb. 2022, 528: «[...] wordt «€ 16,94» vervangen door
«€ 0».»). -/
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
  verhogingBasishuur := 0
  verlagingBasishuur := 48.15
  percentageTotAftoppingsgrens := 65
  percentageBovenAftoppingsgrens := 40
  ijkpuntEenpersoons := 23425
  ijkpuntMeerpersoons := 31500
  afbouwpercentageEenpersoons := 27
  afbouwpercentageMeerpersoons := 22

/-! ## The amount for one month (art. 13 to 21) -/

/-- Whether the household has more than one person. `aantalPersonen` counts the tenant, the
partner and the medebewoners, without subtenants.

Art. 2: «a. eenpersoonshuishouden: het huishouden van een huurder die, afgezien van een eventuele
onderhuurder [...], als enige een woning bewoont; b. meerpersoonshuishouden: het huishouden van een
huurder die samen met diens partner of een of meer medebewoners een woning bewoont.» -/
@[artikel "Wet op de huurtoeslag" "2"]
def meerpersoonshuishouden (aantalPersonen : ℕ) : Bool := decide (2 ≤ aantalPersonen)

/-- The maximale huurgrens. `jongeren` is the case of lid 1 b: tenant, partner and medebewoners
are all under 21, nobody shares the home with a child or foster child, and nobody under 21 has a
handicap.

Art. 13 lid 1: «De maximale huurgrens is: a. € 932,93 per maand als: 1º. de huurder, diens partner
of een van de medebewoners 21 jaar of ouder is, dan wel de woning deelt met een kind of pleegkind
van de huurder, diens partner of een medebewoner of 2º. de huurder, diens partner of de medebewoner
jonger dan 21 jaar is, en een handicap heeft of b. € 498,20 per maand in andere gevallen dan
bedoeld onder a.» -/
@[artikel "Wet op de huurtoeslag" "13 lid 1"]
def maximaleHuurgrens (p : Parameters) (jongeren : Bool) : Euro :=
  if jongeren then p.maximaleHuurgrensJongeren else p.maximaleHuurgrens

/-- The aftoppingsgrens for a household of `aantalPersonen`.

Art. 20 lid 2: «a. € 713,02 per maand als het huishouden van de huurder, afgezien van eventuele
onderhuurders en personen die tot diens huishouden behoren, uit één of twee personen bestaat; b.
€ 764,14 per maand als het huishouden [...] uit drie of meer personen bestaat.» -/
@[artikel "Wet op de huurtoeslag" "20 lid 2"]
def aftoppingsgrens (p : Parameters) (aantalPersonen : ℕ) : Euro :=
  if aantalPersonen ≤ 2 then p.aftoppingsgrensEenOfTwee else p.aftoppingsgrensDrieOfMeer

/-- The basishuur: the part of the rent the tenant always pays.

Art. 16: «De basishuur is het gedeelte van de rekenhuur dat minimaal voor rekening van de huurder
blijft. De basishuur is het overeenkomstig artikel 17 berekende bedrag van de normhuur verhoogd met
€ 12 [...]» (€ 0 since 2023). Art. 17 lid 3: «De normhuur, bedoeld in het tweede lid, wordt
verlaagd met: a. € 1,82 als sprake is van een eenpersoonshuishouden, en b. € 3,63 als sprake is
van een meerpersoonshuishouden.» Wvebh art. 1: «De overeenkomstig artikel 16 van de Wet op de
huurtoeslag berekende basishuur wordt: [...] c. in 2026 verlaagd met € 48,15;»
In 2026: € 202,52 for one person, € 200,71 for more. -/
@[artikel "Wet op de huurtoeslag" "16, 17 lid 2 en 3; Wvebh 1"]
def basishuur (p : Parameters) (aantalPersonen : ℕ) : Euro :=
  let normhuur := p.normhuur -
    (if meerpersoonshuishouden aantalPersonen then p.verlagingMeerpersoons
     else p.verlagingEenpersoons)
  normhuur + p.verhogingBasishuur - p.verlagingBasishuur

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
The rent is first cut at the maximale huurgrens (part d), then parts a to c apply. For a young
household the limit 498,20 is below the aftoppingsgrens, so part d also takes away part b. -/
@[artikel "Wet op de huurtoeslag" "21 lid 1; Besluit op de huurtoeslag 7"]
def huurtoeslagVoorInkomen (p : Parameters) (aantalPersonen : ℕ) (jongeren : Bool)
    (rekenhuur : Euro) : Euro :=
  let huur := min rekenhuur (maximaleHuurgrens p jongeren)
  deelTussen huur (basishuur p aantalPersonen) p.kwaliteitskortingsgrens
    + pct p.percentageTotAftoppingsgrens
      * deelTussen huur p.kwaliteitskortingsgrens (aftoppingsgrens p aantalPersonen)
    + pct p.percentageBovenAftoppingsgrens
      * voorZoverMeerDan huur (aftoppingsgrens p aantalPersonen)

/-- The minimum-inkomensijkpunt for the household type (art. 17 lid 1, fixed for 2026 by the
Regeling huurtoeslaggrenzen 2026 art. 3: «a. voor een eenpersoonshuishouden: € 23.425; b. voor een
meerpersoonshuishouden: € 31.500;»). -/
@[artikel "Wet op de huurtoeslag" "17 lid 1"]
def minimumInkomensijkpunt (p : Parameters) (aantalPersonen : ℕ) : Euro :=
  if meerpersoonshuishouden aantalPersonen then p.ijkpuntMeerpersoons else p.ijkpuntEenpersoons

/-- The afbouwpercentage: 27% for one person, 22% for more (art. 21 lid 2). -/
@[artikel "Wet op de huurtoeslag" "21 lid 2"]
def afbouwpercentage (p : Parameters) (aantalPersonen : ℕ) : ℚ :=
  if meerpersoonshuishouden aantalPersonen then pct p.afbouwpercentageMeerpersoons
  else pct p.afbouwpercentageEenpersoons

/-- The monthly reduction for income.

Art. 21 lid 2: «Voor elk rekeninkomen boven het minimum-inkomensijkpunt, bedoeld in artikel 17,
wordt, per type huishouden als bedoeld in artikel 2, de overeenkomstig het eerste lid bepaalde
hoogte van de huurtoeslag, verlaagd met de uitkomst van de formule: Y x (afbouwpercentage/12) in
welke formule voorstelt: Y: het rekeninkomen verminderd met het minimum-inkomensijkpunt [...]»
`rekeninkomen` is a yearly amount; the reduction is per month. -/
@[artikel "Wet op de huurtoeslag" "21 lid 2"]
def afbouw (p : Parameters) (aantalPersonen : ℕ) (rekeninkomen : Euro) : Euro :=
  voorZoverMeerDan rekeninkomen (minimumInkomensijkpunt p aantalPersonen)
    * (afbouwpercentage p aantalPersonen / 12)

/-- The huurtoeslag for one month: the amount of art. 21 lid 1 less the reduction of lid 2.

Model choice: the result is never below nil. The Wht does not say so; the official calculator
and the nature of a tegemoetkoming do. -/
@[artikel "Wet op de huurtoeslag" "21",
  modelkeuze "niet lager dan nihil (rekenhulp Dienst Toeslagen; de wet zwijgt)"]
def huurtoeslagInMaand (p : Parameters) (aantalPersonen : ℕ) (jongeren : Bool)
    (rekenhuur rekeninkomen : Euro) : Euro :=
  verminderdTotNihil (huurtoeslagVoorInkomen p aantalPersonen jongeren rekenhuur)
    (afbouw p aantalPersonen rekeninkomen)

/-! ## The household, month by month -/

/-- The facts of the home per month (state on the first day of the month, Awir art. 5).
Default: no medebewoners, not a young household, all conditions met. -/
@[modelkeuze "feiten van de woning per maand als invoer"]
structure Woning where
  /-- The rent per month for the bare use of the home (art. 1 d, art. 5 lid 1 a); for a
  caravan with its pitch rent. -/
  rekenhuur : ℕ → Euro
  /-- The number of medebewoners in month `m` (Awir art. 2 lid 1 e), subtenants not counted. -/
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
medebewoners (art. 2 and 20 lid 2). The partner counts only if registered at the tenant's address
(art. 1a lid 3); the caller's `partnerInMaand` says so. -/
@[artikel "Wet op de huurtoeslag" "1a lid 3, 2, 20 lid 2"]
def aantalPersonen (h : Huishouden) (w : Woning) (m : ℕ) : ℕ :=
  1 + (if h.partnerInMaand m then 1 else 0) + w.aantalMedebewoners m

/-- The huurtoeslag for month `m`, nil if a condition fails that month. The rekeninkomen is the
income of tenant, partner and medebewoners in that month (art. 1 i and 7 lid 1; Awir art. 7). -/
@[artikel "Wet op de huurtoeslag" "1 onderdeel i, 7 lid 1, 21"]
def bedragInMaand (p : Parameters) (h : Huishouden) (w : Woning) (m : ℕ) : Euro :=
  if w.voorwaarden m then
    huurtoeslagInMaand p (aantalPersonen h w m) (w.jongeren m) (w.rekenhuur m)
      (inkomenMetMedebewoners h m)
  else 0

/-- The huurtoeslag awarded for the year: the twelve monthly amounts added up, rounded, nil below
€ 24, and nil for the whole year if the wealth of the tenant (with the partner) or of a
medebewoner is above the limit (Awir art. 7 lid 3 and 4, art. 14 lid 4 and 5). The amounts of
art. 13 to 21 are per month, so the year is their sum. -/
@[artikel "Wet op de huurtoeslag" "7 lid 1, 21; Awir 7 lid 3 en 4, 14 lid 4 en 5"]
def huurtoeslag (p : Parameters) (h : Huishouden) (w : Woning) : ℤ :=
  if vermogenstoets p.awir h && vermogenstoetsMedebewoners p.awir h then
    tegemoetkoming (maanden.map (bedragInMaand p h w)).sum
  else 0

/-- Short form: the award for a year in one situation (household, rent and income the same all
year, wealth within the limits). -/
@[modelkeuze "afkorting: het hele jaar dezelfde situatie"]
def huurtoeslagHeleJaar (p : Parameters) (aantalPersonen : ℕ) (jongeren : Bool)
    (rekenhuur rekeninkomen : Euro) : ℤ :=
  tegemoetkoming (12 * huurtoeslagInMaand p aantalPersonen jongeren rekenhuur rekeninkomen)

/-! ## Helpers -/

/-- The basishuur 2026 is between 200,71 and 202,52. -/
lemma basishuur_tussen (n : ℕ) : 200.71 ≤ basishuur p2026 n ∧ basishuur p2026 n ≤ 202.52 := by
  simp only [basishuur]
  split_ifs <;> norm_num [p2026]

/-- The aftoppingsgrens 2026 is 713,02 or 764,14. -/
lemma aftoppingsgrens_tussen (n : ℕ) :
    713.02 ≤ aftoppingsgrens p2026 n ∧ aftoppingsgrens p2026 n ≤ 764.14 := by
  unfold aftoppingsgrens
  split_ifs <;> norm_num [p2026]

/-- The maximale huurgrens 2026 is at most 932,93. -/
lemma maximaleHuurgrens_le (j : Bool) : maximaleHuurgrens p2026 j ≤ 932.93 := by
  unfold maximaleHuurgrens
  split_ifs <;> norm_num [p2026]

/-- Before the income test the 2026 amount is at most 537,867 a month. -/
lemma voorInkomen_le (n : ℕ) (j : Bool) (huur : Euro) :
    huurtoeslagVoorInkomen p2026 n j huur ≤ 537.867 := by
  obtain ⟨hb1, hb2⟩ := basishuur_tussen n
  obtain ⟨ha1, ha2⟩ := aftoppingsgrens_tussen n
  have hr : min huur (maximaleHuurgrens p2026 j) ≤ 932.93 :=
    (min_le_right _ _).trans (maximaleHuurgrens_le j)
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

/-- A constant month amount gives twelve times that amount for the year. -/
lemma som_constant (x : Euro) : (maanden.map fun _ => x).sum = 12 * x := by
  simp [maanden]; ring

/-- The full model, for one person alone all year in the same home whose wealth passes, is the
short form. -/
lemma huurtoeslag_alleen_heleJaar (p : Parameters) (h : Huishouden) (huur : Euro) (j : Bool)
    (hp : h.partnerInMaand = fun _ => false) (hm : h.inkomenMedebewoners = fun _ => 0)
    (hw : h.rendementsgrondslag ≤ p.awir.vermogensgrens)
    (hl : h.rendementsgrondslagMedebewoners = []) :
    huurtoeslag p h { rekenhuur := fun _ => huur, jongeren := fun _ => j }
      = huurtoeslagHeleJaar p 1 j huur h.toetsingsinkomen := by
  have hv : (vermogenstoets p.awir h && vermogenstoetsMedebewoners p.awir h) = true := by
    simp [vermogenstoets, vermogenstoetsMedebewoners, binnenVermogensgrens, partnerHeleJaar, hp,
      maanden, hw, hl]
  have hb : bedragInMaand p h { rekenhuur := fun _ => huur, jongeren := fun _ => j }
      = fun _ => huurtoeslagInMaand p 1 j huur h.toetsingsinkomen := by
    funext m
    simp [bedragInMaand, aantalPersonen, inkomenMetMedebewoners, gezamenlijkInkomen, hp, hm]
  simp only [huurtoeslag, hv, hb, som_constant, ↓reduceIte]
  rfl

/-! ## Results -/

/-- No household gets more than € 537,867 huurtoeslag a month in 2026; a household of three or
more at the maximale huurgrens with a rekeninkomen up to € 31.500 gets exactly that (art. 13, 17,
20 and 21). -/
theorem hoogste_maandbedrag (n : ℕ) (j : Bool) (huur x : Euro) :
    huurtoeslagInMaand p2026 n j huur x ≤ 537.867 ∧
      (3 ≤ n → x ≤ 31500 → huurtoeslagInMaand p2026 n false 932.93 x = 537.867) := by
  constructor
  · have h0 : 0 ≤ afbouw p2026 n x := by
      unfold afbouw afbouwpercentage voorZoverMeerDan
      split_ifs <;> norm_num [p2026, pct]
    unfold huurtoeslagInMaand verminderdTotNihil
    exact max_le (by norm_num) (by linarith [voorInkomen_le n j huur])
  · intro hn hx
    have hm : meerpersoonshuishouden n = true := by
      simp only [meerpersoonshuishouden, decide_eq_true_eq]; omega
    have ha : ¬ n ≤ 2 := by omega
    simp only [huurtoeslagInMaand, huurtoeslagVoorInkomen, afbouw, afbouwpercentage,
      minimumInkomensijkpunt, basishuur, aftoppingsgrens, maximaleHuurgrens, hm, ha, ↓reduceIte,
      Bool.false_eq_true, deelTussen, voorZoverMeerDan, verminderdTotNihil]
    have h0 : max 0 (x - p2026.ijkpuntMeerpersoons) = 0 :=
      max_eq_left (by simp only [p2026]; linarith)
    rw [h0]
    norm_num [p2026, pct]

/-- From a rekeninkomen of € 60.838,20 no household gets huurtoeslag (art. 21 lid 2). -/
theorem geen_huurtoeslag_vanaf (n : ℕ) (j : Bool) (huur : Euro) {x : Euro} (hx : 60838.20 ≤ x) :
    huurtoeslagInMaand p2026 n j huur x = 0 := by
  have hv := voorInkomen_le n j huur
  have hd : 537.867 ≤ afbouw p2026 n x := by
    unfold afbouw afbouwpercentage minimumInkomensijkpunt voorZoverMeerDan
    split_ifs <;> norm_num [p2026, pct] at * <;>
      rw [max_eq_right (by linarith)] <;> linarith
  unfold huurtoeslagInMaand verminderdTotNihil
  exact max_eq_left (by linarith)

/-- Above the minimum-inkomensijkpunt every extra euro of income costs 27 cents a year (one
person) or 22 cents (more persons), as long as some huurtoeslag is left: twelve months of
`afbouwpercentage / 12` (art. 21 lid 2). -/
theorem afbouw_per_euro (n : ℕ) (j : Bool) (huur : Euro) {x y : Euro}
    (hx : minimumInkomensijkpunt p2026 n ≤ x) (hxy : x ≤ y)
    (hy : 0 < huurtoeslagInMaand p2026 n j huur y) :
    12 * (huurtoeslagInMaand p2026 n j huur x - huurtoeslagInMaand p2026 n j huur y)
      = afbouwpercentage p2026 n * (y - x) := by
  have ht : 0 ≤ afbouwpercentage p2026 n := by
    unfold afbouwpercentage; split_ifs <;> norm_num [p2026, pct]
  unfold huurtoeslagInMaand verminderdTotNihil afbouw voorZoverMeerDan at *
  generalize huurtoeslagVoorInkomen p2026 n j huur = v at hy ⊢
  generalize minimumInkomensijkpunt p2026 n = d at hx hy ⊢
  generalize afbouwpercentage p2026 n = t at ht hy ⊢
  rw [max_eq_right (by linarith : 0 ≤ x - d), max_eq_right (by linarith : 0 ≤ y - d)] at *
  have hy' : 0 < v - (y - d) * (t / 12) := by
    by_contra hc; rw [max_eq_left (by linarith)] at hy; exact lt_irrefl 0 hy
  have hx' : 0 ≤ v - (x - d) * (t / 12) := by nlinarith
  rw [max_eq_right hx', max_eq_right hy'.le]
  ring

/-- More income never gives more huurtoeslag (art. 21 lid 2). -/
theorem daalt_met_inkomen (n : ℕ) (j : Bool) (huur : Euro) {x y : Euro} (hxy : x ≤ y) :
    huurtoeslagInMaand p2026 n j huur y ≤ huurtoeslagInMaand p2026 n j huur x := by
  have ht : 0 ≤ afbouwpercentage p2026 n / 12 := by
    unfold afbouwpercentage; split_ifs <;> norm_num [p2026, pct]
  have hm : max 0 (x - minimumInkomensijkpunt p2026 n)
      ≤ max 0 (y - minimumInkomensijkpunt p2026 n) := max_le_max le_rfl (by linarith)
  unfold huurtoeslagInMaand verminderdTotNihil afbouw voorZoverMeerDan
  exact max_le_max le_rfl (by nlinarith)

/-- Rent above the maximale huurgrens adds nothing: the tenant pays every euro above it in full
(art. 21 lid 1 d). -/
theorem boven_maximale_huurgrens (p : Parameters) (n : ℕ) (j : Bool) {huur x : Euro}
    (hh : maximaleHuurgrens p j ≤ huur) :
    huurtoeslagInMaand p n j huur x = huurtoeslagInMaand p n j (maximaleHuurgrens p j) x := by
  simp only [huurtoeslagInMaand, huurtoeslagVoorInkomen, min_eq_right hh, min_self]

/-- At the maximale huurgrens, the last rekeninkomen that still gives huurtoeslag is € 46.594
for one person, € 60.034 for two and € 60.731 for three or more; one euro more and the € 24
minimum takes it all (art. 21; Awir art. 14 lid 4 and 5). -/
theorem eindinkomen_hoogste_huur {x : Euro} :
    (x ≤ 46594 → 24 ≤ huurtoeslagHeleJaar p2026 1 false 932.93 x) ∧
      (46595 ≤ x → huurtoeslagHeleJaar p2026 1 false 932.93 x = 0) ∧
      (x ≤ 60034 → 24 ≤ huurtoeslagHeleJaar p2026 2 false 932.93 x) ∧
      (60035 ≤ x → huurtoeslagHeleJaar p2026 2 false 932.93 x = 0) ∧
      (x ≤ 60731 → 24 ≤ huurtoeslagHeleJaar p2026 3 false 932.93 x) ∧
      (60732 ≤ x → huurtoeslagHeleJaar p2026 3 false 932.93 x = 0) := by
  have mono : ∀ (n : ℕ) {a b : Euro}, a ≤ b →
      huurtoeslagHeleJaar p2026 n false 932.93 b ≤ huurtoeslagHeleJaar p2026 n false 932.93 a :=
    fun n a b hab => tegemoetkoming_monotoon (by linarith [daalt_met_inkomen n false 932.93 hab])
  have nonneg : ∀ (n : ℕ) (a : Euro), 0 ≤ huurtoeslagHeleJaar p2026 n false 932.93 a := by
    intro n a
    rcases tegemoetkoming_nul_of_minstens_24
      (12 * huurtoeslagInMaand p2026 n false 932.93 a) with h | h
    · exact h.symm ▸ le_rfl
    · exact le_trans (by norm_num) h
  have e1 : huurtoeslagHeleJaar p2026 1 false 932.93 46594 = 24 := by decide +kernel
  have e2 : huurtoeslagHeleJaar p2026 1 false 932.93 46595 = 0 := by decide +kernel
  have e3 : huurtoeslagHeleJaar p2026 2 false 932.93 60034 = 24 := by decide +kernel
  have e4 : huurtoeslagHeleJaar p2026 2 false 932.93 60035 = 0 := by decide +kernel
  have e5 : huurtoeslagHeleJaar p2026 3 false 932.93 60731 = 24 := by decide +kernel
  have e6 : huurtoeslagHeleJaar p2026 3 false 932.93 60732 = 0 := by decide +kernel
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := mono 1 h; omega
  · have := mono 1 h; have := nonneg 1 x; omega
  · have := mono 2 h; omega
  · have := mono 2 h; have := nonneg 2 x; omega
  · have := mono 3 h; omega
  · have := mono 3 h; have := nonneg 3 x; omega

/-- One euro of wealth can cost the whole year: alone at the maximale huurgrens with a low income,
wealth of € 38.479 on 1 January gives € 6.279, and € 38.480 gives nothing (Awir art. 7 lid 3). -/
theorem vermogensgrens_kost_alles :
    huurtoeslag p2026 { toetsingsinkomen := 20000, rendementsgrondslag := 38479 }
        { rekenhuur := fun _ => 932.93 } = 6279 ∧
      huurtoeslag p2026 { toetsingsinkomen := 20000, rendementsgrondslag := 38480 }
        { rekenhuur := fun _ => 932.93 } = 0 := by
  decide +kernel

end NlTax.Toeslagen.Huurtoeslag
