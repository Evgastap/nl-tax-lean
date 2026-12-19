import NlTax.Toeslagen.Huurtoeslag
import NlTax.Toeslagen.Kinderopvangtoeslag

/-!
# Huurtoeslag and kinderopvangtoeslag 2026: official examples, checked by the Lean kernel

The notes `(working notes, not published)` (section 9) and `kinderopvangtoeslag.md`
(section 7) hold the full quotes. Each test runs the full model (months, rounding, € 24 minimum,
wealth test) unless it says otherwise. The brochures print the month amount rounded down to whole
euros: that is the practice for the advance, not law. The law awards the year amount, rounded
once (Awir art. 14 lid 4), so each test checks the exact month, the brochure's rounded month and
the year award.

## Sources
* [HB] Dienst Toeslagen, "Berekening huurtoeslag 2026" (TG 083 - 1Z62FD)
* [RO] rijksoverheid.nl, "Werking en berekening huurtoeslag"
* [BV] belastingdienst.nl, "Maximaal vermogen huurtoeslag" and "Wie telt als medebewoner?"
* [KB] Dienst Toeslagen, "Berekening kinderopvangtoeslag 2026" (TG 080 - 1Z61FD, January 2026)
* [NvT] Stb. 2026, 391, nota van toelichting, table 3 (indicative amounts 2026)
* [H22] Handboek Toeslagen, hoofdstuk 22 Kinderopvangtoeslag

## Not reproduced, with the reason
* [H22] € 8.550 (90% of € 9.500 paid of € 10.000 billed): 90% is not a 2026 rate, and only paid
  costs are an input of the model (Wko art. 1.5 lid 1).
* belastingdienst.nl, "Mijn kind woont thuis en verdient geld", voorbeeld 2: it uses the 2027
  exemption of € 6.380. The same rule with the 2026 amount is checked as own arithmetic.
* [BV] wealth examples: the page uses the 2027 limits; the outcomes are the same with the 2026
  limits, which are checked.
-/

namespace NlTax.Toeslagen.Tests2

/-! ## Huurtoeslag -/

section Huurtoeslag

open Huurtoeslag

/-- A tenant alone all year, with income `x` and wealth `w`. -/
@[modelkeuze "testhuishouden: huurder alleen"]
def huurderAlleen (x : Euro) (w : Euro := 0) : Awir.Huishouden :=
  { toetsingsinkomen := x, rendementsgrondslag := w }

/-- A home with the same rent and the same medebewoners all year. -/
@[modelkeuze "testwoning: vaste huur"]
def woning (huur : Euro) (medebewoners : ℕ := 0) (jongeren : Bool := false) : Woning :=
  { rekenhuur := fun _ => huur, aantalMedebewoners := fun _ => medebewoners,
    jongeren := fun _ => jongeren }

/-- [HB] voorbeeld 1: Sem, 20, alone, income € 22.000, rent € 600. Young household, so the
limit is € 498,20 and only part A counts: 498,20 − 202,52. «Totaal per maand € 295,68 (na
afronding € 295)». Year: 12 × 295,68 = 3.548,16, award 3.548. -/
theorem hb1_sem :
    bedragInMaand p2026 (huurderAlleen 22000) (woning 600 0 true) 1 = 295.68 ∧
      heleEuroOmlaag (bedragInMaand p2026 (huurderAlleen 22000) (woning 600 0 true) 1) = 295 ∧
      huurtoeslag p2026 (huurderAlleen 22000) (woning 600 0 true) = 3548 := by
  decide +kernel

/-- [HB] voorbeeld 2: Demi (30, € 26.000) and Sophie (27, € 8.000) with a child of 2, rent
€ 1.200. Three persons: A 297,49, B 172,861, C 67,516, reduction 45,8333. «Totaal per maand
€ 492,03 (na afronding € 492)». Exact 492,03366...; year 5.904,404, award 5.904. -/
theorem hb2_demi_en_sophie :
    let h : Awir.Huishouden :=
      { toetsingsinkomen := 26000, toetsingsinkomenPartner := 8000,
        partnerInMaand := fun _ => true }
    bedragInMaand p2026 h (woning 1200 1) 1 = 1476101 / 3000 ∧
      heleEuroOmlaag (bedragInMaand p2026 h (woning 1200 1) 1) = 492 ∧
      huurtoeslag p2026 h (woning 1200 1) = 5904 := by
  decide +kernel

/-- [HB] voorbeeld 3: Marina, 69, alone, income € 29.000, rent € 710. A 295,68, B 137,67,
reduction 125,4375. «Totaal per maand € 307,91 (na afronding € 307)». Exact 307,9125; year
3.694,95, award 3.695. Nothing special for the AOW age. -/
theorem hb3_marina :
    bedragInMaand p2026 (huurderAlleen 29000) (woning 710) 1 = 307.9125 ∧
      heleEuroOmlaag (bedragInMaand p2026 (huurderAlleen 29000) (woning 710) 1) = 307 ∧
      huurtoeslag p2026 (huurderAlleen 29000) (woning 710) = 3695 := by
  decide +kernel

-- [RO]: «De basishuur is € 202,52 voor eenpersoonshuishoudens en € 200,71 voor huishoudens van
-- twee personen of meer.»
example : basishuur p2026 1 = 202.52 ∧ basishuur p2026 2 = 200.71 ∧ basishuur p2026 4 = 200.71 := by
  decide +kernel

-- [BV] "Wie telt als medebewoner?": «Uw medebewoner staat vanaf 4 mei op uw adres ingeschreven.
-- Wij tellen deze persoon dan vanaf 1 juni mee voor de huurtoeslag.» Likewise 1 July from 1 July
-- (Awir art. 5).
example : Awir.ingangsmaand 5 4 = 6 ∧ Awir.ingangsmaand 7 1 = 7 := by decide

-- [BV] "Maximaal vermogen huurtoeslag", with the 2026 limits (38.479 and 76.958):
-- 35.000 with a partner who has 20.000: a right; tenant 10.000 with his mother (45.000) living in:
-- no right; tenant 10.000 with a child of 27 (40.000): no right; tenant 30.000 with a child of 17
-- (10.000, counted with the parent): no right.
example :
    Awir.vermogenstoets p2026.awir
        { toetsingsinkomen := 0, partnerInMaand := fun _ => true, rendementsgrondslag := 35000,
          rendementsgrondslagPartner := 20000 } = true ∧
      Awir.vermogenstoetsMedebewoners p2026.awir
        { toetsingsinkomen := 0, rendementsgrondslagMedebewoners := [45000] } = false ∧
      Awir.vermogenstoetsMedebewoners p2026.awir
        { toetsingsinkomen := 0, rendementsgrondslagMedebewoners := [40000] } = false ∧
      Awir.vermogenstoets p2026.awir (huurderAlleen 0 (30000 + 10000)) = false := by
  decide +kernel

-- Own arithmetic (huurtoeslag.md, section 5): a child under 23 earning 12.000 counts for
-- 12.000 − 6.218 = 5.782 (Awir art. 7 lid 6). The official page shows 12.000 − 6.380 with the
-- 2027 amount.
example : Awir.inkomenMedebewoner Awir.p2026 true 12000 = 5782 := by decide +kernel

-- Own arithmetic (huurtoeslag.md, T8): alone, rent 700, income 15.000, turns 21 on 1 July, so
-- the high limit counts from July (Awir art. 5). 6 × 295,68 + 6 × 426,85 = 4.335,18, award 4.335.
example :
    let w : Woning := { rekenhuur := fun _ => 700,
                        jongeren := fun m => !Awir.vanafMaand (Awir.ingangsmaand 7 1) m }
    (Awir.maanden.map (bedragInMaand p2026 (huurderAlleen 15000) w)).sum = 4335.18 ∧
      huurtoeslag p2026 (huurderAlleen 15000) w = 4335 := by
  decide +kernel

end Huurtoeslag

/-! ## Kinderopvangtoeslag -/

section Kinderopvangtoeslag

open Kinderopvangtoeslag

/-- Two parents, partners all year, with incomes `x` and `y`. -/
@[modelkeuze "testhuishouden: twee ouders"]
def ouders (x y : Euro) : Awir.Huishouden :=
  { toetsingsinkomen := x, toetsingsinkomenPartner := y, partnerInMaand := fun _ => true }

/-- A child with the same care every month. -/
@[modelkeuze "testkind: elke maand dezelfde opvang"]
def kind (soort : Opvangsoort) (uren : ℚ) (prijs : Euro) : Kind :=
  ⟨fun _ => ⟨soort, uren, prijs⟩⟩

/-- [KB] voorbeeld 1: parents with € 40.000 and € 20.000; one child, 122 hours of dagopvang at
€ 10,50. Costs € 1.281, 93,9%. «€ 1.202,86 per maand (afgerond naar beneden € 1.202)».
Exact 1.202,859; year 14.434,308, award 14.434. -/
theorem kb1_een_kind :
    bedragInMaand p2026 (ouders 40000 20000) { kinderen := [kind .dagopvang 122 10.50] } 1
        = 1202.859 ∧
      heleEuroOmlaag (bedragInMaand p2026 (ouders 40000 20000)
        { kinderen := [kind .dagopvang 122 10.50] } 1) = 1202 ∧
      kinderopvangtoeslag p2026 (ouders 40000 20000)
        { kinderen := [kind .dagopvang 122 10.50] } = 14434 := by
  decide +kernel

/-- [KB] voorbeeld 2: parents with € 100.000 and € 20.000. Child A: 87 hours of dagopvang at
€ 12,45 (capped to 11,23); child B: 65 hours of buitenschoolse opvang at € 10,10 (capped to 9,98).
A has more hours, so A is the first child at 60,6%; B gets 87,9%. «€ 1.162,28 (na afronding
€ 1.162)». Exact 592,06806 + 570,2073 = 1.162,27536; year 13.947,30, award 13.947. -/
theorem kb2_twee_kinderen :
    let g : Gezin :=
      { kinderen := [kind .dagopvang 87 12.45, kind .buitenschoolseOpvang 65 10.10] }
    bedragInMaand p2026 (ouders 100000 20000) g 1 = 1162.27536 ∧
      heleEuroOmlaag (bedragInMaand p2026 (ouders 100000 20000) g 1) = 1162 ∧
      kinderopvangtoeslag p2026 (ouders 100000 20000) g = 13947 := by
  decide +kernel

/-- [KB] voorbeeld 3: single parent with € 40.000; 240 hours with a gastouder at € 8,25, of
which 230 count. 96% of € 1.897,50. «€ 1.821,60 per maand (naar beneden afgerond € 1.821)».
Year 21.859,20, award 21.859. -/
theorem kb3_gastouder_230_uren :
    bedragInMaand p2026 { toetsingsinkomen := 40000 }
        { kinderen := [kind .gastouderopvang 240 8.25] } 1 = 1821.60 ∧
      heleEuroOmlaag (bedragInMaand p2026 { toetsingsinkomen := 40000 }
        { kinderen := [kind .gastouderopvang 240 8.25] } 1) = 1821 ∧
      kinderopvangtoeslag p2026 { toetsingsinkomen := 40000 }
        { kinderen := [kind .gastouderopvang 240 8.25] } = 21859 := by
  decide +kernel

/-- [KB] voorbeeld 4: parents with € 35.000 and € 15.000; 108 hours with a gastouder at € 9,52
(capped to 8,49). 96% of € 916,92. «€ 880,24 per maand (na afronding € 880)». Year 10.562,92,
award 10.563. Step 4 of the brochure prints «€ 35.000» as the joint income but uses € 50.000;
both give 96%. -/
theorem kb4_gastouder_boven_maximumprijs :
    bedragInMaand p2026 (ouders 35000 15000) { kinderen := [kind .gastouderopvang 108 9.52] } 1
        = 880.2432 ∧
      heleEuroOmlaag (bedragInMaand p2026 (ouders 35000 15000)
        { kinderen := [kind .gastouderopvang 108 9.52] } 1) = 880 ∧
      kinderopvangtoeslag p2026 (ouders 35000 15000)
        { kinderen := [kind .gastouderopvang 108 9.52] } = 10563 := by
  decide +kernel

/-- [NvT] table 3: two children, each two days a week in dagopvang at the median price € 11,53
(capped to 11,23). Column 2026: «KOT per jaar» € 24.666 (low and 1 × modal income), € 21.609
(2 × modal) and € 16.509 (€ 152.000); «Eigen bijdrage per jaar» € 1.714, € 4.772 and € 9.872.
The hours are not printed: 1.144 a
year per child (2 × 11 hours × 52 weeks) is the only whole number from 1.000 to 1.299 that gives
all figures. 2 × modal is not printed either; row 32 (€ 92.292 to € 96.091) is the only row with
the right rates, and € 94.000 lies in it. -/
theorem nvt_indicatieve_bedragen :
    let g : Gezin := { kinderen := [kind .dagopvang (1144 / 12) 11.53,
                                     kind .dagopvang (1144 / 12) 11.53] }
    kinderopvangtoeslag p2026 { toetsingsinkomen := 40000 } g = 24666 ∧
      kinderopvangtoeslag p2026 { toetsingsinkomen := 94000 } g = 21609 ∧
      kinderopvangtoeslag p2026 { toetsingsinkomen := 152000 } g = 16509 ∧
      heleEuroRekenkundig (11.53 * 2288 - somMaandbedragen p2026 { toetsingsinkomen := 40000 } g)
        = 1714 ∧
      heleEuroRekenkundig (11.53 * 2288 - somMaandbedragen p2026 { toetsingsinkomen := 94000 } g)
        = 4772 ∧
      heleEuroRekenkundig (11.53 * 2288 - somMaandbedragen p2026 { toetsingsinkomen := 152000 } g)
        = 9872 := by
  decide +kernel

/-- [H22] par. 1.8.2: a child in care 200 hours a month, but 240 in April, September and
November: «dan 2.490 uren (9 x 200 + 3 x 230)». -/
theorem h22_maandmaximum :
    let k : Kind := ⟨fun m => ⟨.dagopvang, if m = 4 ∨ m = 9 ∨ m = 11 then 240 else 200, 10⟩⟩
    (Awir.maanden.map (urenDieTellen p2026 (jaarmaximumUren p2026 { kinderen := [k] }) k)).sum
      = 2490 := by
  decide +kernel

/-- [H22] par. 1.8.3.3, «Jaarrecht»: a single parent works in March and April, keeps the right
three more months, and studies from September to December; the child is in care 150 hours every
month. «De aanvrager bouwt 2.070 uren (9 x 230) op», so all 1.800 hours of the year count, also
those in the months without work. -/
theorem h22_jaarrecht :
    let k : Kind := ⟨fun _ => ⟨.dagopvang, 150, 10⟩⟩
    let g : Gezin := { kinderen := [k], maandenAanvrager := 9 }
    jaarmaximumUren p2026 g = 2070 ∧
      (Awir.maanden.map (urenDieTellen p2026 (jaarmaximumUren p2026 g) k)).sum = 1800 := by
  decide +kernel

-- Own arithmetic: with 3 months of work and 230 hours every month the year maximum of 690 hours
-- is used up in January to March (the model's choice of order; the law is silent).
example :
    let k : Kind := ⟨fun _ => ⟨.dagopvang, 230, 10⟩⟩
    let g : Gezin := { kinderen := [k], maandenAanvrager := 3 }
    Awir.maanden.map (urenDieTellen p2026 (jaarmaximumUren p2026 g) k)
      = [230, 230, 230, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

-- Bijlage I at a band edge: € 56.412 is the last income at 96% and 96%; € 56.413 gives 95,5% and
-- 95,6%. An income with cents stays in the band of its whole euros.
example :
    percentageEersteKind p2026 56412 = 96 ∧ percentageVolgendKind p2026 56412.99 = 96 ∧
      percentageEersteKind p2026 56413 = 95.5 ∧ percentageVolgendKind p2026 56413 = 95.6 ∧
      percentageEersteKind p2026 1000000 = 36.5 ∧ percentageVolgendKind p2026 1000000 = 68.2 := by
  decide +kernel

end Kinderopvangtoeslag

end NlTax.Toeslagen.Tests2
