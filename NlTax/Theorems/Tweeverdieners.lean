import NlTax.Samenwonen
import NlTax.Theorems.Toeslagen
import NlTax.Theorems.Loon2027

/-!
# One wage or two, and what a second earner keeps

A couple that already lives together. The first question is how much the split of one joint wage
matters. The second is what is left when the partner without a job, or with a small one, starts to
work more. The household model is `NlTax.Toeslagen`.

In this file
* The toeslagen look at the joint wage only, so the split changes nothing but the income tax. With
  € 50.000 together, two wages of € 25.000 leave € 9.290,19 more than one wage in 2026, and
  € 10.074,67 more with two young children.
* For every joint wage in 2026: two equal wages never leave less than one, and at most € 17.394,33
  more (€ 20.426,33 with young children).
* The second earner next to a wage of € 30.000, with two young children and a rent of € 750: what
  the household keeps of each extra euro, and of the first € 10.000 and € 20.000.
* One more working day next to a wage of € 48.000, with two children in a day nursery: what is left
  after the nursery is paid, and why the last half of the fifth day costs money if half days are
  billed.

Who this is about
* The two are partners for the toeslagen and for the income tax: married, or partners on another
  ground (`NlTax.Toeslagen.Partnerbegrip`). A registered partnership counts as a marriage. In 2026 a
  parent with a child under 18 and exactly one other adult at the address are partners for both,
  married or not, a few exceptions aside. In 2027 that ground is gone for the toeslagen (Stb. 2026,
  326) and stays for the income tax, so the 2027 amounts here are not theirs. Two unmarried adults
  without children, and without a notarial contract, a pension or a home of their own together, who
  were not partners the year before, are partners for neither, in both years.
* The households are made up. Everything lasts the whole year, wages are the only income, there is
  no own home, there are no savings, and all children are under 12. There is no paid childcare
  except in the last part.

Numbers that come back in the statements
* 28843464/217, about € 132.919,19: the arbeidskorting of the one earner reaches nil.
* 146318788/6865, about € 21.313,73: with this wage next to € 30.000 the zorgtoeslag reaches nil.
* 293196/11, about € 26.654,18: with this wage next to € 30.000 and two children, the huurtoeslag
  for a rent of € 750 reaches nil.

The SZW budget for 2027 (Kamerstukken II, 37 020 XV, nr. 2, table 137) has an official figure for a
partner who starts to work three days a week, when both earn the minimum wage: 46% of the new wage
is lost in 2026. That counts childcare and lost relief from local taxes, and the rent and the hours
of care are not given. So it is not a test of this model.

Left out: what `NlTax.Toeslagen` leaves out. That includes the older partner without income who
still gets the algemene heffingskorting paid out (Wet IB art. 8.9, born before 1963). Open legal
questions: none of its own.
-/

namespace NlTax.Theorems.Tweeverdieners

open NlTax NlTax.Inkomstenbelasting NlTax.Toeslagen NlTax.Theorems.MarginaleDruk

local notation "T" => Box1.belastingWerkEnWoning Box1.tarief2026
local notation "AHK" => Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026
local notation "AK" => Heffingskortingen.arbeidskorting Heffingskortingen.p2026
local notation "IACK" =>
  Heffingskortingen.inkomensafhankelijkeCombinatiekorting Heffingskortingen.p2026
/-- What an employee with only a wage owes in 2026, without the IACK. -/
local notation:max "V" w:max => verschuldigd jaar2026 (werknemer w)

/-! ## The households -/

/-- A couple with `kinderen` children under 12 and a rent of `huur` a month (0 for no rent). The
partner earns `loonPartner`. The other wage is the variable of the functions of
`NlTax.Toeslagen`. It is the household of `NlTax.Samenwonen.huishoudenSamen`, with a short name for
the statements below. -/
@[modelkeuze "voorbeeldhuishouden: paar met kinderen jonger dan 12 en een huur"]
def paar (kinderen : ℕ) (huur loonPartner : Euro) : Werknemershuishouden :=
  { partner := some loonPartner, kinderen := kinderen, huur := huur }

/-- The wage in 2026 for one working day a week all year: eight hours a day at the minimum wage of
21 years and older, with 8% holiday pay, € 6.671,81.

Wml art. 8 lid 1 a, as indexed: «Het minimumuurloon bedraagt per 1 januari 2026 bruto € 14,71 per
uur» (Stcrt. 2025, 34131) and «Het minimumuurloon bedraagt per 1 juli 2026 bruto € 14,99 per uur»
(Stcrt. 2026, 16505). Art. 15 lid 1: «een vakantiebijslag ten minste tot een bedrag van 8% van zijn
ten laste van de werkgever komende loon». Model choice: 26 weeks at each hourly wage, and the
holiday pay of the year itself. -/
@[artikel "Wml" "8 lid 1 onderdeel a, 15 lid 1",
  modelkeuze "acht uur per werkdag, 26 weken tegen elk uurloon van 2026"]
def loonPerWerkdag : Euro := 1.08 * (26 * 8 * 14.71 + 26 * 8 * 14.99)

/-- The hours of care a month for one child that goes to the nursery `dagen` days a week: 11 hours a
day, 52 weeks a year.
Model choice: «De helft van de organisaties was daarbij 11 uur per dag geopend.» (Kamerstukken II,
36 911, nr. 6), and the parents pay for all 11 hours of a day, and for 5,5 hours of half a day. -/
@[modelkeuze "11 uur per dag, 52 weken, gelijk verdeeld over twaalf maanden"]
def opvangurenPerMaand (dagen : ℚ) : ℚ := dagen * 11 * 52 / 12

/-- A child in a day nursery `dagen` days a week, at the average price paid in 2026.
Model choice: «De gemiddelde prijzen van dagopvang (€ 11,62), [...]» (SZW, Tweede kwartaalrapportage
kinderopvang 2026). That is 39 cents above the highest price that counts for the toeslag. -/
@[modelkeuze "dagopvang tegen de gemiddelde prijs van 2026, € 11,62"]
def kindInOpvang (dagen : ℚ) : Kinderopvangtoeslag.KindInOpvang :=
  ⟨fun _ => ⟨.dagopvang, opvangurenPerMaand dagen, 11.62⟩⟩

/-- A couple without rent, with two children in a day nursery `dagen` days a week. The partner earns
€ 48.000, the bruto modaal inkomen of 2026 (CPB, Macro Economische Verkenning 2027), and pays no
pension contribution. -/
@[modelkeuze "voorbeeldhuishouden: partner op modaal loon, twee kinderen in de dagopvang"]
def paarMetOpvangdagen (dagen : ℚ) : Werknemershuishouden :=
  { partner := some 48000, kinderen := 2, opvang := [kindInOpvang dagen, kindInOpvang dagen] }

/-- What this couple has to spend after the nursery is paid, when the second earner works `dagen`
days a week at the minimum wage and the children go to the nursery on those days. -/
@[modelkeuze "besteedbaar inkomen min de rekening van de kinderopvang"]
def overNaOpvang (dagen : ℚ) (r : Jaarregels := regels2026) : Euro :=
  besteedbaar (paarMetOpvangdagen dagen) (dagen * loonPerWerkdag) r
    - 2 * (12 * opvangurenPerMaand dagen * 11.62)

/-- The rules of 2026 with room for 300 hours of care a month instead of 230 (Besluit
kinderopvangtoeslag art. 8a), to see what that limit does. Not the law of any year. -/
@[modelkeuze "gedachte-experiment: 2026 met 300 in plaats van 230 uur per maand"]
def zonderUrenmaximum : Jaarregels :=
  { regels2026 with
    kinderopvangtoeslag := { Kinderopvangtoeslag.p2026 with urenPerMaand := 300 } }

/-! ## Helpers: the toeslagen of the couple -/

/-- The toeslagen of 2026 written with the joint wage `a + b` only. -/
lemma toeslagen_2026 (n : ℕ) (R a b : Euro) :
    toeslagen (paar n R b) a
      = Awir.tegemoetkoming (Zorgtoeslag.zorgtoeslagJaarbedrag Zorgtoeslag.p2026 true true (a + b))
        + Awir.tegemoetkoming (KindgebondenBudget.kindgebondenBudgetJaarbedrag
            KindgebondenBudget.p2026 true n 0 0 (a + b))
        + Awir.tegemoetkoming (12 * Huurtoeslag.huurtoeslagInMaand Huurtoeslag.p2026
            (aantalPersonen (paar n R 0)) false R (a + b))
        + Awir.tegemoetkoming 0 := by
  have hs : (paar n R b).spaargeld = 0 := rfl
  obtain ⟨t1, t2, t3⟩ := Toeslagen.vermogenstoetsen _ hs a
  have hti : toetsingsinkomen (paar n R b) a = a + b := Toeslagen.toetsingsinkomen_is_loon _ hs a
  rw [toeslagen, zorgtoeslagVoorAfronding, kindgebondenBudgetVoorAfronding,
    huurtoeslagVoorAfronding, NlTax.Samenwonen.kinderopvangtoeslag_nihil (paar n R b) rfl,
    t1, t2, t3, hti]
  simp only [↓reduceIte]
  rfl

/-- The same for 2027. -/
lemma toeslagen_2027 (n : ℕ) (R a b : Euro) :
    toeslagen (paar n R b) a regels2027
      = Awir.tegemoetkoming (Zorgtoeslag.zorgtoeslagJaarbedrag Zorgtoeslag.p2027 true true (a + b))
        + Awir.tegemoetkoming (KindgebondenBudget.kindgebondenBudgetJaarbedrag
            KindgebondenBudget.p2027 true n 0 0 (a + b))
        + Awir.tegemoetkoming (12 * Huurtoeslag.huurtoeslagInMaand Huurtoeslag.p2027
            (aantalPersonen (paar n R 0)) false R (a + b))
        + Awir.tegemoetkoming 0 := by
  have hs : (paar n R b).spaargeld = 0 := rfl
  obtain ⟨t1, t2, t3⟩ := Loon2027.vermogenstoetsen _ hs a
  have hti : toetsingsinkomen (paar n R b) a regels2027 = a + b :=
    Loon2027.toetsingsinkomen_loon _ hs a
  rw [toeslagen, zorgtoeslagVoorAfronding, kindgebondenBudgetVoorAfronding,
    huurtoeslagVoorAfronding, NlTax.Samenwonen.kinderopvangtoeslag_nihil (paar n R b) rfl,
    t1, t2, t3, hti]
  simp only [↓reduceIte]
  rfl

/-! ## Helpers: the income tax of the couple in 2026 -/

/-- The rent does not change the income tax. -/
lemma belasting_huur (r : Jaarregels) (n : ℕ) (R a b : Euro) :
    belasting (paar n R b) a r = belasting (paar n 0 b) a r := rfl

/-- The tax of both, with the IACK for the one who earns least (Wet IB art. 8.14a lid 1 c and 3).
It is `NlTax.Theorems.Samenwonen.belasting_partners` for 2026, with the returns written out. -/
lemma belasting_paar (n : ℕ) (R a b : Euro) :
    belasting (paar n R b) a
      = verschuldigd jaar2026
          { overigInkomenWerkEnWoning := a, arbeidsinkomen := a,
            iackRecht := decide (0 < n) && decide (a < b) }
        + verschuldigd jaar2026
          { overigInkomenWerkEnWoning := b, arbeidsinkomen := b,
            iackRecht := decide (0 < n) && decide (b ≤ a) } := by
  rw [belasting, Toeslagen.aangifte_eq _ rfl, Toeslagen.aangiftePartner_eq _ rfl]
  rfl

/-- Without a wage nothing is due. -/
lemma belasting_zonder_loon (b : Bool) :
    verschuldigd jaar2026 { overigInkomenWerkEnWoning := 0, arbeidsinkomen := 0, iackRecht := b }
      = 0 := by
  cases b <;> decide +kernel

/-- With one wage `w` the couple owes what an employee without the IACK owes: the model marks the
partner without a wage for the IACK, but without arbeidsinkomen the credit is nil (Wet IB art. 8.14a
lid 1 a). -/
lemma belasting_een_loon (n : ℕ) (R : Euro) {w : Euro} (h0 : 0 ≤ w) :
    belasting (paar n R w) 0 = V w := by
  rw [belasting_paar, belasting_zonder_loon, zero_add]
  rcases h0.eq_or_lt with rfl | h
  · rw [belasting_zonder_loon]
    exact (employee_due_nil_upto_11357 (by norm_num)).symm
  · rw [decide_eq_false (by linarith : ¬ w ≤ 0), Bool.and_false]
    rfl

/-- The IACK lowers what an employee owes by at most € 3.032. -/
lemma belasting_met_iack (w : Euro) :
    verschuldigd jaar2026 (Toeslagen.werknemerMetIack w) ≤ V w ∧
      V w - 3032 ≤ verschuldigd jaar2026 (Toeslagen.werknemerMetIack w) := by
  have hi : 0 ≤ IACK w true ∧ IACK w true ≤ 3032 := by
    simp only [Heffingskortingen.inkomensafhankelijkeCombinatiekorting, voorZoverMeerDan,
      Heffingskortingen.p2026, ↓reduceIte]
    exact ⟨le_min (mul_nonneg (by norm_num [pct]) (le_max_left _ _)) (by norm_num),
      min_le_right _ _⟩
  rw [Toeslagen.werknemerMetIack, Toeslagen.verschuldigd_loon, due_employee]
  generalize IACK w true = i at hi ⊢
  generalize T w + pct 27.65 * min (max 0 w) 38883 = heffing
  generalize AHK w + AK w = kortingen
  obtain ⟨h1, h2⟩ := hi
  have hl := le_max_left 0 (heffing - (kortingen + i))
  have hr := le_max_right 0 (heffing - (kortingen + i))
  exact ⟨max_le_max le_rfl (by linarith),
    sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))⟩

/-- With two wages the couple owes what two employees without the IACK owe, less at most € 3.032 of
IACK if there are children. -/
lemma belasting_twee_lonen (n : ℕ) (R a b : Euro) :
    belasting (paar n R b) a ≤ V a + V b ∧
      V a + V b ≤ belasting (paar n R b) a + if n = 0 then 0 else 3032 := by
  rw [belasting_paar]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · change V a + V b ≤ V a + V b ∧ V a + V b ≤ V a + V b + 0
    constructor <;> linarith
  rw [ite_eq_right hn.ne', decide_eq_true hn, Bool.true_and, Bool.true_and]
  rcases lt_or_ge a b with h | h
  · rw [decide_eq_true h, decide_eq_false (not_le.mpr h)]
    obtain ⟨h1, h2⟩ := belasting_met_iack a
    change verschuldigd jaar2026 (Toeslagen.werknemerMetIack a) + V b ≤ V a + V b ∧
      V a + V b ≤ verschuldigd jaar2026 (Toeslagen.werknemerMetIack a) + V b + 3032
    constructor <;> linarith
  · rw [decide_eq_false (not_lt.mpr h), decide_eq_true h]
    obtain ⟨h1, h2⟩ := belasting_met_iack b
    change V a + verschuldigd jaar2026 (Toeslagen.werknemerMetIack b) ≤ V a + V b ∧
      V a + V b ≤ V a + verschuldigd jaar2026 (Toeslagen.werknemerMetIack b) + 3032
    constructor <;> linarith

/-- What an employee owes in 2026, from € 0 up, as thirteen straight pieces. Where two
pieces meet both hold, except at € 38.883 and € 78.426: there the printed table jumps by less than
a euro. -/
lemma loon_stukken {w : Euro} (h0 : 0 ≤ w) :
    (w ≤ 22250000 / 1959 ∧ V w = 0) ∨
    (22250000 / 1959 ≤ w ∧ w ≤ 11965 ∧ V w = 0.27426 * w - 3115) ∨
    (11965 ≤ w ∧ w ≤ 24900000 / 2081 ∧ V w = -0.03583 * w + 595.22685) ∨
    (24900000 / 2081 ≤ w ∧ w ≤ 801422685 / 31009 ∧ V w = 0.04741 * w - 400.77315) ∨
    (801422685 / 31009 ≤ w ∧ w ≤ 25845 ∧ V w = 0.3575 * w - 8415) ∨
    (25845 ≤ w ∧ w ≤ 29736 ∧ V w = 0.338 * w - 7911.0225) ∨
    (29736 ≤ w ∧ w ≤ 38883 ∧ V w = 0.40198 * w - 9813.53178) ∨
    (38883 ≤ w ∧ w ≤ 1777955 / 39 ∧ V w = 0.42008 * w - 10517.83708) ∨
    (1777955 / 39 ≤ w ∧ w ≤ 45592 ∧ V w = 0.43958 * w - 11406.81458) ∨
    (45592 ≤ w ∧ w ≤ 250875464 / 3199 ∧ V w = 0.50468 * w - 14374.85378) ∨
    (250875464 / 3199 ≤ w ∧ w ≤ 78426 ∧ V w = 0.4407 * w - 9357.3445) ∨
    (78426 ≤ w ∧ w ≤ 86530392 / 651 ∧ V w = 0.5601 * w - 18721.7597) ∨
    (86530392 / 651 ≤ w ∧ V w = 0.495 * w - 10068.7205) := by
  have pb1 : w ≤ 38883 → min (max 0 w) 38883 = w := fun h => by
    rw [max_eq_right h0, min_eq_left h]
  have pb2 : 38883 < w → min (max 0 w) 38883 = 38883 := fun h => by
    rw [max_eq_right h0, min_eq_right h.le]
  have sluit : ∀ {l c : ℚ}, l = c → 0 ≤ c → max 0 l = c := fun h h' => by
    rw [h, max_eq_right h']
  rcases le_or_gt w (22250000 / 1959) with h1 | h1
  · exact Or.inl ⟨h1, employee_due_nil_upto_11357 (by linarith)⟩
  right
  rcases le_or_gt w 11965 with h2 | h2
  · refine Or.inl ⟨h1.le, h2, ?_⟩
    rw [due_employee, tariff_first_row h0 (by linarith), pb1 (by linarith),
      ahk_full (by linarith), arbeidskorting_upto_11965 h0 h2]
    exact sluit (by simp only [pct]; ring) (by linarith)
  right
  rcases le_or_gt w (24900000 / 2081) with h3 | h3
  · refine Or.inl ⟨h2.le, h3, ?_⟩
    rw [due_employee, tariff_first_row h0 (by linarith), pb1 (by linarith),
      ahk_full (by linarith), arbeidskorting_double_build_up h2.le h3]
    exact sluit (by simp only [pct]; ring) (by linarith)
  right
  rcases le_or_gt w (801422685 / 31009) with h4 | h4
  · refine Or.inl ⟨h3.le, h4, ?_⟩
    rw [due_employee, tariff_first_row h0 (by linarith), pb1 (by linarith),
      ahk_full (by linarith), arbeidskorting_b_build_up h3.le h4]
    exact sluit (by simp only [pct]; ring) (by linarith)
  right
  rcases le_or_gt w 25845 with h5 | h5
  · refine Or.inl ⟨h4.le, h5, ?_⟩
    rw [due_employee, tariff_first_row h0 (by linarith), pb1 (by linarith),
      ahk_full (by linarith), arbeidskorting_first_plateau h4.le h5]
    exact sluit (by simp only [pct]; ring) (by linarith)
  right
  rcases le_or_gt w 29736 with h6 | h6
  · refine Or.inl ⟨h5.le, h6, ?_⟩
    rw [due_employee, tariff_first_row h0 (by linarith), pb1 (by linarith),
      ahk_full h6, arbeidskorting_c_build_up h5.le (by linarith)]
    exact sluit (by simp only [pct]; ring) (by linarith)
  right
  rcases le_or_gt w 38883 with h7 | h7
  · refine Or.inl ⟨h6.le, h7, ?_⟩
    rw [due_employee, tariff_first_row h0 h7, pb1 h7,
      ahk_phase_out h6.le (by linarith), arbeidskorting_c_build_up h5.le (by linarith)]
    exact sluit (by simp only [pct]; ring) (by linarith)
  right
  rcases le_or_gt w (1777955 / 39) with h8 | h8
  · refine Or.inl ⟨h7.le, h8, ?_⟩
    rw [due_employee, tariff_second_row h7 (by linarith), pb2 h7,
      ahk_phase_out h6.le (by linarith), arbeidskorting_c_build_up h5.le h8]
    exact sluit (by simp only [pct]; ring) (by linarith)
  right
  rcases le_or_gt w 45592 with h9 | h9
  · refine Or.inl ⟨h8.le, h9, ?_⟩
    rw [due_employee, tariff_second_row h7 (by linarith), pb2 h7,
      ahk_phase_out h6.le (by linarith), arbeidskorting_maximum h8.le h9]
    exact sluit (by simp only [pct]; ring) (by linarith)
  right
  rcases le_or_gt w (250875464 / 3199) with h10 | h10
  · refine Or.inl ⟨h9.le, h10, ?_⟩
    rw [due_employee, tariff_second_row h7 (by linarith), pb2 h7,
      ahk_phase_out h6.le h10, arbeidskorting_phase_out h9.le (by linarith)]
    exact sluit (by simp only [pct]; ring) (by linarith)
  right
  rcases le_or_gt w 78426 with h11 | h11
  · refine Or.inl ⟨h10.le, h11, ?_⟩
    rw [due_employee, tariff_second_row h7 h11, pb2 h7,
      ahk_nil h10.le, arbeidskorting_phase_out h9.le (by linarith)]
    exact sluit (by simp only [pct]; ring) (by linarith)
  right
  rcases le_or_gt w (86530392 / 651) with h12 | h12
  · refine Or.inl ⟨h11.le, h12, ?_⟩
    rw [due_employee, tariff_third_row h11, pb2 h7,
      ahk_nil h10.le, arbeidskorting_phase_out h9.le h12]
    exact sluit (by simp only [pct]; ring) (by linarith)
  · refine Or.inr ⟨h12.le, ?_⟩
    rw [due_employee, tariff_third_row h11, pb2 h7, ahk_nil h10.le, arbeidskorting_nil h12.le]
    exact sluit (by simp only [pct]; ring) (by linarith)

/-- One wage against two halves of it, without children. -/
lemma heel_tegen_twee_helften {w : Euro} (h0 : 0 ≤ w) :
    2 * V (w / 2) ≤ V w ∧ V w - 2 * V (w / 2) ≤ 7549138921 / 434000 := by
  rcases loon_stukken h0 with ⟨a, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩ |
      ⟨a, b, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩ | ⟨a, e⟩ <;>
    rcases loon_stukken (show 0 ≤ w / 2 by linarith) with ⟨c, f⟩ | ⟨c, d, f⟩ | ⟨c, d, f⟩ |
        ⟨c, d, f⟩ | ⟨c, d, f⟩ | ⟨c, d, f⟩ | ⟨c, d, f⟩ | ⟨c, d, f⟩ | ⟨c, d, f⟩ | ⟨c, d, f⟩ |
        ⟨c, d, f⟩ | ⟨c, d, f⟩ | ⟨c, f⟩ <;>
      rw [e, f] <;> first | (exfalso; linarith) | (constructor <;> linarith)

/-! ## Results: one wage or two -/

/-- How a couple divides a joint wage does not change their toeslagen: these look at the two
incomes together. For any two divisions of the same sum, any number of children under 12 and any
rent, in 2026 and in 2027, for a couple who are toeslagpartners in that year. No savings, no paid
childcare. Awir art. 7 lid 1. -/
theorem toeslagen_volgen_het_gezamenlijke_loon (n : ℕ) (R : Euro) {a b c d : Euro}
    (h : a + b = c + d) :
    toeslagen (paar n R b) a = toeslagen (paar n R d) c ∧
      toeslagen (paar n R b) a regels2027 = toeslagen (paar n R d) c regels2027 := by
  rw [toeslagen_2026, toeslagen_2026, toeslagen_2027, toeslagen_2027, h]
  exact ⟨rfl, rfl⟩

/-- So all that a different split changes in what they have to spend is the income tax. -/
lemma verschil_door_belasting (n : ℕ) (R : Euro) {a b c d : Euro} (h : a + b = c + d) :
    besteedbaar (paar n R b) a - besteedbaar (paar n R d) c
        = belasting (paar n 0 d) c - belasting (paar n 0 b) a ∧
      besteedbaar (paar n R b) a regels2027 - besteedbaar (paar n R d) c regels2027
        = belasting (paar n 0 d) c regels2027 - belasting (paar n 0 b) a regels2027 := by
  obtain ⟨h1, h2⟩ := toeslagen_volgen_het_gezamenlijke_loon n R h
  simp only [besteedbaar, h1, h2, belasting_huur _ n R]
  simp only [paar, Option.getD_some]
  constructor <;> linarith

/-- Two wages of € 25.000 leave a couple more than one wage of € 50.000: € 9.290,19 a year more in
2026, and € 10.074,67 with two children under 12. In 2027 € 8.629,14 and € 9.590,23. The rent does
not matter, because the toeslagen are the same either way: all of it is income tax.

Two earners use the first tax bracket and both credits twice (Wet IB art. 2.10, 8.10, 8.11). With
children the elder of the two also has the IACK (art. 8.14a lid 3); with one wage nobody has it.
Whole year, no own home, no savings, no paid childcare. For 2027 the couple must be toeslagpartners
in that year. -/
theorem twee_verdieners_houden_meer_over (R : Euro) :
    (besteedbaar (paar 0 R 25000) 25000 - besteedbaar (paar 0 R 50000) 0 = 9290.19252 ∧
      besteedbaar (paar 2 R 25000) 25000 - besteedbaar (paar 2 R 50000) 0 = 10074.66937) ∧
    (besteedbaar (paar 0 R 25000) 25000 regels2027 - besteedbaar (paar 0 R 50000) 0 regels2027
        = 8629.13898 ∧
      besteedbaar (paar 2 R 25000) 25000 regels2027 - besteedbaar (paar 2 R 50000) 0 regels2027
        = 9590.22984) := by
  have h : (25000 : Euro) + 25000 = 0 + 50000 := by norm_num
  rw [(verschil_door_belasting 0 R h).1, (verschil_door_belasting 2 R h).1,
    (verschil_door_belasting 0 R h).2, (verschil_door_belasting 2 R h).2]
  decide +kernel

/-- Without an own home, two equal wages never leave a couple with less than one wage of the same
sum, and never with more than € 17.394,33 extra a year, or € 20.426,33 with children under 12
(2026).

For every joint wage `W` from nil up, every rent, no savings and no paid childcare. Partners may
divide the income or deduction from an own home between them (art. 2.17), and then both limits can
fail. With equal wages the elder of the two has the IACK, with one wage nobody (Wet IB art. 2.10,
8.10, 8.11, 8.14a). `gelijke_lonen_grootste_verschil` shows that both limits are reached. -/
theorem gelijke_lonen_nooit_minder_over (n : ℕ) (R : Euro) {W : Euro} (hW : 0 ≤ W) :
    0 ≤ besteedbaar (paar n R (W / 2)) (W / 2) - besteedbaar (paar n R W) 0 ∧
      besteedbaar (paar n R (W / 2)) (W / 2) - besteedbaar (paar n R W) 0
        ≤ 7549138921 / 434000 + if n = 0 then 0 else 3032 := by
  rw [(verschil_door_belasting n R (by ring : W / 2 + W / 2 = 0 + W)).1,
    belasting_een_loon n 0 hW]
  obtain ⟨h1, h2⟩ := heel_tegen_twee_helften hW
  obtain ⟨h3, h4⟩ := belasting_twee_lonen n 0 (W / 2) (W / 2)
  constructor <;> linarith

/-- Two equal wages gain most against one at a joint wage of about € 132.919,19: € 17.394,33 a year
without children and € 20.426,33 with two children under 12 (2026). There the arbeidskorting of the
one earner has just reached nil. Any rent, no savings, no paid childcare. Wet IB art. 8.11. -/
theorem gelijke_lonen_grootste_verschil (R : Euro) :
    besteedbaar (paar 0 R (14421732 / 217)) (14421732 / 217)
        - besteedbaar (paar 0 R (28843464 / 217)) 0 = 7549138921 / 434000 ∧
      besteedbaar (paar 2 R (14421732 / 217)) (14421732 / 217)
        - besteedbaar (paar 2 R (28843464 / 217)) 0 = 7549138921 / 434000 + 3032 := by
  have h : (14421732 / 217 : Euro) + 14421732 / 217 = 0 + 28843464 / 217 := by norm_num
  rw [(verschil_door_belasting 0 R h).1, (verschil_door_belasting 2 R h).1]
  decide +kernel

/-! ## Helpers: the second earner next to a wage of € 30.000 -/

/-- Up to € 30.000 the second earner owes nothing himself, because of the IACK. With equal wages the
IACK is the partner's, and the sum is the same. -/
lemma belasting_tweede_verdiener (R : Euro) {x : Euro} (h1 : x ≤ 30000) :
    belasting (paar 2 R 30000) x = V 30000 := by
  have hi : ∀ w : Euro, w ≤ 30000 → verschuldigd jaar2026 (Toeslagen.werknemerMetIack w) = 0 :=
    fun w hw => Toeslagen.ouder_met_iack_betaalt_geen_belasting (by linarith)
  rw [belasting_paar]
  rcases h1.lt_or_eq with h | rfl
  · rw [decide_eq_true h, decide_eq_false (not_le.mpr h)]
    change verschuldigd jaar2026 (Toeslagen.werknemerMetIack x) + V 30000 = V 30000
    rw [hi x h1, zero_add]
  · rw [decide_eq_false (lt_irrefl _), decide_eq_true le_rfl]
    change V 30000 + verschuldigd jaar2026 (Toeslagen.werknemerMetIack 30000) = V 30000
    rw [hi 30000 le_rfl, add_zero]

/-- Four persons and a rent of € 750: twelve months of huurtoeslag (Wht art. 21). -/
lemma huurtoeslag_vier_personen (t : Euro) :
    12 * Huurtoeslag.huurtoeslagInMaand Huurtoeslag.p2026 4 false 750 t
      = max 0 (5533.92 - pct 22 * max 0 (t - 31500)) := by
  rw [Huurtoeslag.huurtoeslagInMaand_eq,
    show Huurtoeslag.huurtoeslagVoorInkomen Huurtoeslag.p2026 4 false 750 = 461.16 by
      decide +kernel,
    show Huurtoeslag.afbouwpercentage Huurtoeslag.p2026 4 = pct 22 from rfl,
    show Huurtoeslag.minimumInkomensijkpunt Huurtoeslag.p2026 4 = 31500 from rfl,
    mul_max_of_nonneg _ _ (by norm_num : (0 : ℚ) ≤ 12), mul_zero]
  congr 1
  simp only [pct]
  ring

/-- What the couple has to spend before rounding, for a second wage up to € 30.000. -/
lemma besteedbaar_tweede_verdiener {x : Euro} (h1 : x ≤ 30000) :
    besteedbaarVoorAfronding (paar 2 750 30000) x
      = x + 30000 - V 30000
        + max 0 (2962.62296 - pct 13.730 * max 0 (x + 30000 - 29736))
        + max 0 (5160 - pct 7.60 * max 0 (x + 30000 - 39141))
        + max 0 (5533.92 - pct 22 * max 0 (x + 30000 - 31500)) := by
  have hs : (paar 2 750 30000).spaargeld = 0 := rfl
  obtain ⟨t1, t2, t3⟩ := Toeslagen.vermogenstoetsen _ hs x
  have hti : toetsingsinkomen (paar 2 750 30000) x = x + 30000 :=
    Toeslagen.toetsingsinkomen_is_loon _ hs x
  have hp : aantalPersonen (paar 2 750 30000) = 4 := rfl
  rw [besteedbaarVoorAfronding, toeslagenVoorAfronding, zorgtoeslagVoorAfronding,
    kindgebondenBudgetVoorAfronding, huurtoeslagVoorAfronding,
    NlTax.Samenwonen.kinderopvangtoeslag_nihil (paar 2 750 30000) rfl,
    t1, t2, t3, hti, hp, belasting_tweede_verdiener 750 h1]
  simp only [↓reduceIte, paar, Option.isSome_some, Option.getD_some]
  rw [Zorgtoeslag.jaarbedrag_partners, KindgebondenBudget.jaarbedrag_partners 2 0 0 (by norm_num),
    huurtoeslag_vier_personen, show ((2 : ℕ) : ℚ) * 2580 + ((0 : ℕ) : ℚ) * 724
      + ((0 : ℕ) : ℚ) * 964 = 5160 by norm_num]
  ring

/-! ## Results: the second earner next to a wage of € 30.000 -/

/-- In 2026, when a partner starts to work next to a wage of € 30.000, a household with two children
under 12 and a rent of € 750 a month keeps 86 to 57 cents of each extra euro up to about € 21.314.
The second earner owes no income tax up to € 30.000, but the toeslagen count the joint wage.

* Up to € 1.500: 86,27 cents. The zorgtoeslag falls by 13,73%.
* To € 9.141: 64,27 cents. The huurtoeslag falls too, by 22%.
* To about € 21.313,73: 56,67 cents. The kindgebonden budget falls too, by 7,60%.
* To about € 26.654,18: 70,4 cents. The zorgtoeslag is gone.
* To € 30.000: 92,4 cents. The huurtoeslag is gone too.

No savings, no paid childcare. The second earner has the IACK (at € 30.000 the elder of the two);
without a second wage nobody has it. Amounts before rounding; Wet IB art. 8.14a; Wzt art. 2; Wht
art. 21; Wkb art. 2 lid 8. -/
theorem tweede_verdiener_houdt_over {x y : Euro} (hxy : x ≤ y) :
    (0 ≤ x → y ≤ 1500 →
      besteedbaarVoorAfronding (paar 2 750 30000) y
        - besteedbaarVoorAfronding (paar 2 750 30000) x = pct 86.27 * (y - x)) ∧
    (1500 ≤ x → y ≤ 9141 →
      besteedbaarVoorAfronding (paar 2 750 30000) y
        - besteedbaarVoorAfronding (paar 2 750 30000) x = pct 64.27 * (y - x)) ∧
    (9141 ≤ x → y ≤ 146318788 / 6865 →
      besteedbaarVoorAfronding (paar 2 750 30000) y
        - besteedbaarVoorAfronding (paar 2 750 30000) x = pct 56.67 * (y - x)) ∧
    (146318788 / 6865 ≤ x → y ≤ 293196 / 11 →
      besteedbaarVoorAfronding (paar 2 750 30000) y
        - besteedbaarVoorAfronding (paar 2 750 30000) x = pct 70.4 * (y - x)) ∧
    (293196 / 11 ≤ x → y ≤ 30000 →
      besteedbaarVoorAfronding (paar 2 750 30000) y
        - besteedbaarVoorAfronding (paar 2 750 30000) x = pct 92.4 * (y - x)) := by
  have z : ∀ w : Euro, 0 ≤ w → w ≤ 146318788 / 6865 →
      max 0 (2962.62296 - pct 13.730 * max 0 (w + 30000 - 29736))
        = 2962.62296 - pct 13.730 * (w + 264) := fun w h0 h1 => by
    rw [max_eq_right (by linarith : 0 ≤ w + 30000 - 29736),
      max_eq_right (by norm_num [pct]; linarith)]
    ring
  have z0 : ∀ w : Euro, 146318788 / 6865 ≤ w →
      max 0 (2962.62296 - pct 13.730 * max 0 (w + 30000 - 29736)) = 0 := fun w h0 => by
    rw [max_eq_right (by linarith : 0 ≤ w + 30000 - 29736),
      max_eq_left (by norm_num [pct]; linarith)]
  have k : ∀ w : Euro, w ≤ 9141 →
      max 0 (5160 - pct 7.60 * max 0 (w + 30000 - 39141)) = 5160 := fun w h1 => by
    rw [max_eq_left (by linarith : w + 30000 - 39141 ≤ 0)]
    norm_num
  have k' : ∀ w : Euro, 9141 ≤ w → w ≤ 30000 →
      max 0 (5160 - pct 7.60 * max 0 (w + 30000 - 39141)) = 5160 - pct 7.60 * (w - 9141) :=
    fun w h0 h1 => by
      rw [max_eq_right (by linarith : 0 ≤ w + 30000 - 39141),
        max_eq_right (by norm_num [pct]; linarith)]
      ring
  have h : ∀ w : Euro, w ≤ 1500 →
      max 0 (5533.92 - pct 22 * max 0 (w + 30000 - 31500)) = 5533.92 := fun w h1 => by
    rw [max_eq_left (by linarith : w + 30000 - 31500 ≤ 0)]
    norm_num
  have h' : ∀ w : Euro, 1500 ≤ w → w ≤ 293196 / 11 →
      max 0 (5533.92 - pct 22 * max 0 (w + 30000 - 31500)) = 5533.92 - pct 22 * (w - 1500) :=
    fun w h0 h1 => by
      rw [max_eq_right (by linarith : 0 ≤ w + 30000 - 31500),
        max_eq_right (by norm_num [pct]; linarith)]
      ring
  have h0' : ∀ w : Euro, 293196 / 11 ≤ w →
      max 0 (5533.92 - pct 22 * max 0 (w + 30000 - 31500)) = 0 := fun w h0 => by
    rw [max_eq_right (by linarith : 0 ≤ w + 30000 - 31500),
      max_eq_left (by norm_num [pct]; linarith)]
  refine ⟨fun hx hy => ?_, fun hx hy => ?_, fun hx hy => ?_, fun hx hy => ?_, fun hx hy => ?_⟩ <;>
    rw [besteedbaar_tweede_verdiener (by linarith), besteedbaar_tweede_verdiener (by linarith)]
  · rw [z x hx (by linarith), z y (by linarith) (by linarith), k x (by linarith),
      k y (by linarith), h x (by linarith), h y hy]
    simp only [pct]; ring
  · rw [z x (by linarith) (by linarith), z y (by linarith) (by linarith), k x (by linarith),
      k y (by linarith), h' x (by linarith) (by linarith), h' y (by linarith) (by linarith)]
    simp only [pct]; ring
  · rw [z x (by linarith) (by linarith), z y (by linarith) (by linarith),
      k' x (by linarith) (by linarith), k' y (by linarith) (by linarith),
      h' x (by linarith) (by linarith), h' y (by linarith) (by linarith)]
    simp only [pct]; ring
  · rw [z0 x hx, z0 y (by linarith),
      k' x (by linarith) (by linarith), k' y (by linarith) (by linarith),
      h' x (by linarith) (by linarith), h' y (by linarith) (by linarith)]
    simp only [pct]; ring
  · rw [z0 x (by linarith), z0 y (by linarith),
      k' x (by linarith) (by linarith), k' y (by linarith) (by linarith),
      h0' x hx, h0' y (by linarith)]
    simp only [pct]; ring

/-- Of the first € 10.000 that a second earner adds to a wage of € 30.000, a household with two
children under 12 and a rent of € 750 a month keeps € 6.692 (66,9%) in 2026 and € 7.094 (70,9%) in
2027. Of the first € 20.000 it keeps € 12.359 (61,8%) and € 12.758 (63,8%). Without rent: € 8.562
(85,6%) and € 16.429 (82,1%) in 2026, € 8.749 (87,5%) and € 16.613 (83,1%) in 2027.

Toeslagen as awarded, no savings, no paid childcare. No income tax is due on the second wage (the
IACK). All that is lost is toeslagen (Wzt art. 2, Wht art. 21, Wkb art. 2 lid 8). For 2027 the
couple must be toeslagpartners in that year. -/
theorem tweede_verdiener_eerste_tienduizend :
    (besteedbaar (paar 2 750 30000) 10000 - besteedbaar (paar 2 750 30000) 0 = 6692 ∧
      besteedbaar (paar 2 750 30000) 20000 - besteedbaar (paar 2 750 30000) 0 = 12359 ∧
      besteedbaar (paar 2 0 30000) 10000 - besteedbaar (paar 2 0 30000) 0 = 8562 ∧
      besteedbaar (paar 2 0 30000) 20000 - besteedbaar (paar 2 0 30000) 0 = 16429) ∧
    (besteedbaar (paar 2 750 30000) 10000 regels2027
        - besteedbaar (paar 2 750 30000) 0 regels2027 = 7094 ∧
      besteedbaar (paar 2 750 30000) 20000 regels2027
        - besteedbaar (paar 2 750 30000) 0 regels2027 = 12758 ∧
      besteedbaar (paar 2 0 30000) 10000 regels2027
        - besteedbaar (paar 2 0 30000) 0 regels2027 = 8749 ∧
      besteedbaar (paar 2 0 30000) 20000 regels2027
        - besteedbaar (paar 2 0 30000) 0 regels2027 = 16613) := by
  decide +kernel

/-! ## Results: one more working day with two children in a day nursery -/

/-- Next to a partner who earns € 48.000, each of the first four working days a week at the minimum
wage leaves a couple with two children in a day nursery € 3.739 to € 4.884 a year, after tax,
toeslagen and the bill of the nursery. The fifth day leaves € 271. A day pays € 6.671,81 a year.

2026: € 4.749,53, € 4.883,53, € 4.524,53, € 3.738,53 and € 271,39 for days one to five. The nursery
costs € 11,62 an hour, 11 hours a day, for both children (`paarMetOpvangdagen`). No rent, no
savings. The second earner has the IACK; without a second wage nobody has it, and there is no
nursery. Wet IB art. 8.14a; Wko 1.6 lid 3; Besluit kinderopvangtoeslag art. 4, 8, 8a. -/
theorem extra_werkdag_met_opvang :
    overNaOpvang 1 - overNaOpvang 0 = 4749.528 ∧
      overNaOpvang 2 - overNaOpvang 1 = 4883.528 ∧
      overNaOpvang 3 - overNaOpvang 2 = 4524.528 ∧
      overNaOpvang 4 - overNaOpvang 3 = 3738.528 ∧
      overNaOpvang 5 - overNaOpvang 4 = 271.3928808 := by
  decide +kernel

/-- Working five days instead of four and a half costs the couple of `extra_werkdag_met_opvang` €
1.272 a year (2026), if the nursery bills half a day as 5,5 hours. If it bills whole days only, this
amount does not hold. Five days of 11 hours are 238⅓ hours of care a month, and only 230 count for
the kinderopvangtoeslag (Besluit kinderopvangtoeslag art. 8a lid 1). If all hours counted, the last
half day would leave € 714. In a nursery that charges fewer hours a day the limit may not be
reached. -/
theorem laatste_halve_dag_kost_geld :
    opvangurenPerMaand 5 = 230 + 25 / 3 ∧
      overNaOpvang 5 - overNaOpvang 4.5 = -1271.8711192 ∧
      overNaOpvang 5 zonderUrenmaximum - overNaOpvang 4.5 zonderUrenmaximum = 714.1288808 := by
  decide +kernel

end NlTax.Theorems.Tweeverdieners
