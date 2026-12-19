import NlTax.Box1.Winst
import NlTax.Theorems.MarginaleDruk

/-!
# Theorems: business profit in box 1 (afdeling 3.2 Wet IB 2001)

Results about `NlTax.Box1.Winst` with the 2026 figures (`p2026`). The module proves the basic
bounds itself (the zelfstandigenaftrek at most the profit, nothing lost in a year, 87,3%, the KIA
at most € 20.072, the lifetime stakingsaftrek); this file is about what an ondernemer notices.

In this file
1. Hours: one hour short of 1.225 costs the whole zelfstandigenaftrek of the year; for a starter
   with a disability benefit one hour more costs up to € 8.677 of deduction; the 500th hour of
   S&O work is worth € 15.979 of deduction; the partner's 1.750th hour adds 1% of the profit to
   the meewerkaftrek.
2. What a deduction is worth: the rate correction of art. 2.10 lid 2 starts at a profit of
   € 78.426, whatever the deductions; in the top bracket the levy is 37,56% of the belastbare winst
   plus 11,94% of the profit; the ondernemersaftrek never saves more than 37,56 cents of box 1 levy
   per euro of belastbare winst; in the whole assessment the zelfstandigenaftrek saves at most
   € 460,50, most at a middle profit; whether a KIA of the same size saves more or less depends on
   the profit.
3. Investments and sales: two years of investments can get twice the KIA of one year, small ones
   gain from bundling; the € 2.900 threshold and the five-year term of the
   desinvesteringsbijtelling.
4. Unused zelfstandigenaftrek: the AOW age halves only the amount of the year itself, not the
   amounts carried from earlier years; an amount is used in its ninth year and gone in its tenth.

Where tax is computed, the ondernemer is under the AOW age, born after 1945, and has no other
income, no partner, no own home, no persoonsgebonden aftrek and nothing in box 2 or box 3
(`heffing`, `aangifte`).

Left out
* Toeslagen and the income-related Zvw contribution.
* Partners: the module's only partner rule is the meewerkaftrek. The KIA of a joint business is in
  the module (`kia_vennoten_samen_een_tabel`).
* Later years: the KIA table of 2027 is not law yet, so the results over two years use 2025 and
  2026.
* What the module leaves out: the profit itself, which hours and assets count, roll-overs.

Open legal questions the results rest on (model choices of the module)
* The threshold of art. 3.47 is that of the year of sale, which matters for goods bought in 2022 to
  2024 (`desinvestering_drempel_is_een_sprong`), and goods sold after their five years count towards
  it (`desinvestering_spreiden`).
* The meewerkaftrek over a negative profit is nil (`meewerkaftrek_springt_bij_1750_uur`).

Findings (claims that are false, each proved false below)
* "In the top bracket a deduction saves 49,50 cents per euro": false. The zelfstandigenaftrek of
  € 1.200 saves € 393,48 there, not € 594 (`waarde_zelfstandigenaftrek_in_de_aanslag`), and no part
  of the ondernemersaftrek saves more than 37,56 cents of box 1 levy per euro of belastbare winst
  (`aftrek_bespaart_hoogstens_3756`, `heffing_in_de_topschijf`).
* "A deduction is worth more at a higher income": false. The zelfstandigenaftrek saves € 460,50 at
  a profit of € 60.000 and € 393,48 at € 150.000 (`waarde_zelfstandigenaftrek_in_de_aanslag`).
* "A KIA is always worth more than a zelfstandigenaftrek of the same size": false. At a profit of
  € 30.000 it saves € 351,12 against € 374,52, at € 100.000 € 614,88 against € 393,48
  (`kia_of_zelfstandigenaftrek`).
* "Working more hours never raises a starter's belastbare winst": false with a disability benefit
  (`een_uur_meer_kost_bij_arbeidsongeschiktheid`).
-/

namespace NlTax.Theorems.Winst

open NlTax NlTax.Winst
open NlTax.Box1.Verliezen (Jaarbedrag som)

local notation "T" => Box1.belastingWerkEnWoning Box1.tarief2026
local notation "AHK" => Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026
local notation "AK" => Heffingskortingen.arbeidskorting Heffingskortingen.p2026

/-! ## The taxpayer -/

/-- The grondslagverminderende posten of art. 2.10 lid 3 of an ondernemer who makes no assets
available (no tbs-resultaat). -/
@[modelkeuze "hulpfunctie: posten van art. 2.10 lid 3 zonder terbeschikkingstelling"]
def posten (o : Ondernemer) : Euro :=
  Box1.somGrondslagverminderendePosten (grondslagverminderendePosten p2026 o 0)

/-- Box 1 tax with the correction of art. 2.10 lid 2, plus the premie volksverzekeringen, of an
ondernemer under the AOW age, born after 1945, whose only box 1 income is his belastbare winst. -/
@[modelkeuze "invoer: ondernemer onder de AOW-leeftijd met alleen deze winst in box 1"]
def heffing (o : Ondernemer) : Euro :=
  Box1.gecombineerdeHeffingBox1 Box1.jaar2026 .onder false (belastbareWinst p2026 o) (posten o)

/-- The return of an ondernemer under the AOW age whose only income is his profit. The
arbeidsinkomen is the profit before the ondernemersaftrek (art. 8.1 lid 1 e). -/
@[modelkeuze "invoer: ondernemer onder de AOW-leeftijd met alleen winst, zonder partner"]
def aangifte (o : Ondernemer) : Inkomstenbelasting.Aangifte where
  overigInkomenWerkEnWoning := belastbareWinst p2026 o
  arbeidsinkomen := o.winst
  ondernemersaftrek := ondernemersaftrek p2026 o
  mkbWinstvrijstelling := mkbWinstvrijstelling p2026 o
  winstNaOndernemersaftrek := winstNaOndernemersaftrek p2026 o

/-- What such an ondernemer with this profit and these hours, and nothing else, owes for 2026
after the credits. -/
@[modelkeuze "invoer: alleen winst en uren, verder alles standaard"]
def verschuldigdBij (winst uren : ℚ) : Euro :=
  Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
    (aangifte { winst := winst, uren := uren })

/-! ## Helpers -/

/-- The belastbare winst is 87,3% of the profit after the ondernemersaftrek, plus the winst as
medegerechtigde. -/
lemma belastbareWinst_eq (o : Ondernemer) :
    belastbareWinst p2026 o
      = pct 87.3 * (o.winst - ondernemersaftrek p2026 o) + o.winstMedegerechtigde :=
  belastbareWinst_is_873_promille o

/-- Two ondernemers with the same profit differ in belastbare winst by 87,3% of the difference in
ondernemersaftrek. -/
lemma belastbareWinst_sub (o o' : Ondernemer) (hw : o'.winst = o.winst)
    (hm : o'.winstMedegerechtigde = o.winstMedegerechtigde) :
    belastbareWinst p2026 o - belastbareWinst p2026 o'
      = pct 87.3 * (ondernemersaftrek p2026 o' - ondernemersaftrek p2026 o) := by
  rw [belastbareWinst_eq, belastbareWinst_eq, hw, hm]
  ring

/-- No unused amounts of earlier years, so no increase. -/
lemma verhoging_zonder_tegoed (p : Parameters) {o : Ondernemer} (h : o.tegoed = []) :
    verhogingUitTegoed p o = 0 := by
  unfold verhogingUitTegoed bruikbaarTegoed
  rw [h, List.filter_nil]
  split_ifs
  · exact min_eq_left (le_max_left _ _)
  · rfl

/-- No profit from ending a business, no stakingsaftrek. -/
lemma stakingsaftrek_nul {o : Ondernemer} (h : o.stakingswinst = 0) :
    stakingsaftrek p2026 o = 0 := by
  rw [stakingsaftrek, h, max_self]
  exact min_eq_left (le_max_left _ _)

/-- Fewer than 500 hours of S&O work, no S&O-aftrek. -/
lemma soAftrek_nul {o : Ondernemer} (h : o.soUren < 500) : soAftrek p2026 o = 0 :=
  ite_eq_right fun hc => absurd hc.2 (not_le.mpr h)

/-- A partner with fewer than 525 hours, no meewerkaftrek. -/
lemma meewerkaftrek_nul {o : Ondernemer} (h : o.urenPartner < 525) :
    meewerkaftrek p2026 o = 0 := by
  unfold meewerkaftrek meewerkpercentage
  split_ifs <;> simp_all

/-- Without the 1225 hours only the startersaftrek bij arbeidsongeschiktheid and the
stakingsaftrek are left of the ondernemersaftrek. -/
lemma ondernemersaftrek_zonder_uren {o : Ondernemer} (h : ¬ urencriterium o) :
    ondernemersaftrek p2026 o
      = startersaftrekArbeidsongeschiktheid p2026 o + stakingsaftrek p2026 o := by
  have h2 : soAftrek p2026 o = 0 := ite_eq_right fun hc => h hc.1
  have h3 : meewerkaftrek p2026 o = 0 := ite_eq_right h
  rw [ondernemersaftrek, zelfstandigenaftrek_zonder_uren p2026 h, h2, h3]
  ring

/-- The box 1 levy written out: table, correction and 27,65% premium on at most € 38.883. -/
lemma heffing_eq (o : Ondernemer) :
    heffing o = T (belastbareWinst p2026 o)
      + Box1.tariefsaanpassing Box1.tarief2026 (belastbareWinst p2026 o) (posten o)
      + pct 27.65 * min (max 0 (belastbareWinst p2026 o)) 38883 := by
  rw [heffing, Box1.gecombineerdeHeffingBox1, MarginaleDruk.premium_eq,
    MarginaleDruk.premium_rate_under_aow_age]
  rfl

/-- With a positive profit after the ondernemersaftrek the posten are the ondernemersaftrek plus the
MKB-winstvrijstelling (art. 2.10 lid 3 a and b). -/
lemma posten_eq {o : Ondernemer} (hn : 0 < winstNaOndernemersaftrek p2026 o) :
    posten o = ondernemersaftrek p2026 o + mkbWinstvrijstelling p2026 o := by
  simp [posten, Box1.somGrondslagverminderendePosten, grondslagverminderendePosten, hn]

/-- The belastbare winst plus the posten of art. 2.10 lid 3 is the profit, which gives the closed
form of the correction of lid 2. -/
lemma correctie_eq {o : Ondernemer} (hn : 0 < winstNaOndernemersaftrek p2026 o) :
    belastbareWinst p2026 o + posten o = o.winst + o.winstMedegerechtigde ∧
      Box1.tariefsaanpassing Box1.tarief2026 (belastbareWinst p2026 o) (posten o)
        = pct 11.94
          * min (voorZoverMeerDan (o.winst + o.winstMedegerechtigde) 78426) (posten o) := by
  have hs : belastbareWinst p2026 o + posten o = o.winst + o.winstMedegerechtigde := by
    rw [posten_eq hn, belastbareWinst]
    ring
  refine ⟨hs, ?_⟩
  show min (pct 11.94 * voorZoverMeerDan (belastbareWinst p2026 o + posten o) 78426)
    (pct 11.94 * posten o) = _
  rw [hs, ← mul_min_of_nonneg _ _ (by norm_num [pct])]

/-- Tax plus premium on a belastbaar inkomen `x` with posten `S - x` rise by at most 37,56% of `x`:
below € 78.426 the correction stays the same, above it the correction falls by 11,94% while the
table rises by 49,50% (art. 2.10 lid 1 and 2, Wfsv art. 10). -/
lemma helling_hoogstens_3756 {S x x' : ℚ} (hx : x' ≤ x) (hxS : x ≤ S) :
    T x + pct 11.94 * min (voorZoverMeerDan S 78426) (S - x) + pct 27.65 * min (max 0 x) 38883
      - (T x' + pct 11.94 * min (voorZoverMeerDan S 78426) (S - x')
        + pct 27.65 * min (max 0 x') 38883) ≤ pct 37.56 * (x - x') := by
  have onder : ∀ y, y ≤ 78426 → y ≤ S →
      min (voorZoverMeerDan S 78426) (S - y) = voorZoverMeerDan S 78426 := fun y h1 h2 =>
    min_eq_left (max_le (by linarith) (by linarith))
  have boven : ∀ y, 78426 ≤ y → y ≤ S → min (voorZoverMeerDan S 78426) (S - y) = S - y :=
    fun y h1 h2 => min_eq_right (le_max_of_le_right (by linarith))
  rcases le_or_gt x 78426 with h | h
  · rw [onder x h hxS, onder x' (by linarith) (by linarith)]
    linarith [MarginaleDruk.tax_and_premium_slope_le_low (pct 27.65) le_rfl hx h]
  rw [boven x h.le hxS]
  rcases le_or_gt 78426 x' with h' | h'
  · rw [boven x' h' (by linarith)]
    have := MarginaleDruk.tax_and_premium_slope_le_high (pct 27.65) h' hx
    simp only [pct] at this ⊢
    linarith
  · rw [onder x' h'.le (by linarith), voorZoverMeerDan,
      max_eq_right (show (0 : ℚ) ≤ S - 78426 by linarith)]
    have h1 := MarginaleDruk.tax_and_premium_slope_le_high (pct 27.65) (le_refl 78426) h.le
    have h2 := MarginaleDruk.tax_and_premium_slope_le_low (pct 27.65) le_rfl h'.le
      (le_refl 78426)
    simp only [pct] at h1 h2 ⊢
    linarith

/-- What the ondernemer of `aangifte` owes: the box 1 levy minus the algemene heffingskorting on
the belastbare winst and the arbeidskorting on the profit, floored at nil (art. 8.8, 8.10, 8.11). -/
lemma verschuldigd_aangifte (o : Ondernemer) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026 (aangifte o)
      = max 0 (heffing o - (AHK (belastbareWinst p2026 o) + AK o.winst)) := by
  have hpost : Box1.somGrondslagverminderendePosten
      (Inkomstenbelasting.grondslagverminderendePosten Inkomstenbelasting.jaar2026 (aangifte o))
      = posten o := by
    simp [posten, Box1.somGrondslagverminderendePosten, grondslagverminderendePosten,
      Inkomstenbelasting.grondslagverminderendePosten, aangifte,
      Inkomstenbelasting.persoonsgebondenAftrekBox1, Inkomstenbelasting.saldoEigenWoning,
      Inkomstenbelasting.aftrekbareKostenEigenWoning, terbeschikkingstellingsvrijstelling]
  have hbox1 : Inkomstenbelasting.inkomenWerkEnWoning Inkomstenbelasting.jaar2026 (aangifte o)
      = belastbareWinst p2026 o := by
    simp [Inkomstenbelasting.inkomenWerkEnWoning, Inkomstenbelasting.persoonsgebondenAftrekBox1,
      Inkomstenbelasting.saldoEigenWoning, aangifte]
  have hbox3 : Inkomstenbelasting.belastbaarInkomenSparenEnBeleggen Inkomstenbelasting.jaar2026
      (aangifte o) = 0 := by
    simp [Inkomstenbelasting.belastbaarInkomenSparenEnBeleggen,
      Inkomstenbelasting.voordeelSparenEnBeleggen, Inkomstenbelasting.persoonsgebondenAftrekBox1,
      Inkomstenbelasting.saldoEigenWoning, aangifte, Inkomstenbelasting.jaar2026,
      MarginaleDruk.box3_voordeel_other_assets, Box3.belastbaarInkomenSparenEnBeleggen,
      Box3.inkomenVoorPersoonsgebondenAftrek, verminderdTotNihil]
  have hverz : Inkomstenbelasting.verzamelinkomen Inkomstenbelasting.jaar2026 (aangifte o)
      = belastbareWinst p2026 o := by
    rw [Inkomstenbelasting.verzamelinkomen, hbox1, hbox3,
      Inkomstenbelasting.inkomenAanmerkelijkBelangNaAftrek_of_zero _ _ rfl, add_zero, add_zero]
  have hpers : Inkomstenbelasting.persoon Inkomstenbelasting.jaar2026 (aangifte o)
      = { verzamelinkomen := belastbareWinst p2026 o, arbeidsinkomen := o.winst,
          aow := .nietBereikt } := by
    rw [Inkomstenbelasting.persoon, hverz]
    rfl
  have hink : Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      (aangifte o) = belastbareWinst p2026 o := by
    rw [Inkomstenbelasting.belastbaarInkomenWerkEnWoning, hbox1]
    exact sub_zero _
  rw [Inkomstenbelasting.verschuldigd, Heffingskortingen.verschuldigd_eq, hpers,
    show Inkomstenbelasting.jaar2026.kortingen = Heffingskortingen.p2026 from rfl,
    MarginaleDruk.credits_under_aow_age, Inkomstenbelasting.gecombineerdeInkomensheffing,
    Inkomstenbelasting.belastingAanmerkelijkBelang_of_zero _ _ rfl,
    Inkomstenbelasting.belastingSparenEnBeleggen, hbox3, Inkomstenbelasting.heffingBox1, hink,
    hpost]
  simp [Box3.belastingBox3, heffing, aangifte, Inkomstenbelasting.aowPositie,
    Inkomstenbelasting.jaar2026]

/-- The arbeidskorting is never negative (art. 8.11 lid 2). -/
lemma arbeidskorting_nonneg (w : Euro) : 0 ≤ AK w := by
  unfold Heffingskortingen.arbeidskorting verminderdTotNihil
  exact le_max_left _ _

/-! ## 1. Hours -/

/-- One hour short of 1.225 costs an ondernemer (no starter, below the AOW age) the
zelfstandigenaftrek of the year and the use of his unused amounts: the belastbare winst rises by
87,3% of € 1.200 plus those amounts, or of the profit if that is less. The unused amounts stay
available for a later year within their term; the € 1.200 of this year is gone for good. With a
profit of € 50.000 and € 2.470 unused from 2025 that is € 3.203,91 (art. 3.6, 3.76 lid 1, 5 and
7). -/
theorem een_uur_tekort_kost_de_zelfstandigenaftrek (winst : Euro) (tegoed : List Jaarbedrag)
    (hw : 0 ≤ winst) (ht : ∀ t ∈ tegoed, 0 ≤ t.bedrag) :
    let kort : Ondernemer := { winst := winst, uren := 1224, tegoed := tegoed }
    let genoeg : Ondernemer := { winst := winst, uren := 1225, tegoed := tegoed }
    belastbareWinst p2026 kort - belastbareWinst p2026 genoeg
        = pct 87.3 * min winst (1200 + som (bruikbaarTegoed p2026 genoeg)) ∧
      som (tegoedNaJaar p2026 kort) = som (bruikbaarTegoed p2026 genoeg) := by
  intro kort genoeg
  have hu : ¬ urencriterium kort := fun h => absurd h.1 (by norm_num [kort])
  have hb : bruikbaarTegoed p2026 kort = bruikbaarTegoed p2026 genoeg := rfl
  have hs : 0 ≤ som (bruikbaarTegoed p2026 genoeg) := som_bruikbaarTegoed_nonneg p2026 ht
  have h0 : startersaftrekArbeidsongeschiktheid p2026 kort = 0 :=
    ite_eq_right fun hc => Bool.false_ne_true hc.1
  have h1 : belastbareWinst p2026 kort = pct 87.3 * winst := by
    rw [belastbareWinst_eq, ondernemersaftrek_zonder_uren hu, h0, stakingsaftrek_nul rfl]
    simp [kort]
  have h2 : belastbareWinst p2026 genoeg
      = pct 87.3 * voorZoverMeerDan winst (1200 + som (bruikbaarTegoed p2026 genoeg)) :=
    belastbareWinst_gewone_ondernemer winst 1225 tegoed hw le_rfl ht
  refine ⟨?_, ?_⟩
  · rw [h1, h2, ← mul_sub, voorZoverMeerDan]
    congr 1
    generalize som (bruikbaarTegoed p2026 genoeg) = S at hs ⊢
    simp only [min_def, max_def]
    split_ifs <;> linarith
  · have h := gebruikt_of_bewaard p2026 kort ht
    rw [zelfstandigenaftrek_zonder_uren p2026 hu,
      show volledigeZelfstandigenaftrek p2026 kort = 0 from ite_eq_right hu, hb] at h
    linarith

/-- For a starter with a disability benefit, working one hour more can raise the belastbare winst
by up to € 7.575,021: at 1.224 hours he gets the startersaftrek bij arbeidsongeschiktheid, the first
time up to € 12.000, at 1.225 hours only the zelfstandigenaftrek with the startersaftrek, € 3.323.
The first time, the extra hour pays only with a profit below € 3.323 (art. 3.76, 3.78a lid 1 and
4). -/
theorem een_uur_meer_kost_bij_arbeidsongeschiktheid (winst : Euro) :
    let minder : Ondernemer :=
      { winst := winst, uren := 1224, onlangsBegonnen := true, arbeidsongeschikt := true }
    let meer : Ondernemer := { minder with uren := 1225 }
    belastbareWinst p2026 meer - belastbareWinst p2026 minder
      = pct 87.3 * (min 12000 (max 0 winst) - 3323) := by
  intro minder meer
  have hu : ¬ urencriterium minder := fun h => absurd h.1 (by norm_num [minder])
  have hu' : urencriterium meer := ⟨le_rfl, Or.inr rfl⟩
  have hst : rechtOpStartersaftrek meer := ⟨rfl, Nat.zero_le _, Bool.false_ne_true⟩
  have h1 : ondernemersaftrek p2026 minder = min 12000 (max 0 winst) := by
    rw [ondernemersaftrek_zonder_uren hu, stakingsaftrek_nul rfl, add_zero]
    unfold startersaftrekArbeidsongeschiktheid
    rw [ite_eq_left ⟨rfl, rfl, hu, ⟨show (800 : ℚ) ≤ 1224 by norm_num, Or.inr rfl⟩,
      Bool.false_ne_true, Bool.false_ne_true⟩]
    rfl
  have h2 : ondernemersaftrek p2026 meer = 3323 := by
    rw [ondernemersaftrek, zelfstandigenaftrek, verhoging_zonder_tegoed p2026 rfl,
      soAftrek_nul (by norm_num [meer, minder]), meewerkaftrek_nul (by norm_num [meer, minder]),
      arbeidsongeschiktheid_met_uren p2026 hu', stakingsaftrek_nul rfl,
      zelfstandigenaftrekVanHetJaar, ite_eq_left hst, volledigeZelfstandigenaftrek, ite_eq_left hst,
      ite_eq_left hu']
    norm_num [meer, minder, p2026]
  rw [belastbareWinst_sub meer minder rfl rfl, h1, h2]

/-- The 500th hour of S&O work is worth € 15.979 of deduction, whatever the profit: the S&O-aftrek
is a fixed amount that can turn a profit into a loss. For a starter with an S&O-verklaring in at
most two of the five years before it is € 23.975. The belastbare winst falls by € 13.949,667, for
such a starter by € 20.930,175 (art. 3.77 lid 1 and 2, 3.79a). -/
theorem vijfhonderdste_uur_speur_en_ontwikkelingswerk (o : Ondernemer) (hu : urencriterium o) :
    belastbareWinst p2026 { o with soUren := 499 } - belastbareWinst p2026 { o with soUren := 500 }
      = pct 87.3 * (15979 + if o.onlangsBegonnen ∧ o.jarenSoVerklaring ≤ 2
          ∧ ¬ o.geruislozeTerugkeer then 7996 else 0) := by
  have h499 : soAftrek p2026 { o with soUren := 499 } = 0 := soAftrek_nul (by norm_num)
  have h500 : soAftrek p2026 { o with soUren := 500 } = 15979 + if o.onlangsBegonnen
      ∧ o.jarenSoVerklaring ≤ 2 ∧ ¬ o.geruislozeTerugkeer then 7996 else 0 := by
    rw [soAftrek, ite_eq_left ⟨hu, le_refl _⟩]
    rfl
  have e1 : zelfstandigenaftrek p2026 { o with soUren := 499 }
      = zelfstandigenaftrek p2026 { o with soUren := 500 } := rfl
  have e2 : meewerkaftrek p2026 { o with soUren := 499 }
      = meewerkaftrek p2026 { o with soUren := 500 } := rfl
  have e3 : startersaftrekArbeidsongeschiktheid p2026 { o with soUren := 499 }
      = startersaftrekArbeidsongeschiktheid p2026 { o with soUren := 500 } := rfl
  have e4 : stakingsaftrek p2026 { o with soUren := 499 }
      = stakingsaftrek p2026 { o with soUren := 500 } := rfl
  rw [belastbareWinst_sub { o with soUren := 499 } { o with soUren := 500 } rfl rfl,
    ondernemersaftrek, ondernemersaftrek, h499, h500, e1, e2, e3, e4]
  ring

/-- From 1.225 to just under 1.750 hours, more unpaid work by the partner changes nothing; the
1.750th hour raises the meewerkaftrek from 3% to 4% of the whole profit of the businesses he or she
works in, so the belastbare winst falls by € 873 per € 100.000 of it. That a negative profit gives
nothing is a choice of the module; the law is silent (art. 3.78 lid 2 and 3). -/
theorem meewerkaftrek_springt_bij_1750_uur (o : Ondernemer) (hu : urencriterium o) {u v : ℚ}
    (hu1 : 1225 ≤ u) (huv : u ≤ v) (hv : v < 1750) :
    belastbareWinst p2026 { o with urenPartner := v }
        = belastbareWinst p2026 { o with urenPartner := u } ∧
      belastbareWinst p2026 { o with urenPartner := u }
          - belastbareWinst p2026 { o with urenPartner := 1750 }
        = pct 87.3 * (pct 1 * max 0 o.winstMetPartner) := by
  have m : ∀ w : ℚ, 1225 ≤ w → w < 1750 →
      meewerkaftrek p2026 { o with urenPartner := w } = pct 3 * max 0 o.winstMetPartner := by
    intro w h1 h2
    rw [meewerkaftrek, ite_eq_left hu, meewerkpercentage, ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h2]
    rfl
  have m4 : meewerkaftrek p2026 { o with urenPartner := 1750 }
      = pct 4 * max 0 o.winstMetPartner := by
    rw [meewerkaftrek, ite_eq_left hu, meewerkpercentage]
    norm_num [p2026]
  have verschil : ∀ w w' : ℚ, belastbareWinst p2026 { o with urenPartner := w }
      - belastbareWinst p2026 { o with urenPartner := w' }
      = pct 87.3 * (meewerkaftrek p2026 { o with urenPartner := w' }
        - meewerkaftrek p2026 { o with urenPartner := w }) := by
    intro w w'
    rw [belastbareWinst_sub { o with urenPartner := w } { o with urenPartner := w' } rfl rfl,
      ondernemersaftrek, ondernemersaftrek]
    have e1 : zelfstandigenaftrek p2026 { o with urenPartner := w }
        = zelfstandigenaftrek p2026 { o with urenPartner := w' } := rfl
    have e2 : soAftrek p2026 { o with urenPartner := w }
        = soAftrek p2026 { o with urenPartner := w' } := rfl
    have e3 : startersaftrekArbeidsongeschiktheid p2026 { o with urenPartner := w }
        = startersaftrekArbeidsongeschiktheid p2026 { o with urenPartner := w' } := rfl
    have e4 : stakingsaftrek p2026 { o with urenPartner := w }
        = stakingsaftrek p2026 { o with urenPartner := w' } := rfl
    rw [e1, e2, e3, e4]
    ring
  constructor
  · have := verschil v u
    rw [m v (by linarith) hv, m u hu1 (by linarith)] at this
    linarith
  · rw [verschil, m u hu1 (by linarith), m4]
    simp only [pct]
    ring

/-! ## 2. What a deduction is worth -/

/-- The rate correction of art. 2.10 lid 2 starts at a profit of € 78.426, whatever the deductions:
the belastbare winst plus the posten of lid 3 is exactly the profit. The correction is 11,94% of the
profit above € 78.426, and at most 11,94% of the posten. Holds when the profit after the
ondernemersaftrek is positive and there is no other box 1 income (art. 2.10 lid 2 and 3, 3.2,
3.79a). -/
theorem correctie_hangt_af_van_de_winst (o : Ondernemer) (ht : o.tegoedGeldig)
    (hn : 0 < winstNaOndernemersaftrek p2026 o) :
    let winst := o.winst + o.winstMedegerechtigde
    let correctie := Box1.tariefsaanpassing Box1.tarief2026 (belastbareWinst p2026 o) (posten o)
    belastbareWinst p2026 o + posten o = winst ∧
      (0 < correctie ↔ 78426 < winst) ∧
      correctie = pct 11.94 * min (voorZoverMeerDan winst 78426) (posten o) := by
  intro winst correctie
  obtain ⟨hs, hc⟩ := correctie_eq hn
  have hg : 0 < posten o := by
    rw [posten_eq hn]
    exact add_pos_of_nonneg_of_pos (ondernemersaftrek_nonneg ht)
      (mul_pos (by norm_num [p2026, pct]) hn)
  refine ⟨hs, ⟨fun h => ?_, fun h => ?_⟩, hc⟩
  · by_contra hle
    have h0 : correctie = 0 := by
      rw [show correctie = _ from hc, voorZoverMeerDan, max_eq_left (by linarith),
        min_eq_left hg.le, mul_zero]
    linarith
  · rw [show correctie = _ from hc]
    exact mul_pos (by norm_num [pct]) (lt_min (lt_max_of_lt_right (by linarith)) hg)

/-- In the top bracket an ondernemer's box 1 levy is 37,56% of his belastbare winst plus 11,94% of
his profit, minus € 10.068,7205. So the ondernemersaftrek saves 37,56 cents, not 49,50, per euro it
takes off the belastbare winst, and 32,79 cents per euro of deduction. An extra euro of profit as
ondernemer costs 44,73 cents as long as the ondernemersaftrek stays the same (art. 2.10 lid 1 to 3,
Wfsv art. 8 and 10). -/
theorem heffing_in_de_topschijf (o : Ondernemer) (ht : o.tegoedGeldig)
    (hn : 0 < winstNaOndernemersaftrek p2026 o) (hx : 78426 < belastbareWinst p2026 o) :
    heffing o = pct 37.56 * belastbareWinst p2026 o
      + pct 11.94 * (o.winst + o.winstMedegerechtigde) - 10068.7205 := by
  obtain ⟨hs, hc⟩ := correctie_eq hn
  have hg : 0 ≤ posten o := posten_nooit_negatief o 0 ht
  have h1 : min (voorZoverMeerDan (belastbareWinst p2026 o + posten o) 78426) (posten o)
      = posten o := min_eq_right (le_max_of_le_right (by linarith))
  have h2 : min (max 0 (belastbareWinst p2026 o)) 38883 = 38883 := by
    rw [max_eq_right (by linarith), min_eq_right (by linarith)]
  rw [heffing_eq, hc, MarginaleDruk.tariff_third_row hx, ← hs, h1, h2]
  norm_num [pct]
  ring

/-- The ondernemersaftrek never saves more than 37,56 cents of box 1 tax and premium per euro by
which it lowers the belastbare winst, at any profit: in the top bracket the correction of art. 2.10
lid 2 takes back 11,94 of the 49,50. Compares two ondernemers with the same profit and a positive
profit after the ondernemersaftrek; a KIA lowers the profit itself and is not covered
(`kia_of_zelfstandigenaftrek`). In the whole assessment the algemene heffingskorting can add up to
6,398 cents (`zelfstandigenaftrek_bespaart_hoogstens_460`) (art. 2.10, Wfsv art. 10). -/
theorem aftrek_bespaart_hoogstens_3756 (o o' : Ondernemer) (ht : o.tegoedGeldig)
    (hS : o'.winst + o'.winstMedegerechtigde = o.winst + o.winstMedegerechtigde)
    (hn : 0 < winstNaOndernemersaftrek p2026 o) (hn' : 0 < winstNaOndernemersaftrek p2026 o')
    (hx : belastbareWinst p2026 o' ≤ belastbareWinst p2026 o) :
    heffing o - heffing o' ≤ pct 37.56 * (belastbareWinst p2026 o - belastbareWinst p2026 o') := by
  obtain ⟨hs, hc⟩ := correctie_eq hn
  obtain ⟨hs', hc'⟩ := correctie_eq hn'
  have hg : 0 ≤ posten o := posten_nooit_negatief o 0 ht
  have e : posten o = o.winst + o.winstMedegerechtigde - belastbareWinst p2026 o := by linarith
  have e' : posten o' = o.winst + o.winstMedegerechtigde - belastbareWinst p2026 o' := by linarith
  rw [heffing_eq, heffing_eq, hc, hc', hS, e, e']
  exact helling_hoogstens_3756 hx (by linarith)

/-- In the whole 2026 assessment the zelfstandigenaftrek of € 1.200 (1.225 hours instead of 1.224)
saves nothing at a profit of € 10.000, where the credits already cover the tax, € 374,52 at
€ 30.000, € 460,50 at € 60.000 and € 393,48 at € 100.000 and € 150.000: most at a middle profit,
where the algemene heffingskorting rises too, and at the top not the € 594 of 49,50% (art. 2.10,
3.76, 3.79a, 8.8, 8.10, 8.11). -/
theorem waarde_zelfstandigenaftrek_in_de_aanslag :
    verschuldigdBij 10000 1224 - verschuldigdBij 10000 1225 = 0 ∧
      verschuldigdBij 30000 1224 - verschuldigdBij 30000 1225 = 374.517 ∧
      verschuldigdBij 60000 1224 - verschuldigdBij 60000 1225 = 460.504008 ∧
      verschuldigdBij 100000 1224 - verschuldigdBij 100000 1225 = 393.47856 ∧
      verschuldigdBij 150000 1224 - verschuldigdBij 150000 1225 = 393.47856 := by
  decide +kernel

/-- For someone with only profit the zelfstandigenaftrek of € 1.200 saves at most € 460,50 in 2026,
whatever the profit: at most 37,56 cents of box 1 levy per euro it takes off the belastbare winst,
plus at most 6,398 cents of algemene heffingskorting. A profit of € 60.000 gives exactly that
(`waarde_zelfstandigenaftrek_in_de_aanslag`) (art. 2.10, 3.76, 3.79a, 8.8, 8.10). -/
theorem zelfstandigenaftrek_bespaart_hoogstens_460 (winst : Euro) :
    verschuldigdBij winst 1224 - verschuldigdBij winst 1225 ≤ 460.504008 := by
  unfold verschuldigdBij
  rw [verschuldigd_aangifte, verschuldigd_aangifte]
  set o : Ondernemer := { winst := winst, uren := 1224 } with ho
  set o' : Ondernemer := { winst := winst, uren := 1225 } with ho'
  have hu : ¬ urencriterium o := fun h => absurd h.1 (by norm_num [o])
  have hOA : ondernemersaftrek p2026 o = 0 := by
    rw [ondernemersaftrek_zonder_uren hu, stakingsaftrek_nul rfl, add_zero]
    exact ite_eq_right fun hc => Bool.false_ne_true hc.1
  have hbw : belastbareWinst p2026 o = pct 87.3 * winst := by
    rw [belastbareWinst_eq, hOA]
    simp [o]
  rcases le_or_gt winst 1200 with h | h
  · -- Up to € 1.200 of profit the levy is below the algemene heffingskorting: nothing is due.
    have hp : posten o ≤ pct 12.7 * max 0 winst := by
      by_cases h0 : 0 < winstNaOndernemersaftrek p2026 o
      · rw [posten_eq h0, hOA, zero_add, mkbWinstvrijstelling, winstNaOndernemersaftrek, hOA,
          sub_zero]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num [p2026, pct])
      · have h1 : posten o = 0 := by
          unfold posten Box1.somGrondslagverminderendePosten grondslagverminderendePosten
          simp [h0, hOA]
        rw [h1]
        exact mul_nonneg (by norm_num [pct]) (le_max_left _ _)
    have hT : T (belastbareWinst p2026 o) ≤ pct 8.10 * max 0 (belastbareWinst p2026 o) := by
      rcases le_or_gt (belastbareWinst p2026 o) 0 with h0 | h0
      · rw [MarginaleDruk.tariff_nonpositive h0, max_eq_left h0, mul_zero]
      · rw [MarginaleDruk.tariff_first_row h0.le (by rw [hbw]; unfold pct; linarith),
          max_eq_right h0.le]
    have hc : Box1.tariefsaanpassing Box1.tarief2026 (belastbareWinst p2026 o) (posten o)
        ≤ pct 11.94 * posten o := min_le_right _ _
    have hP := min_le_left (max 0 (belastbareWinst p2026 o)) 38883
    have hm : max 0 (belastbareWinst p2026 o) ≤ 1047.6 :=
      max_le (by norm_num) (by rw [hbw]; unfold pct; linarith)
    have hw : max 0 winst ≤ 1200 := max_le (by norm_num) h
    have hH : heffing o ≤ 3115 := by
      rw [heffing_eq]
      simp only [pct] at hp hT hc ⊢
      linarith
    have hA := MarginaleDruk.ahk_full (show belastbareWinst p2026 o ≤ 29736 by
      linarith [le_max_right 0 (belastbareWinst p2026 o)])
    have hK := arbeidskorting_nonneg winst
    rw [max_eq_left (by linarith)]
    linarith [le_max_left 0 (heffing o' - (AHK (belastbareWinst p2026 o') + AK winst))]
  · have hbw' : belastbareWinst p2026 o' = pct 87.3 * (winst - 1200) := by
      have h1 : belastbareWinst p2026 o'
          = pct 87.3 * voorZoverMeerDan winst (1200 + som (bruikbaarTegoed p2026 o')) :=
        belastbareWinst_gewone_ondernemer winst 1225 [] (by linarith) le_rfl (by simp)
      rw [h1, show som (bruikbaarTegoed p2026 o') = 0 from rfl, add_zero, voorZoverMeerDan,
        max_eq_right (by linarith)]
    have hOA' : ondernemersaftrek p2026 o' = 1200 := by
      have h1 : pct 87.3 * (winst - 1200)
          = pct 87.3 * (winst - ondernemersaftrek p2026 o') + 0 := by
        rw [← hbw']
        exact belastbareWinst_eq o'
      simp only [pct] at h1
      linarith
    have hx : belastbareWinst p2026 o' ≤ belastbareWinst p2026 o := by
      rw [hbw, hbw']
      simp only [pct]
      linarith
    have hn : 0 < winstNaOndernemersaftrek p2026 o := by
      rw [winstNaOndernemersaftrek, hOA]
      exact (by linarith : (0 : ℚ) < winst - 0)
    have hn' : 0 < winstNaOndernemersaftrek p2026 o' := by
      rw [winstNaOndernemersaftrek, hOA']
      exact (by linarith : (0 : ℚ) < winst - 1200)
    have hH := aftrek_bespaart_hoogstens_3756 o o' (by simp [Ondernemer.tegoedGeldig, o]) rfl hn hn'
      hx
    have hA := MarginaleDruk.ahk_drop_le hx
    have hd : belastbareWinst p2026 o - belastbareWinst p2026 o' = 1047.6 := by
      rw [hbw, hbw']
      simp only [pct]
      linarith
    rw [hd] at hH hA
    simp only [pct] at hH hA
    simp only [max_def]
    split_ifs <;> linarith

/-- Which saves more, a KIA or a zelfstandigenaftrek of € 1.200, depends on the profit: the KIA
saves € 351,12 against € 374,52 at € 30.000, but € 614,88 against € 393,48 at € 100.000 and € 536,76
at € 150.000. A KIA lowers the profit itself, so it is written as a profit € 1.200 lower. That
lowers the arbeidsinkomen too: it costs arbeidskorting up to about € 45.589 of profit and gives some
back above € 45.592. And a KIA is no grondslagverminderende post, so the correction of art. 2.10 lid
2 falls with it (art. 2.10 lid 3, 3.40, 3.41, 8.1 lid 1 e, 8.11). -/
theorem kia_of_zelfstandigenaftrek :
    verschuldigdBij 30000 1225 - verschuldigdBij 28800 1225 = 351.117 ∧
      verschuldigdBij 100000 1225 - verschuldigdBij 98800 1225 = 614.87856 ∧
      verschuldigdBij 150000 1225 - verschuldigdBij 148800 1225 = 536.75856 := by
  decide +kernel

/-! ## 3. Investments and sales -/

/-- Spreading investments over two years can double the KIA: a total between € 2.900 and € 70.602 in
2025 and one between € 2.900 and € 71.683 in 2026 each get 28%, while both in 2026 get at most
€ 20.072. Orders of € 70.602 in 2025 and € 71.683 in 2026 give € 39.839,80, the same orders in 2026
alone € 19.350,85. The year of the order counts (art. 3.41 lid 2 for 2025 and 2026, 3.43). -/
theorem kia_twee_jaren_kan_dubbel {a b : Euro} (ha : 2900 < a) (ha' : a ≤ 70602) (hb : 2900 < b)
    (hb' : b ≤ 71683) :
    kiaVolgensTabel kia2025 a + kiaVolgensTabel kia2026 b = pct 28 * (a + b) ∧
      kiaVolgensTabel kia2026 (a + b) ≤ 20072 ∧
      kiaVolgensTabel kia2025 70602 + kiaVolgensTabel kia2026 71683 = 39839.8 ∧
      kiaVolgensTabel kia2026 (70602 + 71683) = 19350.8516 := by
  have h1 : kiaVolgensTabel kia2025 a = pct 28 * a := by
    unfold kiaVolgensTabel
    split_ifs <;> norm_num [kia2025, pct] at * <;> linarith
  have h2 : kiaVolgensTabel kia2026 b = pct 28 * b := by
    unfold kiaVolgensTabel
    split_ifs <;> norm_num [kia2026, pct] at * <;> linarith
  refine ⟨?_, (kia_hoogstens_20072 _).2, by decide +kernel, by decide +kernel⟩
  rw [h1, h2]
  ring

/-- Small investments gain from bundling: € 2.900 in 2025 and € 2.900 in 2026 give no KIA, € 5.800
in 2026 gives € 1.624. And an asset of € 449 does not count at all, so next to € 2.500 of other
assets it gives nothing, while one of € 450 brings € 826 (art. 3.41 lid 2, 3.45 lid 2 b). -/
theorem kia_kleine_investeringen_bundelen :
    kiaVolgensTabel kia2025 2900 + kiaVolgensTabel kia2026 2900 = 0 ∧
      kiaVolgensTabel kia2026 5800 = 1624 ∧
      kiaVolgensTabel kia2026 (investeringsbedrag p2026.kiaMinimumPerMiddel [2500, 449]) = 0 ∧
      kiaVolgensTabel kia2026 (investeringsbedrag p2026.kiaMinimumPerMiddel [2500, 450]) = 826 := by
  decide +kernel

/-- Selling one good within five years, as the only sale of the year, takes nothing back up to a
price of € 2.900 and the whole percentage above it: selling for € 2.901 instead of € 2.900 adds
€ 812,28 to the profit when 28% KIA was taken. The € 2.900 is that of the year of sale, a choice of
the module: for a good bought in 2022 to 2024, art. 3.51 can also mean the lower threshold of that
year (art. 3.47 lid 1 and 2, 3.51). -/
theorem desinvestering_drempel_is_een_sprong (d : Desinvestering)
    (hj : 2026 < d.investeringsjaar + 5) :
    desinvesteringsbijtelling p2026 [d]
      = if d.overdrachtsprijs ≤ 2900 then 0
        else d.percentage * min d.overdrachtsprijs d.investering := by
  unfold desinvesteringsbijtelling Desinvestering.bijtelling
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [show p2026.desinvesteringsdrempel = 2900 from rfl, show p2026.jaar = 2026 from rfl,
    ite_eq_left hj]
  by_cases h : d.overdrachtsprijs ≤ 2900
  · rw [ite_eq_right (not_lt.mpr h), ite_eq_left h]
  · rw [ite_eq_left (not_le.mp h), ite_eq_right h]

/-- Two goods of € 2.000 sold in one year take back € 1.120 (28% KIA); one of them alone takes back
nothing, so selling them in separate years can avoid it. Under the module's choice a sale after
the five years still counts towards the € 2.900: it makes a sale of € 100 take back € 28
(art. 3.47 lid 1 and 2). -/
theorem desinvestering_spreiden :
    desinvesteringsbijtelling p2026 [⟨2025, 2000, 5000, pct 28⟩, ⟨2026, 2000, 5000, pct 28⟩]
        = 1120 ∧
      desinvesteringsbijtelling p2026 [⟨2025, 2000, 5000, pct 28⟩] = 0 ∧
      desinvesteringsbijtelling p2026 [⟨2020, 3000, 5000, pct 28⟩, ⟨2025, 100, 5000, pct 28⟩]
        = 28 := by
  decide +kernel

/-- Waiting one year can avoid the whole desinvesteringsbijtelling: a sale above the threshold in
the fourth calendar year after the investment year takes back the percentage of the price (at most
of the investment), the same sale one year later nothing (art. 3.47 lid 2). -/
theorem desinvestering_na_vijf_jaar_niets (p : Parameters) (d : Desinvestering)
    (h : p.desinvesteringsdrempel < d.overdrachtsprijs) :
    desinvesteringsbijtelling { p with jaar := d.investeringsjaar + 4 } [d]
        = d.percentage * min d.overdrachtsprijs d.investering ∧
      desinvesteringsbijtelling { p with jaar := d.investeringsjaar + 5 } [d] = 0 := by
  simp [desinvesteringsbijtelling, Desinvestering.bijtelling, h]

/-! ## 4. Unused zelfstandigenaftrek -/

/-- Having the AOW age on 1 January halves only the zelfstandigenaftrek of the year itself: the
unused amounts of earlier years still count in full. For someone who is no starter, with a profit of
at least € 1.200 plus those amounts, the belastbare winst is € 523,80 higher than below the AOW age,
however large those amounts are (art. 3.76 lid 4 and 7). -/
theorem aow_leeftijd_halveert_alleen_het_jaarbedrag (winst : Euro) (tegoed : List Jaarbedrag)
    (ht : ∀ t ∈ tegoed, 0 ≤ t.bedrag)
    (hw : 1200 + som (bruikbaarTegoed p2026 { winst := winst, uren := 1225, tegoed := tegoed })
      ≤ winst) :
    belastbareWinst p2026
        { winst := winst, uren := 1225, aowBijBegin := true, tegoed := tegoed }
      - belastbareWinst p2026 { winst := winst, uren := 1225, tegoed := tegoed } = 523.8 := by
  set oud : Ondernemer :=
    { winst := winst, uren := 1225, aowBijBegin := true, tegoed := tegoed } with houd
  set jong : Ondernemer := { winst := winst, uren := 1225, tegoed := tegoed } with hjong
  have hb : bruikbaarTegoed p2026 oud = bruikbaarTegoed p2026 jong := rfl
  have hs : 0 ≤ som (bruikbaarTegoed p2026 jong) := som_bruikbaarTegoed_nonneg p2026 ht
  have hu : urencriterium oud := ⟨le_rfl, Or.inl (by norm_num [oud])⟩
  have hst : ¬ rechtOpStartersaftrek oud := fun h => Bool.false_ne_true h.1
  have hV : volledigeZelfstandigenaftrek p2026 oud = 600 := by
    simp only [volledigeZelfstandigenaftrek, ite_eq_left hu, ite_eq_right hst]
    norm_num [oud, p2026, pct]
  have hZ : zelfstandigenaftrekVanHetJaar p2026 oud = 600 := by
    rw [zelfstandigenaftrekVanHetJaar, ite_eq_right hst, hV]
    exact min_eq_left (le_max_of_le_right (by linarith : (600 : ℚ) ≤ winst))
  have hT : verhogingUitTegoed p2026 oud = som (bruikbaarTegoed p2026 jong) := by
    rw [verhogingUitTegoed, ite_eq_left hu, hZ, hb]
    exact min_eq_left (le_max_of_le_right (by linarith : _ ≤ winst - 600))
  have hOA : ondernemersaftrek p2026 oud = 600 + som (bruikbaarTegoed p2026 jong) := by
    rw [ondernemersaftrek, zelfstandigenaftrek, hZ, hT, soAftrek_nul (by norm_num [oud]),
      meewerkaftrek_nul (by norm_num [oud]), arbeidsongeschiktheid_met_uren p2026 hu,
      stakingsaftrek_nul rfl]
    ring
  have hj : belastbareWinst p2026 jong
      = pct 87.3 * voorZoverMeerDan winst (1200 + som (bruikbaarTegoed p2026 jong)) :=
    belastbareWinst_gewone_ondernemer winst 1225 tegoed (by linarith) le_rfl ht
  rw [belastbareWinst_eq oud, hOA, hj, voorZoverMeerDan, max_eq_right (by linarith)]
  show pct 87.3 * (winst - (600 + _)) + 0 - _ = _
  norm_num [pct]
  ring

/-- An unused zelfstandigenaftrek of one earlier year is still used in the ninth year after it, as
far as the profit allows, and is gone in the tenth, whatever the profit. For someone who makes the
1.225 hours (art. 3.76 lid 7). -/
theorem tegoed_vervalt_na_negen_jaar (p : Parameters) (o : Ondernemer) (t : ℕ) (a : Euro)
    (hu : urencriterium o) (ht : o.tegoed = [⟨t, a⟩]) :
    (p.jaar = t + 9 → verhogingUitTegoed p o
        = min a (voorZoverMeerDan o.winst (zelfstandigenaftrekVanHetJaar p o))) ∧
      (p.jaar = t + 10 → verhogingUitTegoed p o = 0) := by
  unfold verhogingUitTegoed bruikbaarTegoed
  rw [ite_eq_left hu, ht]
  constructor
  · intro hj
    rw [List.filter_cons_of_pos (by simp [hj]), List.filter_nil]
    simp [som]
  · intro hj
    rw [List.filter_cons_of_neg (by simp [hj]), List.filter_nil]
    exact min_eq_left (le_max_left _ _)

end NlTax.Theorems.Winst
