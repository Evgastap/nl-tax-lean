import NlTax.Box1.Verliezen
import NlTax.Inkomstenbelasting

/-!
# Box 1 losses: official worked examples, checked by the Lean kernel

V01 to V17 and D1 to D5 are the numbers of `(working notes, not published)`, which holds the
full quotes. V examples come from official sources; D examples are the notes' own arithmetic. An
amount the source does not print is marked "derived". All amounts are exact: every source uses
whole euros and nothing had to be rounded. Old cases also use `p2026`: the older texts quoted in the
rulings have three years back too, and V07 itself gives its losses of 2002 to 2004 nine years.

## Sources
* Belastingdienst, "Verlies uit onderneming" (V01)
* Gerechtshof Arnhem-Leeuwarden 19 April 2017, ECLI:NL:GHARL:2017:3301 (V02 to V04)
* Gerechtshof Arnhem-Leeuwarden 4 October 2017, ECLI:NL:GHARL:2017:8757 (V05, V06)
* Rechtbank Noord-Holland 12 September 2018, ECLI:NL:RBNHO:2018:8035 (V07)
* HR 11 November 2016, ECLI:NL:HR:2016:2561 (V08); HR 12 June 2026, ECLI:NL:HR:2026:913 (V09);
  Rechtbank Haarlem 31 May 2007, ECLI:NL:RBHAA:2007:BH2767 (V10)
* Memorie van toelichting Wet IB 2001, Kamerstuk 26 727, nr. 3 (V11, V13)
* Belastingdienst, Fiscale informatie 2026, 25.3 (the window of 2026)
* Kennisgroep KG:011:2023:14 (V17)

## Not reproduced, with the reason
* V06, the loss left of 4.674: the printed figures give 13.374 - 4.037 - 4.567 = 4.770. The ruling
  prints no income for 2010 and 2011; a use of 96 there would explain the gap.
* V08, V09 and V10: the rulings do not print the incomes of the earlier years. Only the reach of
  the loss is checked. The claims on a partner's payout (V04, V06, V08) are art. 8.9, which this
  module leaves out.
* V12 (income f 70.000 and loss f 20.000 inside 2002, together f 50.000): netting inside one year
  comes before this module (art. 3.1 lid 2), and the case is about non-residents.
* V14 (Fiscale informatie 2026, 6.5.3, kwijtscheldingswinst): belongs to the winst rules (art. 3.13
  lid 1 a), which need the losses of this module as input.
* V15 (Nota 26 727, nr. 7): explains a rule that was not adopted, a persoonsgebonden aftrek that
  goes back to earlier years.
* V16 (Fiscale informatie 2026, 8.4.3, niet gerealiseerde zelfstandigenaftrek): belongs to the
  winst rules (art. 3.76), not to the losses. The printed 2.740 for 2025 is also wrong: the statute
  has € 2.470 (art. 3.76 lid 2), so the balance is 3.220 and not 3.490.
* D3 (MKB-winstvrijstelling on a loss): belongs to the winst rules (art. 3.79a).
* No official example was found of a loss with a full 2026 computation of tax and credits. D4 does
  that computation.
-/

namespace NlTax.Box1.Verliezen.Tests

open NlTax NlTax.Box1 NlTax.Box1.Verliezen

/-! ## The loss of a year -/

/-- V01: «Hebt u bijvoorbeeld een ondernemingsverlies van € 15.000 en looninkomsten van € 10.000,
dan is uw totale verlies uit werk en woning € 5.000.» Derived: all 5.000 is ondernemingsverlies. -/
theorem v01_verlies_na_loon :
    verliesUitWerkEnWoning (10000 - 15000) = 5000 ∧
      ondernemingsverlies (-15000) (10000 - 15000) = 5000 := by decide +kernel

-- Ours: a business loss of 3.000 next to an own-home loss of 2.000, and a business profit next to a
-- larger own-home loss: only the business part is ondernemingsverlies.
example : ondernemingsverlies (-3000) (-5000) = 3000 ∧ ondernemingsverlies 1000 (-5000) = 0 := by
  decide +kernel

/-! ## The years -/

-- Fiscale informatie 2026, 25.3: «In de aangifte inkomstenbelasting 2026 worden dus verliezen
-- verrekend uit de periode 2017 tot en met 2025.» The 2024, 2025 and 2027 editions print 2015-2023,
-- 2016-2024 and 2018-2026. See `verliesjaren_voor_inkomen_2026`.
example (v : ℕ) : v < 2026 ∧ binnenTermijn p2026 v 2026 ↔ 2017 ≤ v ∧ v ≤ 2025 := by
  simp only [binnenTermijn, p2026]; omega
example (v : ℕ) : v < 2024 ∧ binnenTermijn p2026 v 2024 ↔ 2015 ≤ v ∧ v ≤ 2023 := by
  simp only [binnenTermijn, p2026]; omega
example (v : ℕ) : v < 2025 ∧ binnenTermijn p2025 v 2025 ↔ 2016 ≤ v ∧ v ≤ 2024 := by
  simp only [binnenTermijn, p2025]; omega
example (v : ℕ) : v < 2027 ∧ binnenTermijn p2026 v 2027 ↔ 2018 ≤ v ∧ v ≤ 2026 := by
  simp only [binnenTermijn, p2026]; omega

-- V08: a loss of 2011 goes back to 2008. V09: a loss of 2018 (3.802) goes back to 2015. V10: a loss
-- of 2002 (14.464) goes back to 1999. One year earlier is out of reach.
example : binnenTermijn p2026 2011 2008 ∧ binnenTermijn p2026 2018 2015 ∧
    binnenTermijn p2026 2002 1999 ∧ ¬ binnenTermijn p2026 2011 2007 := by decide

/-! ## Back -/

/-- V02 and V03: incomes 2002 18.040, 2003 18.788 and 2004 15.957 (derived: 9.933 + 6.024). «Dit
verlies is als volgt verrekend met de belastbare inkomens van belanghebbende over de jaren: 2002
(€ 18.040), 2003 (€ 18.788) en 2004 (€ 9.933).» That is the loss of 2005, 46.761. Of the loss of
2006, 49.783, only 6.024 fits in 2004, and 43.759 is carried forward. -/
theorem v02_v03_drie_jaar_terug :
    let stand2004 : Verliesstand := ⟨2004, [⟨2002, 18040⟩, ⟨2003, 18788⟩, ⟨2004, 15957⟩], []⟩
    let r2005 := verrekenJaar p2026 stand2004 (-46761)
    let r2006 := verrekenJaar p2026 r2005.stand (-49783)
    r2005.achterwaarts = [⟨2002, 18040⟩, ⟨2003, 18788⟩, ⟨2004, 9933⟩] ∧
      r2005.stand.openInkomens = [⟨2002, 0⟩, ⟨2003, 0⟩, ⟨2004, 6024⟩] ∧
      r2006.achterwaarts = [⟨2003, 0⟩, ⟨2004, 6024⟩] ∧
      r2006.stand.verliezen = [⟨2005, 0⟩, ⟨2006, 43759⟩] := by
  decide +kernel

/-- V05 and V06: the loss of 2012, 13.374, takes the whole income of 2009, 4.037, and then the whole
income of 2013, 4.567. The incomes of 2010 and 2011 are not in the ruling (filler nil). With these
figures 4.770 is left (derived); the ruling prints 4.674, see the header. -/
theorem v05_v06_terug_en_vooruit :
    let r2012 := verrekenJaar p2026 ⟨2011, [⟨2009, 4037⟩, ⟨2010, 0⟩, ⟨2011, 0⟩], []⟩ (-13374)
    let r2013 := verrekenJaar p2026 r2012.stand 4567
    r2012.achterwaarts = [⟨2009, 4037⟩, ⟨2010, 0⟩, ⟨2011, 0⟩] ∧
      r2013.verrekend = 4567 ∧ belastbaarInkomen 4567 r2013.verrekend = 0 ∧
      r2013.stand.verliezen = [⟨2012, 4770⟩] := by
  decide +kernel

-- V11 (guilders): loss of 2004 f 20.000, income of 2001 f 100.000. «Op grond van artikel 3.12.2,
-- eerste en tweede lid, wordt het verlies ad f 20 000 verrekend met het inkomen uit werk en woning
-- in 2001.» Derived: f 80.000 stays.
example :
    let r := verrekenJaar p2026 ⟨2003, [⟨2001, 100000⟩], []⟩ (-20000)
    r.achterwaarts = [⟨2001, 20000⟩] ∧ r.stand.openInkomens = [⟨2001, 80000⟩] := by
  decide +kernel

-- D2: a loss of 2026 of 50.000. It empties 2023, 2024 and 2025, cannot reach 2022, and 15.000 is
-- carried forward.
example :
    let r := verrekenJaar p2026
      ⟨2025, [⟨2022, 8000⟩, ⟨2023, 10000⟩, ⟨2024, 20000⟩, ⟨2025, 5000⟩], []⟩ (-50000)
    r.achterwaarts = [⟨2023, 10000⟩, ⟨2024, 20000⟩, ⟨2025, 5000⟩] ∧
      r.stand.verliezen = [⟨2026, 15000⟩] := by
  decide +kernel

/-! ## Forward -/

/-- The losses of V07 at the end of 2004. The 19.666 open at the start of 2000 is booked as a loss
of 1999 (filler: the ruling gives no year). -/
@[modelkeuze "testinvoer V07, ECLI:NL:RBNHO:2018:8035"]
def verliezenV07 : List Jaarbedrag :=
  [⟨1999, 19666⟩, ⟨2000, 45399⟩, ⟨2001, 19021⟩, ⟨2002, 26302⟩, ⟨2003, 515941⟩, ⟨2004, 1762⟩]

/-- The set-off of V07 for 2005 to 2015. The incomes of 2005 and 2006 are 74.201 together
(derived; the split is a filler and does not matter) and 2014 is not in the ruling (filler nil). -/
@[modelkeuze "testinvoer V07, ECLI:NL:RBNHO:2018:8035"]
def jarenV07 : List Jaarverrekening :=
  verrekenJaren p2026 ⟨2004, [], verliezenV07⟩
    [74201, 0, 21629, 0, 0, 0, 0, 0, 36522, 0, 39446]

/-- V07: losses of 628.091 in all. After the income of 2007, 21.629 (place 2 in the list), there is
532.261 left: 14.558 of 2002, 515.941 of 2003 and 1.762 of 2004. Then five nil years let the
losses of 2002 and 2003 expire: «Op dat moment is het enige, nog niet verdampte, verrekenbare
verlies het uit 2004 overgebleven verrekenbare verlies van € 1.762.» So 2013 uses 1.762 and 2015
nothing. -/
theorem v07_oudste_eerst_en_verdampen :
    som verliezenV07 = 628091 ∧
      jarenV07.map Jaarverrekening.verrekend =
        [74201, 0, 21629, 0, 0, 0, 0, 0, 1762, 0, 0] ∧
      jarenV07[2]?.map (fun r => som r.stand.verliezen) = some 532261 ∧
      jarenV07[2]?.map (fun r => r.stand.verliezen) =
        some [⟨1999, 0⟩, ⟨2000, 0⟩, ⟨2001, 0⟩, ⟨2002, 14558⟩, ⟨2003, 515941⟩, ⟨2004, 1762⟩] := by
  decide +kernel

/-- V17, figures of a company put through the box 1 rules: loss 2020 1.300.000, profit 2021
4.000.000, loss 2022 5.500.000. KG:011:2023:14 leaves 1.500.000 of 2021 taxed, because company tax
limits the set-off to € 1.000.000 plus 50%. Box 1 has no such limit (derived): 1.300.000 and
2.700.000 bring 2021 to nil, and 2.800.000 of 2022 goes forward. -/
theorem v17_geen_jaarmaximum :
    (verrekenJaren p2026 ⟨2019, [], []⟩ [-1300000, 4000000, -5500000]).map
        (fun r => (r.gebruikt, r.achterwaarts, r.stand.verliezen)) =
      [([], [], [⟨2020, 1300000⟩]),
        ([⟨2020, 1300000⟩], [], [⟨2020, 0⟩]),
        ([], [⟨2021, 2700000⟩], [⟨2020, 0⟩, ⟨2022, 2800000⟩])] := by
  decide +kernel

-- D1: income of 2026 of 5.000, losses of 2016 (1.000), 2017 (3.000) and 2020 (4.000). The 2016 loss
-- has expired; 2017 goes first, then 2.000 of 2020.
example :
    let r := verrekenJaar p2026 ⟨2025, [], [⟨2016, 1000⟩, ⟨2017, 3000⟩, ⟨2020, 4000⟩]⟩ 5000
    r.gebruikt = [⟨2017, 3000⟩, ⟨2020, 2000⟩] ∧
      r.stand.openInkomens = [⟨2026, 0⟩] ∧ r.stand.verliezen = [⟨2017, 0⟩, ⟨2020, 2000⟩] := by
  decide +kernel

/-! ## Next to other rules of box 1 -/

-- V13: winst 30.000, te conserveren inkomen 70.000, old losses 100.000. The caller passes the
-- income without the conserved part (art. 3.149): 30.000 is set off and 70.000 of losses is left.
-- The whole income of 100.000 then gives a belastbaar inkomen of 70.000, and the example's own
-- table (35% up to € 25.000, 45% above) a tax of 29.000.
example :
    let r := verrekenJaar p2026 ⟨2025, [], [⟨2024, 100000⟩]⟩ 30000
    r.verrekend = 30000 ∧ som r.stand.verliezen = 70000 ∧
      belastbaarInkomen (30000 + 70000) r.verrekend = 70000 ∧
      pct 35 * 25000 + pct 45 * voorZoverMeerDan 70000 25000 = 29000 := by
  decide +kernel

/-- The persoonsgebonden aftrek goes first and cannot make a loss (art. 6.2 lid 1), checked on the
whole assessment. Income 10.000, aftrek 6.000, old loss 10.000: 4.000 of the loss is used and 6.000
stays (derived). With a negative income of 2.000 the loss is 2.000, whatever the aftrek. -/
theorem persoonsgebonden_aftrek_voor_verlies :
    let inkomen (x : Euro) := Inkomstenbelasting.inkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := 0, persoonsgebondenAftrek := 6000 }
    let r := verrekenJaar p2026 ⟨2025, [], [⟨2024, 10000⟩]⟩ (inkomen 10000)
    r.verrekend = 4000 ∧ r.stand.verliezen = [⟨2024, 6000⟩] ∧
      verliesUitWerkEnWoning (inkomen (-2000)) = 2000 := by
  decide +kernel

/-! ## The credits after set-off -/

/-- V04, the year 2004: credits of 2.738 in all. With a levy of 2.020 «(€ 2.738, doch maximaal de
verschuldigde IB/PVV) € 2.020» is used and 718 is left over. The second loss brings the levy to nil:
no credit is used, nothing was due before or after, so the loss of 6.024 saved nothing. The levy of
2.020 is the ruling's; the 2004 rates are not in the model. -/
theorem v04_korting_na_verrekening (p : Heffingskortingen.Parameters)
    (q : Heffingskortingen.Persoon)
    (hk : Heffingskortingen.gecombineerdeHeffingskortingVoorMaximum p q = 2738) :
    Heffingskortingen.gecombineerdeHeffingskorting p q 2020 = 2020 ∧
      (2738 : Euro) - Heffingskortingen.gecombineerdeHeffingskorting p q 2020 = 718 ∧
      Heffingskortingen.gecombineerdeHeffingskorting p q 0 = 0 ∧
      belastingvoordeel p q 2020 0 = 0 := by
  refine ⟨?_, ?_, ?_, geen_voordeel_als_korting_groter p q (by norm_num) (by rw [hk]; norm_num)⟩ <;>
    norm_num [Heffingskortingen.gecombineerdeHeffingskorting, hk]

-- V06, the year 2013: credits of 3.061. Before set-off the levy is 1.858, so 1.203 of credit is
-- left over; after it only the box 3 tax of 169 is left, the credit used is 169 and nothing is due.
example (p : Heffingskortingen.Parameters) (q : Heffingskortingen.Persoon)
    (hk : Heffingskortingen.gecombineerdeHeffingskortingVoorMaximum p q = 3061) :
    (3061 : Euro) - Heffingskortingen.gecombineerdeHeffingskorting p q 1858 = 1203 ∧
      Heffingskortingen.gecombineerdeHeffingskorting p q 169 = 169 ∧
      Heffingskortingen.verschuldigd p q 169 = 0 := by
  norm_num [Heffingskortingen.verschuldigd, Heffingskortingen.gecombineerdeHeffingskorting, hk]

/-- The person of D4: income of 40.000 in 2026 that is not arbeidsinkomen, below AOW age, with
losses set off against it. -/
@[modelkeuze "testinvoer D4"]
def aangifteD4 (teVerrekenenVerliezen : Euro) : Inkomstenbelasting.Aangifte :=
  { overigInkomenWerkEnWoning := 40000, arbeidsinkomen := 0, teVerrekenenVerliezen }

/-- D4 (derived): an old loss of nil, 15.000, 39.000 or 60.000 against an income of 40.000 in 2026.
The loss of 60.000 uses 40.000 and leaves 20.000. Due: 11.861,38542, then 6.479,19072, then nil
twice. Going from 39.000 to 40.000 saves nothing: the credits already covered that tax. -/
theorem d4_verlies_en_heffingskorting :
    let verrekend (verlies : Euro) :=
      (verrekenJaar p2026 ⟨2025, [], [⟨2024, verlies⟩]⟩ 40000).verrekend
    let verschuldigd (verlies : Euro) :=
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026 (aangifteD4 (verrekend verlies))
    [0, 15000, 39000, 60000].map verrekend = [0, 15000, 39000, 40000] ∧
      [0, 15000, 39000, 60000].map verschuldigd = [11861.38542, 6479.19072, 0, 0] := by
  decide +kernel

/-- D4, the saving (derived): 39.000 of loss lowers the levy by 13.962,1947 but saves only
11.861,38542. The other 2.100,80928 is credit that is lost. -/
theorem d4_voordeel_kleiner_dan_heffing :
    let j := Inkomstenbelasting.jaar2026
    let zonder := Inkomstenbelasting.gecombineerdeInkomensheffing j (aangifteD4 0)
    let met := Inkomstenbelasting.gecombineerdeInkomensheffing j (aangifteD4 39000)
    let q := Inkomstenbelasting.persoon j (aangifteD4 0)
    zonder - met = 13962.1947 ∧ belastingvoordeel j.kortingen q zonder met = 11861.38542 ∧
      zonder - met - belastingvoordeel j.kortingen q zonder met = 2100.80928 := by
  decide +kernel

-- Set-off leaves the verzamelinkomen alone (art. 2.18 a), so the credits keep their amount.
example :
    [0, 39000].map (fun verlies =>
      Inkomstenbelasting.verzamelinkomen Inkomstenbelasting.jaar2026 (aangifteD4 verlies)) =
        [40000, 40000] := by
  decide +kernel

-- D5 (derived), 2026: income of 100.000 after 10.000 of grondslagverminderende posten, and old
-- losses of 0, 15.000, 30.000 and 40.000. The correction of art. 2.10 lid 2 falls, then is nil.
example :
    let belastbaar (verlies : Euro) := belastbaarInkomen 100000
      (verrekenJaar p2026 ⟨2025, [], [⟨2024, verlies⟩]⟩ 100000).verrekend
    [0, 15000, 30000, 40000].map (fun v => tariefsaanpassing tarief2026 (belastbaar v) 10000) =
      [1194, 1194, 187.9356, 0] := by
  decide +kernel

end NlTax.Box1.Verliezen.Tests
