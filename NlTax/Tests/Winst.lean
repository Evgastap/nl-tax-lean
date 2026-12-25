import NlTax.Box1.Winst

/-!
# Tests: business profit against official worked examples

Every test is checked by the kernel (`decide +kernel`). Where a source prints whole euros, the exact
amount is checked too, and the rounding; no rule of law rounds these amounts. A test marked "ours"
is our own example, not an official one.

In this file
1. Unused zelfstandigenaftrek carried forward (art. 3.76 lid 5 and 7)
2. Hours and the startersaftrek
3. Investment deductions
4. Letting assets and the old oudedagsreserve
5. From profit to belastbare winst, all ours

Sources (Belastingdienst unless another publisher is named, accessed 19 December 2026; the figures
for 2027 on 24 December 2026)
* [Verrekenen] Verrekenen niet-gerealiseerde zelfstandigenaftrek.
* [FI 2025], [FI 2026], [FI 2027] Fiscale informatie 2025, 2026 and 2027, hoofdstuk
  Ondernemersaftrek en investeringsaftrek; for par. 7.7.1.3 hoofdstuk Winst-en-verliesrekening en
  balans.
* [Investeringen] Voorwaarden investeringsregelingen.
* [Rijksoverheid] Belangrijkste belastingwijzigingen 2027, 16 December 2026, rijksoverheid.nl.
* [RVO] Rekenvoorbeelden MIA\Vamil, Rijksdienst voor Ondernemend Nederland.
* [Besluit 2014] Besluit investeringsaftrek, 17 March 2014, BLKB 2014/106M.
* [Besluit 2016] Besluit 14 January 2016, BLKB2016/66, Stcrt. 2016, 2495.
* Positions of the Kennisgroepen: KG:212:2024:4 and KG:212:2024:7.
* [MvT 26727] Memorie van toelichting Wet IB 2001, Kamerstuk 26 727, nr. 3.
* [MvT 32128] Memorie van toelichting Belastingplan 2010, Kamerstuk 32 128, nr. 3.
* [MvT 32129] Memorie van toelichting, Kamerstuk 32 129, nr. 3.

Official figures the law does not give
* [FI 2025] and [FI 2026] print € 2.740 as the zelfstandigenaftrek of 2025. Art. 3.76 lid 2 said
  € 2.470: two digits were swapped. The tests give the result of the law, and show that the printed
  one follows from € 2.740.
* [FI 2027] par. 8.7 and 8.8 still print the meewerkaftrek of 2026 (1,25% to 4%) and the
  stakingsaftrek of 2026 (€ 3.630). From 2027 they are 0,32% to 1% and € 908.
* [FI 2026] and [FI 2027] par. 8.2.2 print € 153.000.000 and € 155.000.000 as the maximum of the
  MIA. Those are the maxima of the EIA. The MIA counts at most € 25.000.000 per asset in 2026; the
  figure for 2027 was not published yet.
* [Rijksoverheid] lets the EIA go «van 40% naar 45%». Art. 3.42 lid 3 says 45,5%.
* [MvT 32128] rounds half of € 7.087 up to € 3.544.
* KG:212:2024:4 rounds up at each step, to € 11.915 and € 6.321. The exact share is € 6.319,64.

Official examples not used: what someone invests who buys out a partner, a KIA table that no longer
exists, and the rules that set the profit itself (tonnage tax, private use of a car, debt release,
depreciation). No official example was found for the meewerkaftrek, the S&O-aftrek, the
stakingsaftrek, the desinvesteringsbijtelling or the KIA tables of 2026 and 2027.
-/

namespace NlTax.Winst.Tests

open NlTax NlTax.Winst
open NlTax.Box1.Verliezen (Jaarbedrag som)

/-! ## 1. Unused zelfstandigenaftrek carried forward (art. 3.76 lid 5 and 7) -/

/-- [Verrekenen]: «In 2025 is de winst vóór zelfstandigenaftrek € 1.500.» The zelfstandigenaftrek is
limited to € 1.500, and € 970 is left unused. In 2026, with a profit of € 50.000: «Na het verrekenen
blijft er een winst over van € 48.800 - € 970 = € 47.830.» «Het restant [...] is nu € 0.» -/
theorem verrekening_2025_en_2026 :
    let o2025 : Ondernemer := { winst := 1500, uren := 1225 }
    let o2026 : Ondernemer :=
      { winst := 50000, uren := 1225, tegoed := tegoedNaJaar p2025 o2025 }
    zelfstandigenaftrekVanHetJaar p2025 o2025 = 1500 ∧ nietGerealiseerd p2025 o2025 = 970 ∧
      zelfstandigenaftrekVanHetJaar p2026 o2026 = 1200 ∧ verhogingUitTegoed p2026 o2026 = 970 ∧
      o2026.winst - zelfstandigenaftrek p2026 o2026 = 47830 ∧
      som (tegoedNaJaar p2026 o2026) = 0 := by
  decide +kernel

/-- [FI 2026] par. 8.4.3, with the statute's € 2.470 for 2025. 2024: profit € 3.000
against € 3.750, so € 750 unused. 2025: a loss of € 25.000, so all € 2.470 unused, € 3.220 in
total. 2026: profit € 100.000, minus € 1.200, minus € 3.220, leaves € 95.580 (printed: € 95.310). -/
theorem verrekening_2024_tot_2026 :
    let p2024 : Parameters := { p2025 with jaar := 2024, zelfstandigenaftrek := 3750 }
    let o2024 : Ondernemer := { winst := 3000, uren := 1225 }
    let o2025 : Ondernemer :=
      { winst := -25000, uren := 1225, tegoed := tegoedNaJaar p2024 o2024 }
    let o2026 : Ondernemer :=
      { winst := 100000, uren := 1225, tegoed := tegoedNaJaar p2025 o2025 }
    nietGerealiseerd p2024 o2024 = 750 ∧ som (tegoedNaJaar p2025 o2025) = 3220 ∧
      o2026.winst - zelfstandigenaftrek p2026 o2026 = 95580 := by
  decide +kernel

-- The same example as printed: «U hebt recht op een zelfstandigenaftrek van € 2.740.» «Het saldo
-- van uw niet-gerealiseerde zelfstandigenaftrek is nu (€ 750 + € 2.740) = € 3.490.» «Er blijft een
-- winst over van € 98.800 - € 3.490 = € 95.310.» Those numbers come out with 2.740 in place of
-- 2.470.
example :
    let p2024 : Parameters := { p2025 with jaar := 2024, zelfstandigenaftrek := 3750 }
    let fout : Parameters := { p2025 with zelfstandigenaftrek := 2740 }
    let o2025 : Ondernemer :=
      { winst := -25000, uren := 1225,
        tegoed := tegoedNaJaar p2024 { winst := 3000, uren := 1225 } }
    let o2026 : Ondernemer :=
      { winst := 100000, uren := 1225, tegoed := tegoedNaJaar fout o2025 }
    som (tegoedNaJaar fout o2025) = 3490 ∧
      o2026.winst - zelfstandigenaftrek p2026 o2026 = 95310 := by
  decide +kernel

/-- [FI 2025] par. 8.4.3, with the statute's € 2.470. 2023: profit € 5.000 against
€ 5.030, so € 30 unused. 2024: a loss, € 3.750 unused, € 3.780 in total. 2025: profit € 100.000
minus € 2.470 minus € 3.780 leaves € 93.750. Printed, with 2.740: «€ 97.260 - € 3.780 =
€ 93.480». -/
theorem verrekening_2023_tot_2025 :
    let p2023 : Parameters := { p2025 with jaar := 2023, zelfstandigenaftrek := 5030 }
    let p2024 : Parameters := { p2025 with jaar := 2024, zelfstandigenaftrek := 3750 }
    let o2024 : Ondernemer :=
      { winst := -25000, uren := 1225,
        tegoed := tegoedNaJaar p2023 { winst := 5000, uren := 1225 } }
    let o2025 : Ondernemer :=
      { winst := 100000, uren := 1225, tegoed := tegoedNaJaar p2024 o2024 }
    som (tegoedNaJaar p2024 o2024) = 3780 ∧
      o2025.winst - zelfstandigenaftrek p2025 o2025 = 93750 ∧
      o2025.winst - zelfstandigenaftrek { p2025 with zelfstandigenaftrek := 2740 } o2025
        = 93480 := by
  decide +kernel

/-- [FI 2027] par. 8.4.3. 2025: profit € 1.000, € 1.470 unused. 2026: a loss, so
€ 1.200 more: «(€ 1.470 + € 1.200) = € 2.670». 2027, with the € 900 of that year: «Er blijft een
winst over van € 99.100 - € 2.670 = € 96.430.» -/
theorem verrekening_2025_tot_2027 :
    let o2026 : Ondernemer :=
      { winst := -25000, uren := 1225,
        tegoed := tegoedNaJaar p2025 { winst := 1000, uren := 1225 } }
    let o2027 : Ondernemer :=
      { winst := 100000, uren := 1225, tegoed := tegoedNaJaar p2026 o2026 }
    som (tegoedNaJaar p2026 o2026) = 2670 ∧
      o2027.winst - zelfstandigenaftrekVanHetJaar p2027 o2027 = 99100 ∧
      o2027.winst - zelfstandigenaftrek p2027 o2027 = 96430 := by
  decide +kernel

/-! ### The examples of the memorie van toelichting, with the amounts of 2010 and later -/

/-- [MvT 32128], examples 1 to 3. 1: «een winst van € 2000», so the
zelfstandigenaftrek is «verminderd tot € 2000». 2: a starter with a loss of € 10.000 keeps € 9.251
plus € 2.070. The memorie says only «een hoger verlies»; our sum is € 21.321. 3: not a starter,
€ 9.251 unused in 2010, profit € 25.000 in 2011: «In totaal heeft B in 2011 dan recht op een
zelfstandigenaftrek van € 16 338», so «€ 8662» is left. -/
theorem zelfstandigenaftrek_memorie_voorbeeld_1_tot_3 :
    let p2010 : Parameters :=
      { p2026 with jaar := 2010, zelfstandigenaftrek := 9251, startersaftrek := 2070 }
    let p2011 : Parameters := { p2010 with jaar := 2011, zelfstandigenaftrek := 7087 }
    let o2011 : Ondernemer :=
      { winst := 25000, uren := 1225,
        tegoed := tegoedNaJaar p2010 { winst := -10000, uren := 1225 } }
    zelfstandigenaftrek p2010 { winst := 2000, uren := 1225 } = 2000 ∧
      -10000 - zelfstandigenaftrek p2010
        { winst := -10000, uren := 1225, onlangsBegonnen := true } = -21321 ∧
      zelfstandigenaftrek p2011 o2011 = 16338 ∧
      o2011.winst - zelfstandigenaftrek p2011 o2011 = 8662 := by
  decide +kernel

/-- [MvT 32128], example 4: AOW age at the start of 2011, so half of € 7.087, which the memorie
rounds up to «€ 3544»; the unused € 9.251 is not halved: «€ 12 795», so € 12.205 is left. Exact:
3.543,50, 12.794,50 and 12.205,50. -/
theorem zelfstandigenaftrek_memorie_voorbeeld_4 :
    let p2010 : Parameters := { p2026 with jaar := 2010, zelfstandigenaftrek := 9251 }
    let p2011 : Parameters := { p2010 with jaar := 2011, zelfstandigenaftrek := 7087 }
    let o2011 : Ondernemer :=
      { winst := 25000, uren := 1225, aowBijBegin := true,
        tegoed := tegoedNaJaar p2010 { winst := -10000, uren := 1225 } }
    zelfstandigenaftrekVanHetJaar p2011 o2011 = 3543.5 ∧
      heleEuroOmhoog (zelfstandigenaftrekVanHetJaar p2011 o2011) = 3544 ∧
      zelfstandigenaftrek p2011 o2011 = 12794.5 ∧
      o2011.winst - zelfstandigenaftrek p2011 o2011 = 12205.5 := by
  decide +kernel

/-- [MvT 32128], example 5. C started in January 2010 and had the full deduction in 2010, 2011 and
2012. In 2013 he still was no ondernemer in one of the five years before, but the deduction was
applied three times, so no increase and the limit to the profit applies: «€ 4251» unused. 2014, a
loss: «van € 4251 tot € 13 502». 2015: € 100.000 minus € 4.488 minus € 13.502 is «€ 82 010».
2016: «telkens een winst van € 85 512». -/
theorem zelfstandigenaftrek_memorie_voorbeeld_5 :
    let p2013 : Parameters := { p2026 with jaar := 2013, zelfstandigenaftrek := 9251 }
    let p2014 : Parameters := { p2013 with jaar := 2014 }
    let p2015 : Parameters := { p2013 with jaar := 2015, zelfstandigenaftrek := 4488 }
    let p2016 : Parameters := { p2015 with jaar := 2016 }
    let o2013 : Ondernemer :=
      { winst := 5000, uren := 1225, onlangsBegonnen := true, keerZelfstandigenaftrek := 3 }
    let o2014 : Ondernemer :=
      { winst := -25000, uren := 1225, onlangsBegonnen := true, keerZelfstandigenaftrek := 4,
        tegoed := tegoedNaJaar p2013 o2013 }
    let o2015 : Ondernemer :=
      { winst := 100000, uren := 1225, tegoed := tegoedNaJaar p2014 o2014 }
    let o2016 : Ondernemer :=
      { winst := 90000, uren := 1225, tegoed := tegoedNaJaar p2015 o2015 }
    3 * zelfstandigenaftrek { p2013 with jaar := 2010, startersaftrek := 2070 }
        { winst := -100, uren := 1225, onlangsBegonnen := true } = 33963 ∧
      nietGerealiseerd p2013 o2013 = 4251 ∧ som (tegoedNaJaar p2014 o2014) = 13502 ∧
      o2015.winst - zelfstandigenaftrek p2015 o2015 = 82010 ∧
      o2016.winst - zelfstandigenaftrek p2016 o2016 = 85512 := by
  decide +kernel

/-- [Besluit 2016]: at death, «De stakingswinst bedraagt € 110.000», € 15.000 is unused and € 98.000
was turned into a lijfrente, so «het maximale bedrag dat in casu kan worden verrekend» is € 12.000.
With a lijfrente of «niet meer dan € 95.000» all € 15.000 can be set off. -/
theorem verrekening_bij_overlijden :
    let o : Ondernemer :=
      { winst := 110000, uren := 500, stakingswinst := 110000, tegoed := [⟨2020, 15000⟩] }
    verrekeningBijOverlijden p2026 o 98000 = 12000 ∧
      verrekeningBijOverlijden p2026 o 95000 = 15000 := by
  decide +kernel

-- Ours: the nine years also hold at death. An unused amount of 2017 counts in 2026, not in 2027.
example :
    let o : Ondernemer :=
      { winst := 110000, uren := 500, stakingswinst := 110000, tegoed := [⟨2017, 700⟩] }
    verrekeningBijOverlijden p2026 o 0 = 700 ∧
      verrekeningBijOverlijden p2027 o 0 = 0 := by
  decide +kernel

/-! ## 2. Hours and the startersaftrek -/

/-- [FI 2026] par. 8.9: «Dan moet u in dat jaar toch minimaal 1.225 uur aan uw
onderneming(en) besteden. U mag niet de 1.225 uur herrekenen naar de periode dat u ondernemer
bent.» -/
theorem uren_niet_herrekend_naar_deel_van_het_jaar :
    ¬ urencriterium { winst := 0, uren := 1224, onlangsBegonnen := true } ∧
      urencriterium { winst := 0, uren := 1225, onlangsBegonnen := true } := by
  decide +kernel

/-- [FI 2026] par. 8.5: «De startersaftrek is € 2.123 (of € 1.062 als u aan het begin van
het kalenderjaar de AOW-leeftijd hebt bereikt).» Exact: half of € 2.123 is € 1.061,50. -/
theorem startersaftrek_met_aow_leeftijd :
    let starter : Ondernemer :=
      { winst := 10000, uren := 1225, onlangsBegonnen := true, aowBijBegin := true }
    let geenStarter : Ondernemer := { winst := 10000, uren := 1225, aowBijBegin := true }
    volledigeZelfstandigenaftrek p2026 starter - volledigeZelfstandigenaftrek p2026 geenStarter
        = 1061.5 ∧
      heleEuroOmhoog 1061.5 = 1062 := by
  decide +kernel

-- Ours: more than half of the working time; exactly half fails. A starter skips that test.
example :
    ¬ urencriterium { winst := 0, uren := 1500, overigeUren := 1500 } ∧
      urencriterium { winst := 0, uren := 1501, overigeUren := 1500 } ∧
      urencriterium { winst := 0, uren := 1500, overigeUren := 1500, onlangsBegonnen := true } := by
  decide +kernel

-- Ours: supporting work in an unusual partnership with relatives does not count towards the 1225
-- hours, but it does count in the test of more than half (art. 3.6 lid 2): 1.300 + 500 is more than
-- 1.500 in a job. With 1.200 other hours the 500 do not help.
example :
    urencriterium { winst := 0, uren := 1300, uitgeslotenUren := 500, overigeUren := 1500 } ∧
      ¬ urencriterium { winst := 0, uren := 1300, overigeUren := 1500 } ∧
      ¬ urencriterium { winst := 0, uren := 1200, uitgeslotenUren := 500 } := by
  decide +kernel

-- The four amounts of 2026 (art. 3.76 lid 2 to 4): 1.200, 3.323, 600, 1.661,50. [FI 2026] par.
-- 8.4.1: «De zelfstandigenaftrek is € 1.200 (of € 600 als u aan het begin van het
-- kalenderjaar de AOW-leeftijd hebt bereikt).» [FI 2025] prints € 2.470 and € 1.235 there.
example :
    volledigeZelfstandigenaftrek p2026 { winst := 0, uren := 1225 } = 1200 ∧
      volledigeZelfstandigenaftrek p2026 { winst := 0, uren := 1225, onlangsBegonnen := true }
        = 3323 ∧
      volledigeZelfstandigenaftrek p2026 { winst := 0, uren := 1225, aowBijBegin := true } = 600 ∧
      volledigeZelfstandigenaftrek p2026
        { winst := 0, uren := 1225, onlangsBegonnen := true, aowBijBegin := true } = 1661.5 ∧
      volledigeZelfstandigenaftrek p2025 { winst := 0, uren := 1225 } = 2470 ∧
      volledigeZelfstandigenaftrek p2025 { winst := 0, uren := 1225, aowBijBegin := true }
        = 1235 := by
  decide +kernel

-- The four amounts of 2027: 900, 910, 450 and 455. [FI 2027] par. 8.4.1: «De zelfstandigenaftrek
-- is € 900 (of € 450 als u aan het begin van het kalenderjaar de AOW-leeftijd hebt bereikt).» Par.
-- 8.5: «De startersaftrek is in 2027 sterk afgebouwd naar € 10 (of € 5 als u aan het begin van het
-- kalenderjaar de AOW-leeftijd hebt bereikt).»
example :
    let o : Ondernemer := { winst := 0, uren := 1225 }
    volledigeZelfstandigenaftrek p2027 o = 900 ∧
      volledigeZelfstandigenaftrek p2027 { o with onlangsBegonnen := true } = 910 ∧
      volledigeZelfstandigenaftrek p2027 { o with aowBijBegin := true } = 450 ∧
      volledigeZelfstandigenaftrek p2027 { o with onlangsBegonnen := true, aowBijBegin := true }
        = 455 := by
  decide +kernel

-- Ours: no startersaftrek after a geruisloze terugkeer, nor when the zelfstandigenaftrek was
-- applied three times before; twice is still fine (art. 3.76 lid 3).
example :
    let starter : Ondernemer := { winst := 0, uren := 1225, onlangsBegonnen := true }
    volledigeZelfstandigenaftrek p2026 { starter with geruislozeTerugkeer := true } = 1200 ∧
      volledigeZelfstandigenaftrek p2026 { starter with keerZelfstandigenaftrek := 2 } = 3323 ∧
      volledigeZelfstandigenaftrek p2026 { starter with keerZelfstandigenaftrek := 3 } = 1200 := by
  decide +kernel

/-! ## 3. Investment deductions -/

/-- [MvT 32128], with the table of 2010 (2.200, 54.000, 100.000, 300.000; 28%;
€ 15.120; 7,6%): «bij een investering van bijvoorbeeld € 180 000 recht bestaat op een KIA van
€ 9 040». -/
theorem kia_2010 :
    let tabel2010 : KiaTabel :=
      { ondergrens := 2200, eindePercentage := 54000, beginAfbouw := 100000, bovengrens := 300000,
        percentage := pct 28, vastBedrag := 15120, afbouwpercentage := pct 7.6 }
    kiaVolgensTabel tabel2010 180000 = 9040 ∧ kiaVolgensTabel tabel2010 54000 = 15120 := by
  decide +kernel

/-- [Besluit 2014] par. 4.4, table of 2014 (2.300, 55.248, 102.311, 306.931; 28%;
€ 15.470; 7,56%): two trucks of € 102.000 in one year. «De KIA bedraagt in dat jaar € 7.783. Was er
geen brand geweest dan had de KIA € 15.470 bedragen (één vrachtwagen).» Exact: 7.782,3116, rounded
up in the taxpayer's favour. -/
theorem kia_2014 :
    let tabel2014 : KiaTabel :=
      { ondergrens := 2300, eindePercentage := 55248, beginAfbouw := 102311, bovengrens := 306931,
        percentage := pct 28, vastBedrag := 15470, afbouwpercentage := pct 7.56 }
    kiaVolgensTabel tabel2014 204000 = 7782.3116 ∧
      heleEuroOmhoog (kiaVolgensTabel tabel2014 204000) = 7783 ∧
      kiaVolgensTabel tabel2014 102000 = 15470 := by
  decide +kernel

/-- KG:212:2024:4 (law of 2024): own investments € 50.000 and 40% of € 180.000 in partnerships,
so € 122.000 of a total € 230.000. The table gives «€ 11.915», and «De bv heeft dan recht op een
KIA van € 11.915 * (€ 122.000 / € 230.000) = € 6.321.» Exact: 11.914,0664 and 6.319,64; the printed
figures round up twice. -/
theorem kia_samenwerkingsverband :
    kiaVolgensTabel kia2024 230000 = 11914.0664 ∧
      heleEuroOmhoog (kiaVolgensTabel kia2024 230000) = 11915 ∧
      6319.63 < kleinschaligheidsinvesteringsaftrek kia2024 122000 230000 ∧
      kleinschaligheidsinvesteringsaftrek kia2024 122000 230000 < 6319.64 ∧
      heleEuroOmhoog (11915 * 122000 / 230000) = 6321 := by
  decide +kernel

/-- [MvT 26727] (maximum then € 93.000.000, 40%): five equal partners in a vof
that invests € 200.000.000. Each gets «één vijfde van € 93 000 000 is € 18 600 000» and an EIA of
«40% van € 18 600 000 is € 7 440 000». -/
theorem eia_vennoten :
    let p : Parameters := { p2026 with eiaMaximum := 93000000, eiaTotaalMaximum := none }
    energieInvesteringInAanmerking p 40000000 200000000 = 18600000 ∧
      energieInvesteringsaftrek p [18600000] = 7440000 := by
  decide +kernel

/-- KG:212:2024:7 (law of 2022: € 128.000.000, 45,5%, no maximum per person yet): a bv invests
€ 200 million itself and has 40% of a cv that invests € 200 million. «De bv kan in het jaar 2022
derhalve een aftrek claimen van 45,5% van € 179,2 mln (€ 128 mln plus € 51,2 mln), zijnde
€ 81.536.000.» -/
theorem eia_eigen_investering_en_cv :
    let p : Parameters :=
      { p2026 with eiaPercentage := pct 45.5, eiaMaximum := 128000000, eiaTotaalMaximum := none }
    energieInvesteringInAanmerking p 200000000 200000000 = 128000000 ∧
      energieInvesteringInAanmerking p 80000000 200000000 = 51200000 ∧
      energieInvesteringsaftrek p [128000000, 51200000] = 81536000 := by
  decide +kernel

-- Ours, the last two examples under the text of 2026. Of the five partners each has € 30.600.000
-- that counts and an EIA of € 12.240.000. For the bv the new maximum per person stops the total at
-- € 153.000.000, so its EIA is € 61.200.000.
example :
    energieInvesteringInAanmerking p2026 40000000 200000000 = 30600000 ∧
      energieInvesteringsaftrek p2026 [30600000] = 12240000 ∧
      energieInvesteringsaftrek p2026
        [energieInvesteringInAanmerking p2026 200000000 200000000,
          energieInvesteringInAanmerking p2026 80000000 200000000] = 61200000 := by
  decide +kernel

-- [FI 2027] par. 8.2.1: «De energie-investeringsaftrek is 45,5% van maximaal € 155.000.000.» That
-- is at most € 70.525.000, also for two businesses together.
example :
    energieInvesteringInAanmerking p2027 200000000 200000000 = 155000000 ∧
      energieInvesteringsaftrek p2027 [155000000, 10000000] = 70525000 := by
  decide +kernel

/-- [Besluit 2014] par. 4.1.5.1 (maximum then € 118.000.000): two beherende
vennoten with € 60.000.000 each, the commanditaire vennoten not counted. «60.000.000/120.000.000 x
€ 118.000.000 = € 59.000.000» «(dus niet: 60.000.000/150.000.000 x € 118.000.000= € 47.200.000)» -/
theorem eia_commanditaire_vennoten :
    let p : Parameters := { p2026 with eiaMaximum := 118000000 }
    energieInvesteringInAanmerking p 60000000 120000000 = 59000000 ∧
      energieInvesteringInAanmerking p 60000000 150000000 = 47200000 := by
  decide +kernel

/-- [RVO]: an investment of € 50.000 in category II: «€ 50.000 x
36%» is «€ 18.000», and the profit of «€ 75.000 - € 18.000» is «€ 57.000». -/
theorem mia_rekenvoorbeeld :
    milieuInvesteringsaftrek p2026 0 (milieuInvesteringInAanmerking p2026 50000 25000000 0) 0
        = 18000 ∧
      75000 - milieuInvesteringsaftrek p2026 0 50000 0 = 57000 := by
  decide +kernel

/-- [Investeringen]: € 27.000 of deduction for a machine
ordered in 2025, € 10.000 paid in 2025, € 16.000 in 2026, in use in 2027. «Dat is € 27.000 (totale
aftrek) - € 26.000 (de al in aanmerking genomen aftrek) = € 1.000.» -/
theorem investeringsaftrek_nog_niet_in_gebruik :
    investeringsaftrekDitJaar 27000 0 10000 false = 10000 ∧
      investeringsaftrekDitJaar 27000 10000 16000 false = 16000 ∧
      investeringsaftrekDitJaar 27000 26000 0 true = 1000 := by
  decide +kernel

-- [FI 2026] prints the second row as «€ 2.901 t/m € 71.683». The statute says «meer
-- dan € 2.900», so € 2.900,50 already gets 28%.
example : kiaVolgensTabel kia2026 2900.5 = 812.14 := by decide +kernel

-- Ours, the KIA of 2026 around its limits, and a partner with 40% of a total of € 150.000.
example :
    kiaVolgensTabel kia2026 2900 = 0 ∧ kiaVolgensTabel kia2026 2901 = 812.28 ∧
      kiaVolgensTabel kia2026 10000 = 2800 ∧ kiaVolgensTabel kia2026 71683 = 20071.24 ∧
      kiaVolgensTabel kia2026 100000 = 20072 ∧ kiaVolgensTabel kia2026 200000 = 14987.5976 ∧
      kiaVolgensTabel kia2026 398236 = 0.956 ∧ kiaVolgensTabel kia2026 398237 = 0 ∧
      kleinschaligheidsinvesteringsaftrek kia2026 60000 150000 = 7507.03904 := by
  decide +kernel

-- Ours, the KIA of 2027 around its limits.
example :
    kiaVolgensTabel kia2027 3000 = 0 ∧ kiaVolgensTabel kia2027 3001 = 840.28 ∧
      kiaVolgensTabel kia2027 100000 = 20384 ∧ kiaVolgensTabel kia2027 200000 = 15455.636 ∧
      kiaVolgensTabel kia2027 404428 = 0.8792 ∧ kiaVolgensTabel kia2027 404429 = 0 := by
  decide +kernel

-- Ours, a check for typing errors in the six tables: 28% at the end of the second row is within
-- € 2 of the fixed amount, and at the upper limit less than € 2 of KIA is left.
example : ∀ t ∈ [kia2022, kia2023, kia2024, kia2025, kia2026, kia2027],
    t.vastBedrag - 2 < kiaVolgensTabel t t.eindePercentage ∧
      kiaVolgensTabel t t.eindePercentage ≤ t.vastBedrag ∧
      0 ≤ kiaVolgensTabel t t.bovengrens ∧ kiaVolgensTabel t t.bovengrens < 2 := by
  decide +kernel

-- Ours: assets under € 450 do not count for the KIA, and under € 2.500 not for the EIA and MIA.
example :
    investeringsbedrag p2026.kiaMinimumPerMiddel [449, 450, 3000] = 3450 ∧
      investeringsbedrag p2026.eiaMiaMinimumPerMiddel [2499, 2500] = 2500 := by
  decide +kernel

-- Ours, the desinvesteringsbijtelling: € 100.000 invested in 2026 (KIA 20,072%), one asset of
-- € 40.000 sold for € 30.000. Sales of exactly € 2.900 stay under the threshold; an investment of
-- 2021 is out of term in 2026, one of 2022 is not.
example :
    let q := kiaPercentage kia2026 100000
    q = 0.20072 ∧
      desinvesteringsbijtelling p2026 [⟨2026, 30000, 40000, q⟩] = 6021.6 ∧
      desinvesteringsbijtelling p2026 [⟨2026, 2900, 40000, pct 28⟩] = 0 ∧
      desinvesteringsbijtelling p2026 [⟨2026, 2901, 40000, pct 28⟩] = 812.28 ∧
      desinvesteringsbijtelling p2026 [⟨2021, 30000, 40000, pct 28⟩] = 0 ∧
      desinvesteringsbijtelling p2026 [⟨2022, 30000, 40000, pct 28⟩] = 8400 := by
  decide +kernel

-- Ours: in 2027 the threshold is € 3.000, and a good of 2022 is out of term.
example :
    desinvesteringsbijtelling p2027 [⟨2026, 3000, 40000, pct 28⟩] = 0 ∧
      desinvesteringsbijtelling p2027 [⟨2026, 3001, 40000, pct 28⟩] = 840.28 ∧
      desinvesteringsbijtelling p2027 [⟨2022, 30000, 40000, pct 28⟩] = 0 := by
  decide +kernel

-- Ours, the two model choices on the threshold. A good of 2022 sold for € 2.500 stays under the
-- € 2.900 of 2026; with the € 2.400 of 2022, which art. 3.51 gives when read literally, € 700 would
-- be taken back. And a good past its five years still counts towards the threshold, so the € 2.000
-- sale next to it gives 28% = € 560. The page of the Belastingdienst does not count it: nil.
example :
    desinvesteringsbijtelling p2026 [⟨2022, 2500, 40000, pct 28⟩] = 0 ∧
      desinvesteringsbijtelling { p2026 with desinvesteringsdrempel := 2400 }
        [⟨2022, 2500, 40000, pct 28⟩] = 700 ∧
      desinvesteringsbijtelling p2026
        [⟨2021, 30000, 40000, pct 28⟩, ⟨2024, 2000, 40000, pct 28⟩] = 560 := by
  decide +kernel

-- Ours: the maximum per person of the EIA is new in 2026; in 2025 two businesses could each use
-- their own € 151.000.000.
example :
    energieInvesteringsaftrek p2026 [153000000, 61200000] = 61200000 ∧
      energieInvesteringsaftrek p2025 [151000000, 60000000] = 84400000 := by
  decide +kernel

-- Ours: the maximum of the MIA counts per asset, minus what counted in earlier years.
example :
    milieuInvesteringInAanmerking p2026 30000000 25000000 0 = 25000000 ∧
      milieuInvesteringInAanmerking p2026 30000000 25000000 20000000 = 5000000 ∧
      milieuInvesteringInAanmerking p2026 30000000 1000000 0 = 1000000 := by
  decide +kernel

/-! ## 4. Letting assets and the old oudedagsreserve -/

/-- [MvT 32129]: «tbs-resultaat: € 100», «terbeschikkingstellingsvrijstelling:
€ 100 * 12% = € 12», «Belastbaar resultaat: € 88»; and for «€ – 100»: «= € -12», «Belastbaar
resultaat: € – 88». -/
theorem terbeschikkingstelling_winst_en_verlies :
    terbeschikkingstellingsvrijstelling p2026 100 = 12 ∧ belastbaarResultaat p2026 100 0 = 88 ∧
      terbeschikkingstellingsvrijstelling p2026 (-100) = -12 ∧
      belastbaarResultaat p2026 (-100) 0 = -88 := by
  decide +kernel

/-- [FI 2026] par. 7.7.1.3: assets € 6.000, creditors € 3.000, a reserve of € 4.000,
so «het ondernemingsvermogen (eigen vermogen + oudedagsreserve) € 3.000»: «Dit betekent dat de
oudedagsreserve met € 1.000 moet afnemen.» -/
theorem oudedagsreserve_afneming :
    verplichteAfnemingOudedagsreserve 4000 3000 true = 1000 ∧
      verplichteAfnemingOudedagsreserve 4000 3000 false = 0 := by
  decide +kernel

/-! ## 5. From profit to belastbare winst, all ours -/

-- Profit € 100.000, not a starter: ondernemersaftrek 1.200, after it 98.800, MKB-winstvrijstelling
-- 12.547,60, belastbare winst 86.252,40, and 13.747,60 for the correction of art. 2.10. With no
-- other income the box 1 tax is 21.875,068 from the table plus 11,94% × 13.747,60 = 1.641,46344.
example :
    let o : Ondernemer := { winst := 100000, uren := 1225 }
    ondernemersaftrek p2026 o = 1200 ∧ winstNaOndernemersaftrek p2026 o = 98800 ∧
      mkbWinstvrijstelling p2026 o = 12547.6 ∧ belastbareWinst p2026 o = 86252.4 ∧
      Box1.somGrondslagverminderendePosten (grondslagverminderendePosten p2026 o 0) = 13747.6 ∧
      Box1.belastingBox1 Box1.tarief2026 86252.4 13747.6 = 21875.068 + 1641.46344 := by
  decide +kernel

-- A starter with € 50.000: 3.323, 46.677, 5.927,979, 40.749,021; posten 9.250,979.
example :
    let o : Ondernemer := { winst := 50000, uren := 1225, onlangsBegonnen := true }
    ondernemersaftrek p2026 o = 3323 ∧ mkbWinstvrijstelling p2026 o = 5927.979 ∧
      belastbareWinst p2026 o = 40749.021 ∧
      Box1.somGrondslagverminderendePosten (grondslagverminderendePosten p2026 o 0)
        = 9250.979 := by
  decide +kernel

-- A starter with a loss of € 10.000 keeps the whole € 3.323: -13.323, MKB -1.692,021, belastbare
-- winst -11.630,979. Only the ondernemersaftrek counts for art. 2.10.
example :
    let o : Ondernemer := { winst := -10000, uren := 1225, onlangsBegonnen := true }
    winstNaOndernemersaftrek p2026 o = -13323 ∧ mkbWinstvrijstelling p2026 o = -1692.021 ∧
      belastbareWinst p2026 o = -11630.979 ∧
      Box1.somGrondslagverminderendePosten (grondslagverminderendePosten p2026 o 0) = 3323 := by
  decide +kernel

-- A loss of € 10.000 without the hours: no ondernemersaftrek, but the MKB-winstvrijstelling still
-- applies and makes the loss smaller: -1.270, belastbare winst -8.730.
example :
    let o : Ondernemer := { winst := -10000, uren := 1000 }
    ondernemersaftrek p2026 o = 0 ∧ mkbWinstvrijstelling p2026 o = -1270 ∧
      belastbareWinst p2026 o = -8730 := by
  decide +kernel

-- Profit € 1.000 with S&O: the zelfstandigenaftrek stops at € 1.000, the S&O-aftrek does not:
-- 16.979, -15.979, MKB -2.029,333, belastbare winst -13.949,667.
example :
    let o : Ondernemer := { winst := 1000, uren := 1225, soUren := 500 }
    zelfstandigenaftrek p2026 o = 1000 ∧ ondernemersaftrek p2026 o = 16979 ∧
      mkbWinstvrijstelling p2026 o = -2029.333 ∧ belastbareWinst p2026 o = -13949.667 ∧
      Box1.somGrondslagverminderendePosten (grondslagverminderendePosten p2026 o 0) = 16979 := by
  decide +kernel

-- The S&O-aftrek: € 15.979, for a starter € 7.996 more, but not after three years with a
-- declaration; nil with 499 hours. In 2025 a starter had 15.738 + 7.875 = 23.613.
example :
    let o : Ondernemer := { winst := 0, uren := 1225, soUren := 500, onlangsBegonnen := true }
    soAftrek p2026 o = 23975 ∧ soAftrek p2026 { o with jarenSoVerklaring := 2 } = 23975 ∧
      soAftrek p2026 { o with jarenSoVerklaring := 3 } = 15979 ∧
      soAftrek p2026 { o with soUren := 499 } = 0 ∧ soAftrek p2025 o = 23613 := by
  decide +kernel

-- [FI 2026] par. 8.1: «U krijgt geen ondernemersaftrek of mkb-winstvrijstelling over de
-- winst die u behaalt als medegerechtigde of als geldverstrekker.» So € 10.000 counts in full.
example :
    belastbareWinst p2026 { winst := 100000, uren := 1225, winstMedegerechtigde := 10000 }
      = 86252.4 + 10000 := by
  decide +kernel

-- Profit € 60.000 of which € 10.000 from ending the business, partner 900 hours:
-- zelfstandigenaftrek 1.200, meewerkaftrek 2% of 50.000 = 1.000, stakingsaftrek 3.630; together
-- 5.830, then 54.170, MKB 6.879,59, belastbare winst 47.290,41, posten 12.709,59.
example :
    let o : Ondernemer :=
      { winst := 60000, uren := 1225, urenPartner := 900,
        winstMetPartner := meewerkwinst 60000 0 10000 0, stakingswinst := 10000 }
    meewerkaftrek p2026 o = 1000 ∧ stakingsaftrek p2026 o = 3630 ∧
      ondernemersaftrek p2026 o = 5830 ∧ mkbWinstvrijstelling p2026 o = 6879.59 ∧
      belastbareWinst p2026 o = 47290.41 ∧
      Box1.somGrondslagverminderendePosten (grondslagverminderendePosten p2026 o 0)
        = 12709.59 := by
  decide +kernel

-- The same business in 2027: zelfstandigenaftrek 900, meewerkaftrek 0,5% of 50.000 = 250,
-- stakingsaftrek 908, together 2.058. With the S&O-aftrek, for which [FI 2027] par. 8.3 prints
-- «€ 16.228», a starter has 16.228 + 8.121 = 24.349.
example :
    let o : Ondernemer :=
      { winst := 60000, uren := 1225, urenPartner := 900,
        winstMetPartner := meewerkwinst 60000 0 10000 0, stakingswinst := 10000 }
    meewerkaftrek p2027 o = 250 ∧ stakingsaftrek p2027 o = 908 ∧
      ondernemersaftrek p2027 o = 2058 ∧
      soAftrek p2027 { o with soUren := 500 } = 16228 ∧
      soAftrek p2027 { o with soUren := 500, onlangsBegonnen := true } = 24349 ∧
      [525, 875, 1225, 1750].map (meewerkpercentage p2027) = [0.32, 0.5, 0.75, 1].map pct := by
  decide +kernel

-- The other parts. Meewerkaftrek: each hour limit is a jump. Stakingsaftrek: € 3.000 used
-- before leaves € 630. Startersaftrek bij arbeidsongeschiktheid: 900 hours, at most the profit,
-- less after earlier years, nil with the full 1225 hours and from the AOW age on.
example :
    meewerkpercentage p2026 524 = 0 ∧ meewerkpercentage p2026 525 = pct 1.25 ∧
      meewerkpercentage p2026 1749 = pct 3 ∧ meewerkpercentage p2026 1750 = pct 4 ∧
      stakingsaftrek p2026
        { winst := 10000, uren := 0, stakingswinst := 10000, eerdereStakingsaftrek := 3000 }
        = 630 ∧
      startersaftrekArbeidsongeschiktheid p2026
        { winst := 10000, uren := 900, onlangsBegonnen := true, arbeidsongeschikt := true }
        = 10000 ∧
      startersaftrekArbeidsongeschiktheid p2026
        { winst := 10000, uren := 900, onlangsBegonnen := true, arbeidsongeschikt := true,
          keerArbeidsongeschikt := 1 } = 8000 ∧
      startersaftrekArbeidsongeschiktheid p2026
        { winst := 10000, uren := 900, onlangsBegonnen := true, arbeidsongeschikt := true,
          keerArbeidsongeschikt := 3 } = 0 ∧
      startersaftrekArbeidsongeschiktheid p2026
        { winst := 10000, uren := 1225, onlangsBegonnen := true, arbeidsongeschikt := true }
        = 0 ∧
      startersaftrekArbeidsongeschiktheid p2026
        { winst := 10000, uren := 900, onlangsBegonnen := true, arbeidsongeschikt := true,
          aowBijBegin := true } = 0 := by
  decide +kernel

-- The unused amount of 2017 can last be used in 2026; one of 2016 has expired.
example :
    let o : Ondernemer := { winst := 50000, uren := 1225, tegoed := [⟨2016, 500⟩, ⟨2017, 700⟩] }
    verhogingUitTegoed p2026 o = 700 ∧ tegoedNaJaar p2026 o = [⟨2017, 0⟩, ⟨2026, 0⟩] := by
  decide +kernel

end NlTax.Winst.Tests
