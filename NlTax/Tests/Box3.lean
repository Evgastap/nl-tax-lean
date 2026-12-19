import NlTax.Box3.Forfaitair
import NlTax.Box3.Tegenbewijs

/-!
# Box 3: official worked examples, checked by the Lean kernel

Each forfait example gives two facts: the exact statutory amount, and the printed whole-euro amount
reproduced with the Belastingdienst's rounding chain (`voordeelAfgerond`, practice, not law; the
debt rounding is passed per page because the pages differ, see `rendementAfgerond`). The sources
print only whole euros, so the printed figure is the official check. The exact amounts (`…_exact`,
and the cents in the docstrings) are independent recomputations in Python from the printed inputs
and the statute formula, not from this model. The memoranda (MvT, MvA) print amounts rounded half up
(`heleEuroRekenkundig`), which is their practice and not law either.

## Sources (T27 to T73 are the numbers of the research notes)
* [S25] Belastingdienst, Box 3-inkomen op mijn voorlopige aanslag 2026 (T27 to T31)
* [S34] its English version
* [S2] Fiscale informatie 2026, hoofdstuk 29 (T32, T60, T61)
* [S33] Belastingdienst, Fictief en werkelijk rendement van een vakantiewoning (T33, T34, T57, T58)
* [S26] Belastingdienst, Box 3-inkomen over 2025 (T35 to T39)
* [S36] Belastingdienst, Rekenvoorbeelden berekening werkelijk rendement (T47 to T56, year 2025)
* [S37] Belastingdienst, Wat is mijn werkelijk rendement? (T59)
* [S27] Fiscale informatie 2026, hoofdstuk 13 (let dwellings)
* [S40] MvT Overbruggingswet box 3, Kamerstuk 36204 nr. 3 (T40)
* [S41] MvA Overbruggingswet box 3, Kamerstuk 36204 C (T41 to T43)
* [S39] MvT Wet tegenbewijsregeling box 3, Kamerstuk 36706 nr. 3 (T63 to T73)
* [S35] Fiscale informatie 2025, 32 Peildatumarbitrage (data-entry example for art. 5.24)

The section "Exemptions and peildatumarbitrage" at the end checks the exemptions of art. 5.10 d,
5.13 and 5.32 and the correction of art. 5.24 against T31, T39, T44, T66, the cash example of [S27]
and the [S35] example. No official worked example was found for art. 5.10 a, 5.31a, 5.31b, 5.32a,
Invoeringswet IB 2001 onderdeel AN, UB IB 2001 art. 17a lid 4 and 6 or art. 17b second sentence;
their behaviour is in `NlTax.Theorems.Box3Vrijstellingen`.

## Not reproduced, with the reason
* T45, T46 (2025 paper form, non-residents who sell on 23 September): non-residents (afdeling 7.4)
  are not modelled, so only the 4/12 proration of the returns is checked (`t45_t46_tijdsgelang`).
  The 2,62% debt rate there was the provisional 2025 rate, not the final 2,70%.
* T50 printed deemed 1.238: the page used 2026 figures (6% and € 59.357) for a 2025 example; the
  2025 law gives 1.312,18 (error in the example; the outcome is the same).
* T53 to T56 printed deemed 5.598, 3.629, 6.571, 6.571: not reproduced by any parameter set (or
  only with 2026 figures and no debt threshold, T54); T55 and T56 print the same number although T56
  has an extra debt of € 100.000 (errors in the examples; every outcome is the same with the exact
  2025 amounts below).
* T62 (2021): the page compares with a deemed amount that ignores the heffingvrij vermogen.
* T69 (market-rate interest 8% of 25.000 = 2.000): art. 5.27 lid 3 is a fact for the caller.
* Fiscale informatie 2025 worked example (15.517): uses 1,44% and 2,62%, not the 2025 law.
-/

namespace NlTax.Box3.Tests

/-! ## Forfait 2026, provisional Belastingdienst percentages -/

/-- T27 [S25] inputs: a single saver with € 150.000 in the bank has an exact 2026 voordeel of
€ 1.160,2304 and box 3 tax of € 417,68 (own recomputation, not printed by [S25]). -/
theorem t27_exact :
    voordeelUitSparenEnBeleggen p2026Voorlopig ⟨150000, 0, 0⟩ = 725144 / 625 ∧
      belastingBox3 p2026Voorlopig (voordeelUitSparenEnBeleggen p2026Voorlopig ⟨150000, 0, 0⟩) =
        6526296 / 15625 := by
  decide +kernel

/-- T27 [S25]: the printed steps: rendement € 1.920, grondslag € 90.643, voordeel € 1.160, tax
€ 417. -/
theorem t27_gepubliceerd :
    rendement p2026Voorlopig .zonderPartner ⟨150000, 0, 0⟩ = 1920 ∧
      grondslagSparenEnBeleggen p2026Voorlopig .zonderPartner ⟨150000, 0, 0⟩ = 90643 ∧
      voordeelAfgerond p2026Voorlopig .zonderPartner ⟨150000, 0, 0⟩ 1 2 heleEuroOmhoog = 1160 ∧
      belastingAfgerond p2026Voorlopig 1160 = 417 := by
  decide +kernel

/-- T28 [S25]: partners with € 150.000 in the bank, split in half: exactly € 200,2304 each. -/
theorem t28_exact :
    voordeelUitSparenEnBeleggenPartner p2026Voorlopig ⟨150000, 0, 0⟩ (1 / 2) = 125144 / 625 ∧
      belastingBox3 p2026Voorlopig
        (voordeelUitSparenEnBeleggenPartner p2026Voorlopig ⟨150000, 0, 0⟩ (1 / 2)) =
        1126296 / 15625 := by
  decide +kernel

/-- T28 [S25]: printed € 200 and tax € 72 per partner (joint grondslag € 31.286). -/
theorem t28_gepubliceerd :
    grondslagSparenEnBeleggen p2026Voorlopig .metPartner ⟨150000, 0, 0⟩ = 31286 ∧
      voordeelAfgerond p2026Voorlopig .metPartner ⟨150000, 0, 0⟩ (1 / 2) 2 heleEuroOmhoog = 200 ∧
      belastingAfgerond p2026Voorlopig 200 = 72 := by
  decide +kernel

/-- T29 [S25] inputs: bank € 150.000, other assets € 275.000 (shares € 75.000 and a second home
with WOZ value € 200.000), debt € 100.000, single: exactly € 12.966,21 (own recomputation,
not printed). -/
theorem t29_exact :
    voordeelUitSparenEnBeleggen p2026Voorlopig ⟨150000, 275000, 100000⟩ = 7105481353 / 548000 ∧
      rendementsgrondslag p2026Voorlopig .zonderPartner ⟨150000, 275000, 100000⟩ = 328800 := by
  decide +kernel

/-- T29 [S25], Dutch page: printed rendement € 15.822, voordeel € 12.964, tax € 4.667 (debt return
2.597,40 rounded up to 2.598). -/
theorem t29_gepubliceerd :
    rendementAfgerond p2026Voorlopig .zonderPartner ⟨150000, 275000, 100000⟩ heleEuroOmhoog =
      15822 ∧
      voordeelAfgerond p2026Voorlopig .zonderPartner ⟨150000, 275000, 100000⟩ 1 2 heleEuroOmhoog =
        12964 ∧
      belastingAfgerond p2026Voorlopig 12964 = 4667 := by
  decide +kernel

/-- T29 [S34], English version of the same page: debt return rounded down to 2.597, so the printed
voordeel is € 12.965 with the same tax of € 4.667. -/
theorem t29_gepubliceerdEngels :
    voordeelAfgerond p2026Voorlopig .zonderPartner ⟨150000, 275000, 100000⟩ 1 2 heleEuroOmlaag =
      12965 ∧
      belastingAfgerond p2026Voorlopig 12965 = 4667 := by
  decide +kernel

/-- T30 [S25]: the same assets with a partner, split in half: exactly € 5.120,53 each. -/
theorem t30_exact :
    voordeelUitSparenEnBeleggenPartner p2026Voorlopig ⟨150000, 275000, 100000⟩ (1 / 2) =
      4257721659 / 831500 := by
  decide +kernel

/-- T30 [S25]: printed € 5.119 and tax € 1.842 per partner. -/
theorem t30_gepubliceerd :
    voordeelAfgerond p2026Voorlopig .metPartner ⟨150000, 275000, 100000⟩ (1 / 2) 2 heleEuroOmhoog =
      5119 ∧
      belastingAfgerond p2026Voorlopig 5119 = 1842 := by
  decide +kernel

/-- T31 [S25]: partners, bank € 5.000, green investments € 150.000 of which € 53.430 exempt, foreign
home € 250.000, everything to one partner. The exemption (art. 5.13) is applied to the input:
overige bezittingen 96.570 + 250.000. Exactly € 13.815,05. -/
theorem t31_exact :
    voordeelUitSparenEnBeleggenPartner p2026Voorlopig ⟨5000, 150000 - 53430 + 250000, 0⟩ 1 =
      12142392548 / 878925 := by
  decide +kernel

/-- T31 [S25]: printed € 13.814 and tax € 4.973. -/
theorem t31_gepubliceerd :
    voordeelAfgerond p2026Voorlopig .metPartner ⟨5000, 346570, 0⟩ 1 2 heleEuroOmhoog = 13814 ∧
      belastingAfgerond p2026Voorlopig 13814 = 4973 := by
  decide +kernel

/-- T32 [S2]: single, bank € 350.000, a second home of € 250.000, debt € 90.000: exactly
€ 15.171,04 (own recomputation, not printed), which rounds down to the printed € 15.171. -/
theorem t32_exact :
    voordeelUitSparenEnBeleggen p2026Voorlopig ⟨350000, 250000, 90000⟩ = 38974395009 / 2569000 ∧
      heleEuroOmlaag (voordeelUitSparenEnBeleggen p2026Voorlopig ⟨350000, 250000, 90000⟩) =
        15171 := by
  decide +kernel

/-- T32 [S2]: the printed € 15.171 comes out of the chain with 3 decimals; with the 88,44% the page
prints (2 decimals) it would be € 15.170. -/
theorem t32_gepubliceerd :
    voordeelAfgerond p2026Voorlopig .zonderPartner ⟨350000, 250000, 90000⟩ 1 3 heleEuroOmlaag =
      15171 ∧
      voordeelAfgerond p2026Voorlopig .zonderPartner ⟨350000, 250000, 90000⟩ 1 2 heleEuroOmlaag =
        15170 := by
  decide +kernel

/-- The 2026 figures without the partners' debt threshold, only for T33.

The two owners in T33 are non-residents (afdeling 7.4, not modelled); the page applies no debt
threshold to them but does give both the heffingvrij vermogen. -/
@[modelkeuze "T33: buitenlands belastingplichtigen zonder schuldendrempel; alleen voor deze toets"]
def p2026ZonderPartnerdrempel : Parameters := { p2026Voorlopig with schuldendrempelPartners := 0 }

/-- T33 [S33]: two non-resident owners of a holiday home of € 250.000 with a debt of € 100.000,
everything to one, no debt threshold: exactly € 2.565,45. -/
theorem t33_exact :
    voordeelUitSparenEnBeleggenPartner p2026ZonderPartnerdrempel ⟨0, 250000, 100000⟩ 1 =
      641363 / 250 := by
  decide +kernel

/-- T33 [S33]: printed € 2.564 and tax € 923. -/
theorem t33_gepubliceerd :
    voordeelAfgerond p2026ZonderPartnerdrempel .metPartner ⟨0, 250000, 100000⟩ 1 2 heleEuroOmhoog =
      2564 ∧
      belastingAfgerond p2026ZonderPartnerdrempel 2564 = 923 := by
  decide +kernel

/-- T34 [S33]: partners with a let holiday home of € 200.000, split in half: exactly € 2.438,58
each. -/
theorem t34_exact :
    voordeelUitSparenEnBeleggenPartner p2026Voorlopig ⟨0, 200000, 0⟩ (1 / 2) = 121929 / 50 := by
  decide +kernel

/-- T34 [S33]: printed € 2.438 and tax € 877 per partner. -/
theorem t34_gepubliceerd :
    voordeelAfgerond p2026Voorlopig .metPartner ⟨0, 200000, 0⟩ (1 / 2) 2 heleEuroOmhoog = 2438 ∧
      belastingAfgerond p2026Voorlopig 2438 = 877 := by
  decide +kernel

/-- Not an official example (own arithmetic: 1,44% × 150.000 × 90.643 / 150.000): T27 with the
percentages printed in the statute text on 2026-01-01 (1,44%) gives € 1.305,26 instead of
€ 1.160,23, so the choice of parameter set matters. -/
theorem t27_wettekstPer20260101 :
    voordeelUitSparenEnBeleggen p2026WettekstPer20260101 ⟨150000, 0, 0⟩ = 815787 / 625 := by
  decide +kernel

/-- Not an official example (own arithmetic: 1,37% × 150.000 × 90.643 / 150.000 = 1.241,8091):
T27 with the statute text that applies to 2026 today (1,37%). -/
theorem t27_wettekst :
    voordeelUitSparenEnBeleggen p2026Wettekst ⟨150000, 0, 0⟩ = 12418091 / 10000 := by
  decide +kernel

/-! ## Forfait 2025 (final percentages) -/

/-- T35 [S26]: single saver with € 150.000, 2025: exactly € 1.264,73, printed € 1.264 and tax
€ 455. -/
theorem t35 :
    voordeelUitSparenEnBeleggen p2025 ⟨150000, 0, 0⟩ = 3161823 / 2500 ∧
      voordeelAfgerond p2025 .zonderPartner ⟨150000, 0, 0⟩ 1 2 heleEuroRekenkundig = 1264 ∧
      belastingAfgerond p2025 1264 = 455 := by
  decide +kernel

/-- T36 [S26]: partners with € 150.000 in the bank, half each, 2025: exactly € 237,23, printed
€ 237 and tax € 85. -/
theorem t36 :
    voordeelUitSparenEnBeleggenPartner p2025 ⟨150000, 0, 0⟩ (1 / 2) = 593073 / 2500 ∧
      voordeelAfgerond p2025 .metPartner ⟨150000, 0, 0⟩ (1 / 2) 2 heleEuroRekenkundig = 237 ∧
      belastingAfgerond p2025 237 = 85 := by
  decide +kernel

/-- T37 [S26]: single, bank € 150.000, other assets € 275.000 (shares € 75.000 and a second home of
€ 200.000), debt € 100.000, 2025: exactly € 12.885,93 (own recomputation, not printed), printed € 12.885
and tax € 4.638. -/
theorem t37 :
    voordeelUitSparenEnBeleggen p2025 ⟨150000, 275000, 100000⟩ = 882685917 / 68500 ∧
      voordeelAfgerond p2025 .zonderPartner ⟨150000, 275000, 100000⟩ 1 2 heleEuroRekenkundig =
        12885 ∧
      belastingAfgerond p2025 12885 = 4638 := by
  decide +kernel

/-- T38 [S26]: the same assets with a partner, half each, 2025: exactly € 5.136,96, printed € 5.135
and tax € 1.848. -/
theorem t38 :
    voordeelUitSparenEnBeleggenPartner p2025 ⟨150000, 275000, 100000⟩ (1 / 2) = 1067844627 / 207875 ∧
      voordeelAfgerond p2025 .metPartner ⟨150000, 275000, 100000⟩ (1 / 2) 2 heleEuroRekenkundig =
        5135 ∧
      belastingAfgerond p2025 5135 = 1848 := by
  decide +kernel

/-- T39 [S26]: partners, bank € 5.000, green investments € 150.000 minus the € 52.624 exemption,
foreign home € 250.000, all to one, 2025: exactly € 13.784,40, printed € 13.781 and tax € 4.961. -/
theorem t39 :
    voordeelUitSparenEnBeleggenPartner p2025 ⟨5000, 150000 - 52624 + 250000, 0⟩ 1 =
        379475893693 / 27529375 ∧
      voordeelAfgerond p2025 .metPartner ⟨5000, 347376, 0⟩ 1 2 heleEuroRekenkundig = 13781 ∧
      belastingAfgerond p2025 13781 = 4961 := by
  decide +kernel

/-- T45, T46 (toelichting C-biljet 2025), arithmetic of the proration only: a home sold on
23 September counts for the 8 whole months January to August (September is a part month, so it is
left out), and the form's correction is the part that drops out: of the return on € 240.000 € 4.704,
of the debt return on € 60.000 (2,62%) € 524, and of the debt return on € 52.400 exactly € 457,63,
printed € 458 (the form first rounds 4/12 × 52.400 to 17.467). The form is for non-residents
(art. 7.7 lid 4, same words as art. 5.2 lid 6); only the month count and the product are checked. -/
theorem t45_t46_tijdsgelang :
    pct 5.88 * 240000 - naarTijdsgelang (pct 5.88 * 240000) 8 = 4704 ∧
      pct 2.62 * 60000 - naarTijdsgelang (pct 2.62 * 60000) 8 = 524 ∧
      pct 2.62 * (60000 - 7600) - naarTijdsgelang (pct 2.62 * (60000 - 7600)) 8 = 34322 / 75 ∧
      heleEuroRekenkundig
        (pct 2.62 * (60000 - 7600) - naarTijdsgelang (pct 2.62 * (60000 - 7600)) 8) = 458 := by
  decide +kernel

/-! ## Forfait: parliamentary examples with other rates (the formula, not the 2026 figures) -/

/-- Illustrative rates of the MvT Overbruggingswet example: 0,1% / 5% / 3%, heffingvrij vermogen
€ 50.000. The debts are given after the threshold, so the threshold is 0; the rate is not used. -/
@[modelkeuze "illustratieve percentages van de MvT Overbruggingswet (Kamerstuk 36204 nr. 3); alleen voor deze toets"]
def pMvTOverbrugging : Parameters where
  rendementBanktegoeden := pct 0.1
  rendementOverigeBezittingen := pct 5
  rendementSchulden := pct 3
  schuldendrempel := 0
  schuldendrempelPartners := 0
  heffingvrijVermogen := 50000
  tarief := pct 32

/-- T40 [S40]: bank € 100.000, other assets € 200.000, debts € 100.000: rendement € 7.100, effective
percentage 3,55%, grondslag € 150.000, voordeel € 5.325, all exact as printed. -/
theorem t40 :
    rendement pMvTOverbrugging .zonderPartner ⟨100000, 200000, 100000⟩ = 7100 ∧
      effectiefRendementspercentage pMvTOverbrugging .zonderPartner ⟨100000, 200000, 100000⟩ =
        pct 3.55 ∧
      grondslagSparenEnBeleggen pMvTOverbrugging .zonderPartner ⟨100000, 200000, 100000⟩ = 150000 ∧
      voordeelUitSparenEnBeleggen pMvTOverbrugging ⟨100000, 200000, 100000⟩ = 5325 := by
  decide +kernel

/-- Estimated 2023 rates of the memorie van antwoord Overbruggingswet: 0,36% / 6,17% / 2,57%,
heffingvrij vermogen € 57.000, tax 32%, no debt threshold applied. -/
@[modelkeuze "geschatte percentages 2023 van de MvA Overbruggingswet (Kamerstuk 36204 C); alleen voor deze toets"]
def pMvAOverbrugging : Parameters where
  rendementBanktegoeden := pct 0.36
  rendementOverigeBezittingen := pct 6.17
  rendementSchulden := pct 2.57
  schuldendrempel := 0
  schuldendrempelPartners := 0
  heffingvrijVermogen := 57000
  tarief := pct 32

/-- T41 [S41]: other assets € 250.000 and debt € 50.000: rendement € 14.140, printed voordeel
€ 10.110 and tax € 3.235 (rounded half up from 10.110,10 and 3.235,23). -/
theorem t41 :
    rendement pMvAOverbrugging .zonderPartner ⟨0, 250000, 50000⟩ = 14140 ∧
      heleEuroRekenkundig (voordeelUitSparenEnBeleggen pMvAOverbrugging ⟨0, 250000, 50000⟩) =
        10110 ∧
      heleEuroRekenkundig (belastingBox3 pMvAOverbrugging
        (voordeelUitSparenEnBeleggen pMvAOverbrugging ⟨0, 250000, 50000⟩)) = 3235 := by
  decide +kernel

/-- T42 [S41]: bank € 57.000 and other assets € 50.000: printed rendement € 3.290, voordeel € 1.537
and tax € 492 (rounded half up from 3.290,20, 1.537,48 and 491,99). -/
theorem t42 :
    heleEuroRekenkundig (rendement pMvAOverbrugging .zonderPartner ⟨57000, 50000, 0⟩) = 3290 ∧
      heleEuroRekenkundig (voordeelUitSparenEnBeleggen pMvAOverbrugging ⟨57000, 50000, 0⟩) = 1537 ∧
      heleEuroRekenkundig (belastingBox3 pMvAOverbrugging
        (voordeelUitSparenEnBeleggen pMvAOverbrugging ⟨57000, 50000, 0⟩)) = 492 := by
  decide +kernel

/-- T43 [S41]: other assets € 1.000.000: rendement € 61.700, printed voordeel € 58.183 and tax
€ 18.619 (rounded half up from 58.183,10 and 18.618,59). -/
theorem t43 :
    rendement pMvAOverbrugging .zonderPartner ⟨0, 1000000, 0⟩ = 61700 ∧
      heleEuroRekenkundig (voordeelUitSparenEnBeleggen pMvAOverbrugging ⟨0, 1000000, 0⟩) = 58183 ∧
      heleEuroRekenkundig (belastingBox3 pMvAOverbrugging
        (voordeelUitSparenEnBeleggen pMvAOverbrugging ⟨0, 1000000, 0⟩)) = 18619 := by
  decide +kernel

/-! ## Let dwellings (leegwaarderatio), Fiscale informatie 2026 [S27] -/

/-- [S27]: a dwelling with WOZ value € 246.000 let for € 675 bare rent a month (€ 750 minus € 75
furnishing): yearly rent € 8.100 is 3,29% of the WOZ value, so it counts for 90%: € 221.400. -/
theorem verhuurdeWoning_fisin2026 :
    jaarhuur (750 - 75) = 8100 ∧
      waardeVerhuurdeWoning 246000 (jaarhuur (750 - 75)) = 221400 := by
  decide +kernel

/-- [S27]: WOZ value € 180.000 with a yearly ground rent of € 300, let for € 450 a month: the value
is first reduced by 17 × € 300 to € 174.900, and € 5.400 rent is 3,09% of that, so 90%: € 157.410. -/
theorem verhuurdeWoningErfpacht_fisin2026 :
    wozNaErfpacht 180000 300 = 174900 ∧
      waardeVerhuurdeWoning (wozNaErfpacht 180000 300) (jaarhuur 450) = 157410 := by
  decide +kernel

/-- [S27]: a let room of 30 m² in a dwelling of 150 m² with WOZ value € 270.000 counts for
€ 54.000 (before any leegwaarderatio). -/
theorem verhuurdeKamer_fisin2026 : wozVerhuurdDeel 270000 30 150 = 54000 := by
  decide +kernel

/-- Not an official example (notes, own arithmetic): the leegwaarderatio is a cliff. With WOZ value
€ 300.000, a yearly rent of € 15.000 gives a box 3 value of € 285.000, and one euro of rent more
gives € 300.000. -/
theorem leegwaarderatio_klif :
    waardeWoning 300000 15000 true false = 285000 ∧ waardeWoning 300000 15001 true false = 300000 := by
  decide +kernel

/-! ## Tegenbewijs: Belastingdienst examples for 2025 [S36]

The actual return is computed per asset category as the page does, and added up. The deemed amounts
use the exact 2025 law (`p2025`); the printed deemed amounts of T47 to T52 match the rounding chain
(T47/T48 as T35). -/

/-- T47 [S36]: single, € 150.000 savings, interest € 1.875: the actual return (1.875) is higher than
the deemed 1.264,73, so the deemed amount stays. -/
theorem t47 :
    werkelijkRendement ⟨1875, 0, 150000, 150000, 0, 0⟩ = 1875 ∧
      inkomenVoorPersoonsgebondenAftrek (voordeelUitSparenEnBeleggen p2025 ⟨150000, 0, 0⟩)
        (some (werkelijkRendement ⟨1875, 0, 150000, 150000, 0, 0⟩)) =
        voordeelUitSparenEnBeleggen p2025 ⟨150000, 0, 0⟩ := by
  decide +kernel

/-- T48 [S36]: the same saver with interest € 1.050: the actual return is lower, so box 3 income is
€ 1.050. -/
theorem t48 :
    inkomenVoorPersoonsgebondenAftrek (voordeelUitSparenEnBeleggen p2025 ⟨150000, 0, 0⟩)
      (some (werkelijkRendement ⟨1050, 0, 150000, 150000, 0, 0⟩)) = 1050 := by
  decide +kernel

/-- T49 [S36]: savings € 100.000 with interest € 1.200 and shares from € 150.000 to € 160.000 with
purchases € 1.200, sales € 3.000 and dividend € 500: actual return 1.200 + 12.300 = 13.500; printed
deemed € 7.838, so the deemed amount stays. -/
theorem t49 :
    werkelijkRendement ⟨500, 0, 150000, 160000, 1200, 3000⟩ = 12300 ∧
      werkelijkRendement ⟨1200, 0, 100000, 100000, 0, 0⟩ +
        werkelijkRendement ⟨500, 0, 150000, 160000, 1200, 3000⟩ = 13500 ∧
      voordeelAfgerond p2025 .zonderPartner ⟨100000, 150000, 0⟩ 1 2 heleEuroRekenkundig = 7838 ∧
      inkomenVoorPersoonsgebondenAftrek (voordeelUitSparenEnBeleggen p2025 ⟨100000, 150000, 0⟩)
        (some 13500) = voordeelUitSparenEnBeleggen p2025 ⟨100000, 150000, 0⟩ := by
  decide +kernel

/-- T50 [S36]: crypto from € 80.000 to € 90.000, bought € 5.000, sold € 17.000: actual return
€ 22.000, far above the deemed amount (exactly 1.312,18 under the 2025 law; the page prints 1.238,
computed with 2026 figures). -/
theorem t50 :
    werkelijkRendement ⟨0, 0, 80000, 90000, 5000, 17000⟩ = 22000 ∧
      voordeelUitSparenEnBeleggen p2025 ⟨0, 80000, 0⟩ = 820113 / 625 ∧
      inkomenVoorPersoonsgebondenAftrek (voordeelUitSparenEnBeleggen p2025 ⟨0, 80000, 0⟩)
        (some 22000) = voordeelUitSparenEnBeleggen p2025 ⟨0, 80000, 0⟩ := by
  decide +kernel

/-- T51 [S36]: partners, € 350.000 savings, half each, interest € 3.500: € 1.750 each is more than
the deemed 1.607,23 (printed 1.606), so the deemed amount stays. -/
theorem t51 :
    toegerekendWerkelijkRendement (1 / 2) (werkelijkRendement ⟨3500, 0, 350000, 350000, 0, 0⟩) = 1750 ∧
      voordeelAfgerond p2025 .metPartner ⟨350000, 0, 0⟩ (1 / 2) 2 heleEuroRekenkundig = 1606 ∧
      inkomenVoorPersoonsgebondenAftrek
        (voordeelUitSparenEnBeleggenPartner p2025 ⟨350000, 0, 0⟩ (1 / 2)) (some 1750) =
        voordeelUitSparenEnBeleggenPartner p2025 ⟨350000, 0, 0⟩ (1 / 2) := by
  decide +kernel

/-- T52 [S36]: the same partners with interest € 2.500: € 1.250 each is lower, so box 3 income is
€ 1.250 per partner. -/
theorem t52 :
    inkomenVoorPersoonsgebondenAftrek
      (voordeelUitSparenEnBeleggenPartner p2025 ⟨350000, 0, 0⟩ (1 / 2))
      (some (toegerekendWerkelijkRendement (1 / 2)
        (werkelijkRendement ⟨2500, 0, 350000, 350000, 0, 0⟩))) = 1250 := by
  decide +kernel

/-- T53 [S36]: partners, all to one; savings € 100.000 (interest € 2.000), shares € 150.000 to
€ 151.000: actual return € 3.000 is lower than the deemed 5.487,60, so income is € 3.000 for one
partner and nil for the other. -/
theorem t53 :
    gezamenlijkWerkelijkRendement (werkelijkRendement ⟨2000, 0, 100000, 100000, 0, 0⟩)
        (werkelijkRendement ⟨0, 0, 150000, 151000, 0, 0⟩) = 3000 ∧
      inkomenVoorPersoonsgebondenAftrek
        (voordeelUitSparenEnBeleggenPartner p2025 ⟨100000, 150000, 0⟩ 1)
        (some (toegerekendWerkelijkRendement 1 3000)) = 3000 ∧
      inkomenVoorPersoonsgebondenAftrek
        (voordeelUitSparenEnBeleggenPartner p2025 ⟨100000, 150000, 0⟩ 0)
        (some (toegerekendWerkelijkRendement 0 3000)) = 0 := by
  decide +kernel

/-- T54 [S36]: as T53, shares to € 160.000 with purchases € 1.200, sales € 3.000 and dividend € 700,
and a debt of € 50.000 with € 1.500 interest paid: actual return 2.000 + 12.500 − 1.500 = 13.000 (no
debt threshold), more than the deemed 4.018,58. -/
theorem t54 :
    werkelijkRendement ⟨2000, 0, 100000, 100000, 0, 0⟩ +
        werkelijkRendement ⟨700, 0, 150000, 160000, 1200, 3000⟩ +
        werkelijkRendement ⟨0, 1500, -50000, -50000, 0, 0⟩ = 13000 ∧
      inkomenVoorPersoonsgebondenAftrek
        (voordeelUitSparenEnBeleggenPartner p2025 ⟨100000, 150000, 50000⟩ 1) (some 13000) =
        voordeelUitSparenEnBeleggenPartner p2025 ⟨100000, 150000, 50000⟩ 1 := by
  decide +kernel

/-- T55 [S36]: partners half each; savings € 150.000 (interest € 2.000), shares € 75.000 to € 77.000,
a let second home (no rent protection, so full WOZ value) from € 200.000 to € 205.000 with bare rent
€ 1.300 a month: actual return € 24.600, € 12.300 each, above the deemed 6.638,87 each. -/
theorem t55 :
    werkelijkRendement ⟨2000, 0, 150000, 150000, 0, 0⟩ +
        werkelijkRendement ⟨0, 0, 75000, 77000, 0, 0⟩ +
        werkelijkRendement ⟨jaarhuur (1500 - 200), 0, waardeWoning 200000 0 false false,
          waardeWoning 205000 0 false false, 0, 0⟩ = 24600 ∧
      toegerekendWerkelijkRendement (1 / 2) 24600 = 12300 ∧
      inkomenVoorPersoonsgebondenAftrek
        (voordeelUitSparenEnBeleggenPartner p2025 ⟨150000, 75000 + 200000, 0⟩ (1 / 2)) (some 12300) =
        voordeelUitSparenEnBeleggenPartner p2025 ⟨150000, 75000 + 200000, 0⟩ (1 / 2) := by
  decide +kernel

/-- T56 [S36]: as T55, but the second home is used by the owners (no own-use benefit for 2025) and
carries a debt of € 100.000 with € 5.000 interest: actual return 2.000 + 2.000 + 5.000 − 5.000 =
4.000, € 2.000 each, below the deemed 5.136,96 each, so income is € 2.000 per partner. -/
theorem t56 :
    werkelijkRendement ⟨2000, 0, 150000, 150000, 0, 0⟩ +
        werkelijkRendement ⟨0, 0, 75000, 77000, 0, 0⟩ +
        werkelijkRendement ⟨0, 0, 200000, 205000, 0, 0⟩ +
        werkelijkRendement ⟨0, 5000, -100000, -100000, 0, 0⟩ = 4000 ∧
      inkomenVoorPersoonsgebondenAftrek
        (voordeelUitSparenEnBeleggenPartner p2025 ⟨150000, 75000 + 200000, 100000⟩ (1 / 2))
        (some (toegerekendWerkelijkRendement (1 / 2) 4000)) = 2000 := by
  decide +kernel

/-! ## Tegenbewijs: Belastingdienst examples for 2026 -/

/-- T57 [S33]: the owners of T33 use the holiday home themselves: own-use benefit 5,06% of
€ 250.000 = € 12.650, value € 250.000 to € 255.000, interest paid € 5.000: actual return € 12.650,
higher than the deemed 2.565,45, so the deemed amount stays. -/
theorem t57 :
    voordeelEigenGebruik (economischeHuurwaardeForfaitair 250000) 365 365 = 12650 ∧
      werkelijkRendement ⟨12650, 5000, 250000 - 100000, 255000 - 100000, 0, 0⟩ = 12650 ∧
      inkomenVoorPersoonsgebondenAftrek
        (voordeelUitSparenEnBeleggenPartner p2026ZonderPartnerdrempel ⟨0, 250000, 100000⟩ 1)
        (some 12650) =
        voordeelUitSparenEnBeleggenPartner p2026ZonderPartnerdrempel ⟨0, 250000, 100000⟩ 1 := by
  decide +kernel

/-- T58 [S33]: the let holiday home of T34 with € 1.300 rent a month and value € 200.000 to
€ 205.000: actual return € 20.600, € 10.300 each (the partners chose half each), higher than the
deemed 2.438,58 each (printed 2.438). -/
theorem t58 :
    werkelijkRendement ⟨jaarhuur 1300, 0, 200000, 205000, 0, 0⟩ = 20600 ∧
      toegerekendWerkelijkRendement (1 / 2) 20600 = 10300 ∧
      inkomenVoorPersoonsgebondenAftrek
        (voordeelUitSparenEnBeleggenPartner p2026Voorlopig ⟨0, 200000, 0⟩ (1 / 2))
        (some 10300) =
        voordeelUitSparenEnBeleggenPartner p2026Voorlopig ⟨0, 200000, 0⟩ (1 / 2) := by
  decide +kernel

/-- T59 [S37]: a second home with WOZ value € 237.000 available for own use 243 of the 365 days:
exactly € 7.983,85, printed € 7.983 (5,06% of the WOZ value is € 11.992,20, printed € 11.992). -/
theorem t59 :
    heleEuroOmlaag (economischeHuurwaardeForfaitair 237000) = 11992 ∧
      voordeelEigenGebruik (economischeHuurwaardeForfaitair 237000) 243 365 = 14570523 / 1825 ∧
      heleEuroOmlaag (voordeelEigenGebruik (economischeHuurwaardeForfaitair 237000) 243 365) =
        7983 := by
  decide +kernel

/-- T60 [S2]: interest € 1.000 and a € 300 loss on shares: actual return € 700. -/
theorem t60 :
    werkelijkRendement ⟨1000, 0, 0, 0, 0, 0⟩ + werkelijkRendement ⟨0, 0, 1000, 700, 0, 0⟩ = 700 := by
  decide +kernel

/-- T61 [S2]: interest € 800 and a € 1.200 loss on crypto: actual return − € 400, which counts as
nil; the loss cannot be used in another year. -/
theorem t61 :
    werkelijkRendement ⟨800, 0, 0, 0, 0, 0⟩ + werkelijkRendement ⟨0, 0, 2000, 800, 0, 0⟩ = -400 ∧
      werkelijkRendementTenMinsteNihil (-400) = 0 := by
  decide +kernel

/-! ## Tegenbewijs: memorie van toelichting, Kamerstuk 36706 nr. 3 [S39] -/

/-- T63 (voorbeeld 1): begin € 100.000, end € 115.400, salary and interest put in € 45.400, private
spending € 40.000, interest € 400: vermogensaanwas € 10.000 and actual return € 10.400. -/
theorem t63 :
    vermogensaanwas ⟨400, 0, 100000, 115400, 45400, 40000⟩ = 10000 ∧
      werkelijkRendement ⟨400, 0, 100000, 115400, 45400, 40000⟩ = 10400 := by
  decide +kernel

/-- T64 (voorbeeld 2): a let property of € 350.000 and € 50.000 in the bank; rent € 16.000, interest
€ 400, painting € 1.000 paid (not deductible), improvement worth € 10.000: stortingen € 26.400,
onttrekkingen € 11.000, vermogensaanwas nil, actual return € 16.400. -/
theorem t64 :
    vermogensaanwas ⟨16000 + 400, 0, 400000, 415400, 16000 + 400 + 10000, 1000 + 10000⟩ = 0 ∧
      werkelijkRendement ⟨16000 + 400, 0, 400000, 415400, 16000 + 400 + 10000, 1000 + 10000⟩ =
        16400 := by
  decide +kernel

/-- The 2023 figures used in voorbeeld 3 of the MvT (only shares, so only the second percentage
matters): 6,17% and a heffingvrij vermogen of € 57.000. -/
@[modelkeuze "cijfers 2023 uit voorbeeld 3 van de MvT tegenbewijsregeling; alleen voor deze toets"]
def p2023Voorbeeld3 : Parameters where
  rendementBanktegoeden := 0
  rendementOverigeBezittingen := pct 6.17
  rendementSchulden := 0
  schuldendrempel := 0
  schuldendrempelPartners := 0
  heffingvrijVermogen := 57000
  tarief := pct 32

/-- T65 (voorbeeld 3): shares € 100.000: deemed 43.000 × 6,17% = € 2.653,10 (printed € 2.653); the
taxpayer shows an actual return of € 2.000, so box 3 income is € 2.000. The heffingvrij vermogen
does not reduce the actual return. -/
theorem t65 :
    voordeelUitSparenEnBeleggen p2023Voorbeeld3 ⟨0, 100000, 0⟩ = 26531 / 10 ∧
      heleEuroOmlaag (voordeelUitSparenEnBeleggen p2023Voorbeeld3 ⟨0, 100000, 0⟩) = 2653 ∧
      inkomenVoorPersoonsgebondenAftrek
        (voordeelUitSparenEnBeleggen p2023Voorbeeld3 ⟨0, 100000, 0⟩) (some 2000) = 2000 := by
  decide +kernel

/-- T66 (voorbeeld 4), the green investments only: € 40.000 to € 60.000 with € 1.000 interest
credited and € 15.000 bought (stortingen € 16.000): vermogensaanwas € 4.000, actual return
€ 5.000. The € 3.289 exemption (art. 5.32) is checked in `t66_vrijstelling`. -/
theorem t66 :
    vermogensaanwas ⟨1000, 0, 40000, 60000, 1000 + 15000, 0⟩ = 4000 ∧
      werkelijkRendement ⟨1000, 0, 40000, 60000, 1000 + 15000, 0⟩ = 5000 := by
  decide +kernel

/-- T67 (voorbeeld 5): partners split the joint grondslag 40/60 and have deemed amounts of € 5.000
and € 7.500; the joint actual return of € 10.000 is split the same way into € 4.000 and € 6.000, both
lower, so the actual return applies to both. -/
theorem t67 :
    toegerekendWerkelijkRendement (pct 40) 10000 = 4000 ∧
      toegerekendWerkelijkRendement (pct 60) 10000 = 6000 ∧
      inkomenVoorPersoonsgebondenAftrek 5000 (some 4000) = 4000 ∧
      inkomenVoorPersoonsgebondenAftrek 7500 (some 6000) = 6000 := by
  decide +kernel

/-- T68 (voorbeeld 6): shares worth € 100.000 sold to a relative for € 5.000: the withdrawal counts
at market value, so the actual return is nil. -/
theorem t68 : werkelijkRendement ⟨0, 0, 100000, 5000, 5000, 100000⟩ = 0 := by
  decide +kernel

/-- T70 (toelichting art. 5.31, voorbeeld 1): an annuity valued € 81.000 and then € 72.000 that pays
out € 9.000: vermogensaanwas nil. -/
theorem t70 : vermogensaanwas ⟨0, 0, 81000, 72000, 0, 9000⟩ = 0 := by
  decide +kernel

/-- T71 (toelichting art. 5.31, voorbeeld 2): a dwelling with WOZ value € 300.000 (2024) and
€ 320.000 (2025) delivered on 1 November 2024, 305 of 366 days: value on delivery € 316.666,67
(printed € 316.667); seller's aanwas € 16.666,67 (printed € 16.667), buyer's € 3.333,33 (printed
€ 3.333), together exactly the year's € 20.000. -/
theorem t71 :
    waardeWoningOpTijdstip 300000 320000 305 366 = 950000 / 3 ∧
      heleEuroRekenkundig (waardeWoningOpTijdstip 300000 320000 305 366) = 316667 ∧
      heleEuroRekenkundig (vermogensaanwas
        ⟨0, 0, 300000, 0, 0, waardeWoningOpTijdstip 300000 320000 305 366⟩) = 16667 ∧
      heleEuroRekenkundig (vermogensaanwas
        ⟨0, 0, 0, 320000, waardeWoningOpTijdstip 300000 320000 305 366, 0⟩) = 3333 ∧
      vermogensaanwas ⟨0, 0, 300000, 0, 0, waardeWoningOpTijdstip 300000 320000 305 366⟩ +
        vermogensaanwas ⟨0, 0, 0, 320000, waardeWoningOpTijdstip 300000 320000 305 366, 0⟩ = 20000 := by
  decide +kernel

/-- T72 (voorbeeld 3): as T71, but let: leegwaarderatio 84% on 1 January and 90% from 1 April, so
the dwelling counts for € 252.000, € 285.000 on delivery and € 288.000 at year end; seller's aanwas
€ 33.000, buyer's € 3.000. -/
theorem t72 :
    pct 90 * waardeWoningOpTijdstip 300000 320000 305 366 = 285000 ∧
      vermogensaanwas ⟨0, 0, pct 84 * 300000, 0, 0, pct 90 * waardeWoningOpTijdstip 300000 320000 305 366⟩ =
        33000 ∧
      vermogensaanwas ⟨0, 0, 0, pct 90 * 320000, pct 90 * waardeWoningOpTijdstip 300000 320000 305 366, 0⟩ =
        3000 := by
  decide +kernel

/-- T73 (voorbeeld 4): as T72, with a next-year WOZ value of € 340.000 of which € 20.000 comes from
an improvement. The caller leaves the improvement out of the end value (art. 5.31 lid 3: € 320.000,
90% of it € 288.000), and the printed results of T72 follow: € 285.000 on delivery, seller's aanwas
€ 33.000, buyer's € 3.000. -/
theorem t73 :
    pct 90 * waardeWoningOpTijdstip 300000 (340000 - 20000) 305 366 = 285000 ∧
      vermogensaanwas ⟨0, 0, pct 84 * 300000, 0, 0,
        pct 90 * waardeWoningOpTijdstip 300000 (340000 - 20000) 305 366⟩ = 33000 ∧
      vermogensaanwas ⟨0, 0, 0, pct 90 * (340000 - 20000),
        pct 90 * waardeWoningOpTijdstip 300000 (340000 - 20000) 305 366, 0⟩ = 3000 := by
  decide +kernel

/-! ## Cross-checks with own arithmetic (not official examples) -/

/-- Notes 12.1, single: bank € 40.000, shares € 200.000, loan € 50.000; actual return € 5.000
(interest 500, shares 7.000, loan interest − 2.500). Deemed € 7.814,48; with the tegenbewijsregeling
income is € 5.000 and tax € 1.800. Emigrating on 10 August (7 whole months) the deemed amount is
7/12 of it. -/
theorem notitie_12_1 :
    voordeelUitSparenEnBeleggen p2026Voorlopig ⟨40000, 200000, 50000⟩ = 7572233089 / 969000 ∧
      werkelijkRendement ⟨500 + 3000, 2500, 190000, 192850, 47500, 48650⟩ = 5000 ∧
      belastingBox3 p2026Voorlopig (belastbaarInkomenSparenEnBeleggen
        (voordeelUitSparenEnBeleggen p2026Voorlopig ⟨40000, 200000, 50000⟩) (some 5000) 0) = 1800 ∧
      naarTijdsgelang (voordeelUitSparenEnBeleggen p2026Voorlopig ⟨40000, 200000, 50000⟩) 7 =
        53005631623 / 11628000 := by
  decide +kernel

/-- Notes 12.2, partners 60/40: bank € 100.000, shares € 100.000, second home € 300.000, mortgage
€ 150.000. Deemed € 8.591,56 and € 5.727,71. With a proven economische huurwaarde of € 11.000 the
joint actual return is € 11.650, split € 6.990 / € 4.660, so both use it. -/
theorem notitie_12_2 :
    voordeelUitSparenEnBeleggenPartner p2026Voorlopig ⟨100000, 100000 + 300000, 150000⟩ (pct 60) =
        1600177871 / 186250 ∧
      voordeelUitSparenEnBeleggenPartner p2026Voorlopig ⟨100000, 100000 + 300000, 150000⟩ (pct 40) =
        1600177871 / 279375 ∧
      werkelijkRendement ⟨1400 + 1500 + 11000, 5250, 100000 + 100000 + 300000 - 150000,
        100000 + 97000 + 306000 - 150000, 0, 0⟩ = 11650 ∧
      inkomenVoorPersoonsgebondenAftrek
        (voordeelUitSparenEnBeleggenPartner p2026Voorlopig ⟨100000, 400000, 150000⟩ (pct 60))
        (some (toegerekendWerkelijkRendement (pct 60) 11650)) = 6990 ∧
      inkomenVoorPersoonsgebondenAftrek
        (voordeelUitSparenEnBeleggenPartner p2026Voorlopig ⟨100000, 400000, 150000⟩ (pct 40))
        (some (toegerekendWerkelijkRendement (pct 40) 11650)) = 4660 := by
  decide +kernel

/-! ## Exemptions and peildatumarbitrage

`Vermogen` has no decidable equality, so results are checked field by field. -/

/-- The wealth of T31 and T39 before exemptions: bank € 5.000, a foreign home of € 250.000 and green
investments of € 150.000 that are overige bezittingen. -/
@[modelkeuze "invoer van voorbeeld T31/T39 ([S25], [S26]); alleen voor deze toets"]
def vermogenT31 : VermogenVoorVrijstellingen :=
  { banktegoeden := 5000, overigeBezittingen := 250000, schulden := 0,
    groeneOverigeBezittingen := 150000 }

/-- T31 [S25] through the exemption wrapper: partners with bank € 5.000, green investments
(overige bezittingen) € 150.000 and a foreign home of € 250.000. «Groene beleggingen zijn
vrijgesteld tot € 26.715 per persoon. Dus voor u en uw fiscale partner is dat samen € 53.430.»
`naVrijstellingen` gives the wealth of `t31_exact` (overige bezittingen 96.570 + 250.000), the
exempt amount is € 53.430, and the printed voordeel € 13.814 and tax € 4.973 follow. -/
theorem t31_vrijstelling :
    (naVrijstellingen vrijstellingen2026 .metPartner vermogenT31).banktegoeden = 5000 ∧
      (naVrijstellingen vrijstellingen2026 .metPartner vermogenT31).overigeBezittingen = 346570 ∧
      (naVrijstellingen vrijstellingen2026 .metPartner vermogenT31).schulden = 0 ∧
      vrijgesteldeGroeneBeleggingen vrijstellingen2026 .metPartner vermogenT31 = 53430 ∧
      voordeelAfgerond p2026Voorlopig .metPartner
        (naVrijstellingen vrijstellingen2026 .metPartner vermogenT31) 1 2 heleEuroOmhoog = 13814 ∧
      belastingAfgerond p2026Voorlopig 13814 = 4973 := by
  decide +kernel

/-- T39 [S26] through the exemption wrapper with the 2025 amounts: green investments of € 150.000
with the partners' exemption of € 52.624 leave € 97.376, so the overige bezittingen are € 347.376
as in `t39`, and the printed voordeel € 13.781 follows. -/
theorem t39_vrijstelling :
    (naVrijstellingen vrijstellingen2025 .metPartner vermogenT31).banktegoeden = 5000 ∧
      (naVrijstellingen vrijstellingen2025 .metPartner vermogenT31).overigeBezittingen = 347376 ∧
      voordeelAfgerond p2025 .metPartner
        (naVrijstellingen vrijstellingen2025 .metPartner vermogenT31) 1 2 heleEuroRekenkundig =
          13781 := by
  decide +kernel

/-- [S27] Fiscale informatie 2026, 13.3.8, cash: «U en uw fiscale partner hebben samen € 1.500 aan
contant geld. U hebt 2 kinderen. 1 van de kinderen heeft € 1000, het andere heeft € 300. De
vrijstelling voor contant geld is dan € 1.344 voor u en uw fiscale partner. Voor het 1e kind is de
vrijstelling € 672. Voor het 2e kind is de vrijstelling € 300, omdat zijn bedrag niet boven het
bedrag van de vrijstelling uitkomt. In totaal telt dus € 484 mee bij uw bezittingen in box 3
(€ 1.500 - € 1.344 = € 156 voor u en uw fiscale partner en € 1000 - € 672 = € 328 voor uw kind).»
Each child is computed as a person of its own; art. 2.15 attributes
the result to a parent, which the model leaves to the caller. -/
theorem contantGeld_fisin2026 :
    contantGeldInAanmerking vrijstellingen2026 .metPartner 1500 = 156 ∧
      contantGeldInAanmerking vrijstellingen2026 .zonderPartner 1000 = 328 ∧
      contantGeldInAanmerking vrijstellingen2026 .zonderPartner 300 = 0 ∧
      contantGeldInAanmerking vrijstellingen2026 .metPartner 1500 +
          contantGeldInAanmerking vrijstellingen2026 .zonderPartner 1000 +
          contantGeldInAanmerking vrijstellingen2026 .zonderPartner 300 = 484 := by
  decide +kernel

/-- Illustrative 2023 rates of the art. 5.24 example in the MvT Overbruggingswet: 0,01% for
banktegoeden and 5,69% for overige bezittingen. Only the rendement is checked, so the other figures
do not matter; they are the 2023 heffingvrij vermogen and rate. -/
@[modelkeuze "illustratieve percentages van het voorbeeld peildatumarbitrage in de MvT Overbruggingswet (Kamerstuk 36204 nr. 3); alleen voor deze toets"]
def pMvTArbitrage : Parameters where
  rendementBanktegoeden := pct 0.01
  rendementOverigeBezittingen := pct 5.69
  rendementSchulden := 0
  schuldendrempel := 0
  schuldendrempelPartners := 0
  heffingvrijVermogen := 57000
  tarief := pct 32

/-- T44 [S40] (MvT Overbruggingswet, art. I onderdeel E): savings € 100.000 and overige bezittingen
€ 900.000 give a rendement of € 51.220 (situatie a). Selling all € 900.000 on 20 December and buying
back € 700.000 on 10 January leaves € 1.000.000 in the bank on 1 January: rendement € 100
(situatie b). Art. 5.24 lid 1 limits the correction to € 700.000 («In situatie b wordt het maximale
bedrag van de overige bezittingen waarvoor peildatumarbitrage kan hebben plaatsgevonden, beperkt
tot € 700.000»): bank € 300.000 and overige bezittingen € 700.000, rendement € 39.860. With business
reasons nothing changes. -/
theorem t44 :
    rendement pMvTArbitrage .zonderPartner ⟨100000, 900000, 0⟩ = 51220 ∧
      rendement pMvTArbitrage .zonderPartner ⟨1000000, 0, 0⟩ = 100 ∧
      arbitrageCorrectieOverigeBezittingen ⟨1000000, 0, 0⟩ ⟨900000, 700000, 300000, 0, 0, false⟩ =
        700000 ∧
      (naPeildatumarbitrage ⟨1000000, 0, 0⟩ ⟨900000, 700000, 300000, 0, 0, false⟩).banktegoeden =
        300000 ∧
      (naPeildatumarbitrage ⟨1000000, 0, 0⟩
        ⟨900000, 700000, 300000, 0, 0, false⟩).overigeBezittingen = 700000 ∧
      rendement pMvTArbitrage .zonderPartner
        (naPeildatumarbitrage ⟨1000000, 0, 0⟩ ⟨900000, 700000, 300000, 0, 0, false⟩) = 39860 ∧
      arbitrageCorrectieOverigeBezittingen ⟨1000000, 0, 0⟩ ⟨900000, 700000, 300000, 0, 0, true⟩ =
        0 := by
  decide +kernel

/-- [S35] Fiscale informatie 2025, 32: investments of € 100.000 sold on 12 December 2024 and bought
back on 20 January 2025; on 1 January the bank holds € 150.000 and the investments € 10.000, and
the taxpayer enters € 50.000 and € 110.000. «Verkocht u op 12 december geen € 100.000 maar
€ 80.000? Dan corrigeert u beide bedragen met € 80.000. Kocht u op 20 januari geen € 100.000 maar
€ 90.000? Dan corrigeert u beide bedragen met € 90.000.» The page gives no balances for the
variants; we fill them in: with € 80.000 sold, the bank holds € 130.000 and the investments
€ 30.000 on 1 January, and € 30.000 and € 130.000 after a purchase of € 100.000; with € 90.000
bought back, € 60.000 and € 100.000 after it. Only the printed corrections are the official
check. -/
theorem peildatumarbitrage_fisin2025 :
    (naPeildatumarbitrage ⟨150000, 10000, 0⟩ ⟨100000, 110000, 50000, 0, 0, false⟩).banktegoeden =
        50000 ∧
      (naPeildatumarbitrage ⟨150000, 10000, 0⟩
        ⟨100000, 110000, 50000, 0, 0, false⟩).overigeBezittingen = 110000 ∧
      arbitrageCorrectieOverigeBezittingen ⟨130000, 30000, 0⟩
        ⟨80000, 130000, 30000, 0, 0, false⟩ = 80000 ∧
      arbitrageCorrectieOverigeBezittingen ⟨150000, 10000, 0⟩
        ⟨100000, 100000, 60000, 0, 0, false⟩ = 90000 := by
  decide +kernel

/-- T66 [S39] (MvT Wet tegenbewijsregeling, voorbeeld 4), the exemption: green investments of
€ 40.000 on 1 January 2025 with an actual return of € 5.000 and the 2025 amount of € 26.312:
«€ 26.312/40.000 = 65,78% van het werkelijke rendement van de groene beleggingen van € 5.000 =
€ 3.289 is dan vrijgesteld.» So € 1.711 counts (art. 5.32 lid 1). -/
theorem t66_vrijstelling :
    werkelijkRendement ⟨1000, 0, 40000, 60000, 1000 + 15000, 0⟩ * (26312 / 40000) = 3289 ∧
      werkelijkRendementGroeneBeleggingen vrijstellingen2025 .zonderPartner
        ⟨1000, 0, 40000, 60000, 1000 + 15000, 0⟩ = 1711 := by
  decide +kernel

end NlTax.Box3.Tests
