import NlTax.Box3.Forfaitair
import NlTax.Box3.Tegenbewijs

/-!
# Tests: box 3 against official worked examples

Every test is checked by the kernel (`decide +kernel`). The sources print whole euros. So each
forfait example is checked twice: the exact statutory amount (`…_exact`, worked out separately from
the printed inputs), and the printed amount, reproduced with the Belastingdienst's rounding steps
(`voordeelAfgerond`). Those steps are practice, not law, and the rounding of the debt return is
passed per page because the pages differ. The parliamentary papers round to the nearest euro
(`heleEuroRekenkundig`).

Wealth is written `⟨bank, other assets, debts⟩`.

In this file
1. The forfait in 2026 and 2027, with the percentages for provisional assessments
2. The forfait in 2025
3. The forfait in parliamentary examples with other percentages
4. Let homes
5. The actual return: examples for 2025
6. The actual return: examples for 2026 and 2027
7. The actual return: the explanation of the law
8. Own examples
9. The exemptions and moves around 1 January

Sources (Belastingdienst unless another publisher is named, accessed 19 December 2026; the figures
for 2027 on 24 December 2026)
* [VA 2026] Box 3-inkomen op mijn voorlopige aanslag 2026; [VA 2026 Engels] its English version;
  [VA 2027] the page for 2027.
* [Box 3 2025] Box 3-inkomen over 2025.
* [Vakantiewoning] Fictief en werkelijk rendement van een vakantiewoning berekenen.
* [Rekenvoorbeelden] Rekenvoorbeelden berekening werkelijk rendement (year 2025).
* [Werkelijk rendement] Wat is mijn werkelijk rendement?
* [FI 2026] Fiscale informatie 2026, hoofdstuk 13 Bezittingen en schulden (box 3) and 29
  Belastingberekening; [FI 2027] the same chapters of Fiscale informatie 2027; [FI 2025] Fiscale
  informatie 2025, hoofdstuk 32 Peildatumarbitrage.
* [C-biljet 2025] Toelichting C-biljet 2025 (IB 316 - 1T51FD).
* [MvT 36204] Memorie van toelichting Overbruggingswet box 3, Kamerstuk 36204, nr. 3.
* [MvA 36204] Memorie van antwoord Overbruggingswet box 3, Kamerstuk 36204, C.
* [MvT 36706] Memorie van toelichting Wet tegenbewijsregeling box 3, Kamerstuk 36706, nr. 3.

No official example was found for art. 5.10 a, 5.31a, 5.31b, 5.32a, Invoeringswet IB 2001 onderdeel
AN, UB IB 2001 art. 17a lid 4 and 6 and art. 17b, second sentence. Results about them are in
`NlTax.Theorems.Box3Vrijstellingen`.

Official figures the 2025 law does not give
* [Rekenvoorbeelden] prints five deemed amounts that do not follow from the 2025 figures. The
  outcome of each example is the same with the exact 2025 amounts used here.
  - Crypto: 1.238 uses the 2026 figures (6% and € 59.357); the 2025 law gives 1.312,18.
  - Partners with a debt: 3.629 uses the 2026 figures without the debt threshold; 2025 gives
    4.018,58.
  - Partners, all to one: 5.598; 2025 gives 5.487,60.
  - The two examples with a second home both print 6.571, although only one has a debt of € 100.000;
    2025 gives 6.638,87 and 5.136,96.
* An example in Fiscale informatie 2025 (15.517) uses 1,44% and 2,62%, not the final 1,37% and
  2,70%.

Official figures the 2027 law does not give
* [FI 2027] 13.5 prints a heffingsvrij vermogen of € 60.098 (€ 120.196 for partners). Art. 5.5 says
  € 60.280, as hoofdstuk 29 and [VA 2027] do.
* [FI 2027] 29.2.3 prints a grondslag of € 454.443 in its example, which is the one with the amounts
  of 2026. The percentage and the result next to it use the right € 453.620.
* [VA 2027] prints the bank percentage once as 1,278%. The € 63 it works out is 1,27%.
-/

namespace NlTax.Box3.Tests

/-! ## 1. The forfait in 2026 and 2027, with the percentages for provisional assessments -/

/-- [VA 2026], a single saver with € 150.000: exactly € 1.160,23 of deemed return and € 417,68 of
tax. -/
theorem va2026_spaarder_exact :
    voordeelUitSparenEnBeleggen p2026Voorlopig ⟨150000, 0, 0⟩ = 725144 / 625 ∧
      belastingBox3 p2026Voorlopig (voordeelUitSparenEnBeleggen p2026Voorlopig ⟨150000, 0, 0⟩) =
        6526296 / 15625 := by
  decide +kernel

/-- [VA 2026], the printed steps: rendement € 1.920, grondslag € 90.643, voordeel € 1.160, tax
€ 417. -/
theorem va2026_spaarder_gepubliceerd :
    rendement p2026Voorlopig .zonderPartner ⟨150000, 0, 0⟩ = 1920 ∧
      grondslagSparenEnBeleggen p2026Voorlopig .zonderPartner ⟨150000, 0, 0⟩ = 90643 ∧
      voordeelAfgerond p2026Voorlopig .zonderPartner ⟨150000, 0, 0⟩ 1 2 heleEuroOmhoog = 1160 ∧
      belastingAfgerond p2026Voorlopig 1160 = 417 := by
  decide +kernel

/-- [VA 2026], partners with € 150.000 in the bank, half each: exactly € 200,23 each. -/
theorem va2026_spaarderMetPartner_exact :
    voordeelUitSparenEnBeleggenPartner p2026Voorlopig ⟨150000, 0, 0⟩ (1 / 2) = 125144 / 625 ∧
      belastingBox3 p2026Voorlopig
        (voordeelUitSparenEnBeleggenPartner p2026Voorlopig ⟨150000, 0, 0⟩ (1 / 2)) =
        1126296 / 15625 := by
  decide +kernel

/-- [VA 2026]: printed joint grondslag € 31.286, and € 200 with tax € 72 per partner. -/
theorem va2026_spaarderMetPartner_gepubliceerd :
    grondslagSparenEnBeleggen p2026Voorlopig .metPartner ⟨150000, 0, 0⟩ = 31286 ∧
      voordeelAfgerond p2026Voorlopig .metPartner ⟨150000, 0, 0⟩ (1 / 2) 2 heleEuroOmhoog = 200 ∧
      belastingAfgerond p2026Voorlopig 200 = 72 := by
  decide +kernel

/-- [VA 2026], single, bank € 150.000, shares € 75.000, a second home of € 200.000 and a debt of
€ 100.000: exactly € 12.966,21. -/
theorem va2026_gemengd_exact :
    voordeelUitSparenEnBeleggen p2026Voorlopig ⟨150000, 275000, 100000⟩ = 7105481353 / 548000 ∧
      rendementsgrondslag p2026Voorlopig .zonderPartner ⟨150000, 275000, 100000⟩ = 328800 := by
  decide +kernel

/-- [VA 2026]: printed rendement € 15.822, voordeel € 12.964 and tax € 4.667 (debt return 2.597,40
rounded up). -/
theorem va2026_gemengd_gepubliceerd :
    rendementAfgerond p2026Voorlopig .zonderPartner ⟨150000, 275000, 100000⟩ heleEuroOmhoog =
      15822 ∧
      voordeelAfgerond p2026Voorlopig .zonderPartner ⟨150000, 275000, 100000⟩ 1 2 heleEuroOmhoog =
        12964 ∧
      belastingAfgerond p2026Voorlopig 12964 = 4667 := by
  decide +kernel

/-- [VA 2026 Engels] rounds the same debt return down, so its voordeel is € 12.965, with the same
tax of € 4.667. -/
theorem va2026_gemengd_gepubliceerdEngels :
    voordeelAfgerond p2026Voorlopig .zonderPartner ⟨150000, 275000, 100000⟩ 1 2 heleEuroOmlaag =
      12965 ∧
      belastingAfgerond p2026Voorlopig 12965 = 4667 := by
  decide +kernel

/-- [VA 2026], the same wealth with a partner, half each: exactly € 5.120,53 each. -/
theorem va2026_gemengdMetPartner_exact :
    voordeelUitSparenEnBeleggenPartner p2026Voorlopig ⟨150000, 275000, 100000⟩ (1 / 2) =
      4257721659 / 831500 := by
  decide +kernel

/-- [VA 2026]: printed € 5.119 and tax € 1.842 per partner. -/
theorem va2026_gemengdMetPartner_gepubliceerd :
    voordeelAfgerond p2026Voorlopig .metPartner ⟨150000, 275000, 100000⟩ (1 / 2) 2 heleEuroOmhoog =
      5119 ∧
      belastingAfgerond p2026Voorlopig 5119 = 1842 := by
  decide +kernel

/-- [VA 2026], partners with bank € 5.000, green investments € 150.000 of which € 53.430 exempt and
a foreign home of € 250.000, everything to one partner: exactly € 13.815,05. The exemption itself is
checked in `va2026_groen_vrijstelling`. -/
theorem va2026_groen_exact :
    voordeelUitSparenEnBeleggenPartner p2026Voorlopig ⟨5000, 150000 - 53430 + 250000, 0⟩ 1 =
      12142392548 / 878925 := by
  decide +kernel

/-- [VA 2026]: printed € 13.814 and tax € 4.973. -/
theorem va2026_groen_gepubliceerd :
    voordeelAfgerond p2026Voorlopig .metPartner ⟨5000, 346570, 0⟩ 1 2 heleEuroOmhoog = 13814 ∧
      belastingAfgerond p2026Voorlopig 13814 = 4973 := by
  decide +kernel

/-- [FI 2026] hoofdstuk 29, single, bank € 350.000, a second home of € 250.000, debt € 90.000:
exactly € 15.171,04, which rounds down to the printed € 15.171. -/
theorem fi2026_tweedeWoning_exact :
    voordeelUitSparenEnBeleggen p2026Voorlopig ⟨350000, 250000, 90000⟩ = 38974395009 / 2569000 ∧
      heleEuroOmlaag (voordeelUitSparenEnBeleggen p2026Voorlopig ⟨350000, 250000, 90000⟩) =
        15171 := by
  decide +kernel

/-- [FI 2026]: the rounding steps give the printed € 15.171 with 3 decimals. With the 88,44% the
page prints (2 decimals) they would give € 15.170. -/
theorem fi2026_tweedeWoning_gepubliceerd :
    voordeelAfgerond p2026Voorlopig .zonderPartner ⟨350000, 250000, 90000⟩ 1 3 heleEuroOmlaag =
      15171 ∧
      voordeelAfgerond p2026Voorlopig .zonderPartner ⟨350000, 250000, 90000⟩ 1 2 heleEuroOmlaag =
        15170 := by
  decide +kernel

/-- [VA 2027], a single saver with € 150.000: exactly € 1.139,44 and € 410,20 of tax, printed
€ 1.139 and € 410. -/
theorem va2027_spaarder :
    voordeelUitSparenEnBeleggen p2027Voorlopig ⟨150000, 0, 0⟩ = 284861 / 250 ∧
      belastingBox3 p2027Voorlopig (voordeelUitSparenEnBeleggen p2027Voorlopig ⟨150000, 0, 0⟩) =
        2563749 / 6250 ∧
      voordeelAfgerond p2027Voorlopig .zonderPartner ⟨150000, 0, 0⟩ 1 2 heleEuroOmhoog = 1139 ∧
      belastingAfgerond p2027Voorlopig 1139 = 410 := by
  decide +kernel

/-- [VA 2027], partners with € 150.000 in the bank, half each: exactly € 186,94 each, printed € 186
with tax € 66. -/
theorem va2027_spaarderMetPartner :
    voordeelUitSparenEnBeleggenPartner p2027Voorlopig ⟨150000, 0, 0⟩ (1 / 2) = 23368 / 125 ∧
      voordeelAfgerond p2027Voorlopig .metPartner ⟨150000, 0, 0⟩ (1 / 2) 2 heleEuroOmhoog = 186 ∧
      belastingAfgerond p2027Voorlopig 186 = 66 := by
  decide +kernel

/-- [VA 2027], single, bank € 150.000, shares € 75.000, a second home of € 200.000 and a debt of
€ 100.000: exactly € 13.648,37 and € 4.913,41 of tax, printed € 13.647 and € 4.913. The page rounds
36% of € 13.647 (4.912,92) to the nearest euro; its other examples round down. -/
theorem va2027_gemengd :
    voordeelUitSparenEnBeleggen p2027Voorlopig ⟨150000, 275000, 100000⟩ = 408086283 / 29900 ∧
      belastingBox3 p2027Voorlopig
        (voordeelUitSparenEnBeleggen p2027Voorlopig ⟨150000, 275000, 100000⟩) =
        3672776547 / 747500 ∧
      voordeelAfgerond p2027Voorlopig .zonderPartner ⟨150000, 275000, 100000⟩ 1 2 heleEuroOmhoog =
        13647 ∧
      heleEuroRekenkundig (p2027Voorlopig.tarief * 13647) = 4913 := by
  decide +kernel

/-- [VA 2027], the same wealth with a partner, half each: exactly € 5.364,13 each, printed € 5.362
with tax € 1.930. -/
theorem va2027_gemengdMetPartner :
    voordeelUitSparenEnBeleggenPartner p2027Voorlopig ⟨150000, 275000, 100000⟩ (1 / 2) =
        446295619 / 83200 ∧
      voordeelAfgerond p2027Voorlopig .metPartner ⟨150000, 275000, 100000⟩ (1 / 2) 2
        heleEuroOmhoog = 5362 ∧
      belastingAfgerond p2027Voorlopig 5362 = 1930 := by
  decide +kernel

/-- [FI 2027] 29.2.3, single, bank € 350.000, a second home of € 250.000, debt € 90.000: exactly
€ 15.836,67, printed € 15.836 («88,27% x € 17.941»). The grondslag is € 453.620; the € 454.443 on
the page is the one with the debt threshold and the heffingvrij vermogen of 2026. -/
theorem fi2027_tweedeWoning :
    voordeelUitSparenEnBeleggen p2027Voorlopig ⟨350000, 250000, 90000⟩ = 8138464463 / 513900 ∧
      voordeelAfgerond p2027Voorlopig .zonderPartner ⟨350000, 250000, 90000⟩ 1 2 heleEuroOmhoog =
        15836 ∧
      grondslagSparenEnBeleggen p2027Voorlopig .zonderPartner ⟨350000, 250000, 90000⟩ = 453620 ∧
      grondslagSparenEnBeleggen p2026Voorlopig .zonderPartner ⟨350000, 250000, 90000⟩ = 454443 := by
  decide +kernel

/-- The 2026 figures without the partners' debt threshold. [Vakantiewoning] applies no threshold to
its two non-resident owners (afdeling 7.4, not modelled), but does give both the heffingvrij
vermogen. -/
@[modelkeuze "twee buitenlandse eigenaren zonder schuldendrempel; alleen voor deze toets"]
def p2026ZonderPartnerdrempel : Parameters := { p2026Voorlopig with schuldendrempelPartners := 0 }

/-- [Vakantiewoning], two owners of a holiday home of € 250.000 with a debt of € 100.000, everything
to one: exactly € 2.565,45. -/
theorem vakantiewoning_eigenGebruik_exact :
    voordeelUitSparenEnBeleggenPartner p2026ZonderPartnerdrempel ⟨0, 250000, 100000⟩ 1 =
      641363 / 250 := by
  decide +kernel

/-- [Vakantiewoning]: printed € 2.564 and tax € 923. -/
theorem vakantiewoning_eigenGebruik_gepubliceerd :
    voordeelAfgerond p2026ZonderPartnerdrempel .metPartner ⟨0, 250000, 100000⟩ 1 2 heleEuroOmhoog =
      2564 ∧
      belastingAfgerond p2026ZonderPartnerdrempel 2564 = 923 := by
  decide +kernel

/-- [Vakantiewoning], partners with a let holiday home of € 200.000, half each: exactly € 2.438,58
each. -/
theorem vakantiewoning_verhuurd_exact :
    voordeelUitSparenEnBeleggenPartner p2026Voorlopig ⟨0, 200000, 0⟩ (1 / 2) = 121929 / 50 := by
  decide +kernel

/-- [Vakantiewoning]: printed € 2.438 and tax € 877 per partner. -/
theorem vakantiewoning_verhuurd_gepubliceerd :
    voordeelAfgerond p2026Voorlopig .metPartner ⟨0, 200000, 0⟩ (1 / 2) 2 heleEuroOmhoog = 2438 ∧
      belastingAfgerond p2026Voorlopig 2438 = 877 := by
  decide +kernel

/-- The 2026 figures as printed in the statute on 1 January 2026, replaced on 21 February 2026 with
effect from 1 January 2025 (Stcrt. 2026, 3708).

Art. 5.2 lid 2 then read «1,44% van de waarde van de banktegoeden» and «verminderd met 2,61% van de
waarde van de schulden», the final percentages for 2024 (Stcrt. 2025, 8295). Kept for examples that
used them. -/
@[artikel "Wet IB 2001" "5.2 lid 2 (tekst per 2026-01-01, vervangen door Stcrt. 2026, 3708)"]
def p2026WettekstPer20260101 : Parameters :=
  { p2026Wettekst with
    rendementBanktegoeden := pct 1.44
    rendementSchulden := pct 2.61 }

/-- Own arithmetic: with the statute text of 1 January 2026 (1,44%) the saver of
`va2026_spaarder_exact` has € 1.305,26 instead of € 1.160,23, so the choice of figures matters. -/
theorem spaarder_wettekstPer20260101 :
    voordeelUitSparenEnBeleggen p2026WettekstPer20260101 ⟨150000, 0, 0⟩ = 815787 / 625 := by
  decide +kernel

/-- Own arithmetic: with the statute text that applies to 2026 today (1,37%) the same saver has
€ 1.241,81. -/
theorem spaarder_wettekst :
    voordeelUitSparenEnBeleggen p2026Wettekst ⟨150000, 0, 0⟩ = 12418091 / 10000 := by
  decide +kernel

/-! ## 2. The forfait in 2025 (final percentages) -/

/-- [Box 3 2025], a single saver with € 150.000: exactly € 1.264,73, printed € 1.264 and tax
€ 455. -/
theorem bd2025_spaarder :
    voordeelUitSparenEnBeleggen p2025 ⟨150000, 0, 0⟩ = 3161823 / 2500 ∧
      voordeelAfgerond p2025 .zonderPartner ⟨150000, 0, 0⟩ 1 2 heleEuroRekenkundig = 1264 ∧
      belastingAfgerond p2025 1264 = 455 := by
  decide +kernel

/-- [Box 3 2025], partners with € 150.000 in the bank, half each: exactly € 237,23, printed € 237
and tax € 85. -/
theorem bd2025_spaarderMetPartner :
    voordeelUitSparenEnBeleggenPartner p2025 ⟨150000, 0, 0⟩ (1 / 2) = 593073 / 2500 ∧
      voordeelAfgerond p2025 .metPartner ⟨150000, 0, 0⟩ (1 / 2) 2 heleEuroRekenkundig = 237 ∧
      belastingAfgerond p2025 237 = 85 := by
  decide +kernel

/-- [Box 3 2025], single, bank € 150.000, shares € 75.000, a second home of € 200.000 and a debt of
€ 100.000: exactly € 12.885,93, printed € 12.885 and tax € 4.638. -/
theorem bd2025_gemengd :
    voordeelUitSparenEnBeleggen p2025 ⟨150000, 275000, 100000⟩ = 882685917 / 68500 ∧
      voordeelAfgerond p2025 .zonderPartner ⟨150000, 275000, 100000⟩ 1 2 heleEuroRekenkundig =
        12885 ∧
      belastingAfgerond p2025 12885 = 4638 := by
  decide +kernel

/-- [Box 3 2025], the same wealth with a partner, half each: exactly € 5.136,96, printed € 5.135 and
tax € 1.848. -/
theorem bd2025_gemengdMetPartner :
    voordeelUitSparenEnBeleggenPartner p2025 ⟨150000, 275000, 100000⟩ (1 / 2) =
        1067844627 / 207875 ∧
      voordeelAfgerond p2025 .metPartner ⟨150000, 275000, 100000⟩ (1 / 2) 2 heleEuroRekenkundig =
        5135 ∧
      belastingAfgerond p2025 5135 = 1848 := by
  decide +kernel

/-- [Box 3 2025], partners with bank € 5.000, green investments € 150.000 minus the € 52.624
exemption and a foreign home of € 250.000, all to one: exactly € 13.784,40, printed € 13.781 and tax
€ 4.961. -/
theorem bd2025_groen :
    voordeelUitSparenEnBeleggenPartner p2025 ⟨5000, 150000 - 52624 + 250000, 0⟩ 1 =
        379475893693 / 27529375 ∧
      voordeelAfgerond p2025 .metPartner ⟨5000, 347376, 0⟩ 1 2 heleEuroRekenkundig = 13781 ∧
      belastingAfgerond p2025 13781 = 4961 := by
  decide +kernel

/-- [C-biljet 2025], the proration only: a home sold on 23 September counts for the 8 whole months
January to August. The form corrects for the other 4/12: € 4.704 of the return on € 240.000, € 524
of the debt return on € 60.000 and € 457,63 of that on € 52.400, printed € 458. The form is for
non-residents, whose art. 7.7 lid 4 has the words of art. 5.2 lid 6; 2,62% was the provisional debt
percentage for 2025. -/
theorem cBiljet2025_tijdsgelang :
    pct 5.88 * 240000 - naarTijdsgelang (pct 5.88 * 240000) 8 = 4704 ∧
      pct 2.62 * 60000 - naarTijdsgelang (pct 2.62 * 60000) 8 = 524 ∧
      pct 2.62 * (60000 - 7600) - naarTijdsgelang (pct 2.62 * (60000 - 7600)) 8 = 34322 / 75 ∧
      heleEuroRekenkundig
        (pct 2.62 * (60000 - 7600) - naarTijdsgelang (pct 2.62 * (60000 - 7600)) 8) = 458 := by
  decide +kernel

/-! ## 3. The forfait in parliamentary examples with other percentages -/

/-- The illustrative figures of [MvT 36204]: 0,1% / 5% / 3% and a heffingvrij vermogen of € 50.000.
Its debts are given after the threshold, so the threshold is 0. The rate is not used. -/
@[modelkeuze "illustratieve percentages uit Kamerstuk 36204 nr. 3; alleen voor deze toets"]
def pMvTOverbrugging : Parameters where
  rendementBanktegoeden := pct 0.1
  rendementOverigeBezittingen := pct 5
  rendementSchulden := pct 3
  schuldendrempel := 0
  schuldendrempelPartners := 0
  heffingvrijVermogen := 50000
  tarief := pct 32

/-- [MvT 36204], bank € 100.000, other assets € 200.000, debts € 100.000: rendement € 7.100,
effective percentage 3,55%, grondslag € 150.000 and voordeel € 5.325, all exact as printed. -/
theorem mvt36204_voorbeeld :
    rendement pMvTOverbrugging .zonderPartner ⟨100000, 200000, 100000⟩ = 7100 ∧
      effectiefRendementspercentage pMvTOverbrugging .zonderPartner ⟨100000, 200000, 100000⟩ =
        pct 3.55 ∧
      grondslagSparenEnBeleggen pMvTOverbrugging .zonderPartner ⟨100000, 200000, 100000⟩ = 150000 ∧
      voordeelUitSparenEnBeleggen pMvTOverbrugging ⟨100000, 200000, 100000⟩ = 5325 := by
  decide +kernel

/-- The estimated 2023 figures of [MvA 36204]: 0,36% / 6,17% / 2,57%, heffingvrij vermogen
€ 57.000, rate 32%, no debt threshold. -/
@[modelkeuze "geschatte percentages 2023 uit Kamerstuk 36204 C; alleen voor deze toets"]
def pMvAOverbrugging : Parameters where
  rendementBanktegoeden := pct 0.36
  rendementOverigeBezittingen := pct 6.17
  rendementSchulden := pct 2.57
  schuldendrempel := 0
  schuldendrempelPartners := 0
  heffingvrijVermogen := 57000
  tarief := pct 32

/-- [MvA 36204], other assets € 250.000 and debt € 50.000: rendement € 14.140, printed voordeel
€ 10.110 and tax € 3.235 (from 10.110,10 and 3.235,23). -/
theorem mva36204_met_schuld :
    rendement pMvAOverbrugging .zonderPartner ⟨0, 250000, 50000⟩ = 14140 ∧
      heleEuroRekenkundig (voordeelUitSparenEnBeleggen pMvAOverbrugging ⟨0, 250000, 50000⟩) =
        10110 ∧
      heleEuroRekenkundig (belastingBox3 pMvAOverbrugging
        (voordeelUitSparenEnBeleggen pMvAOverbrugging ⟨0, 250000, 50000⟩)) = 3235 := by
  decide +kernel

/-- [MvA 36204], bank € 57.000 and other assets € 50.000: printed rendement € 3.290, voordeel
€ 1.537 and tax € 492 (from 3.290,20, 1.537,48 and 491,99). -/
theorem mva36204_bank_en_overig :
    heleEuroRekenkundig (rendement pMvAOverbrugging .zonderPartner ⟨57000, 50000, 0⟩) = 3290 ∧
      heleEuroRekenkundig (voordeelUitSparenEnBeleggen pMvAOverbrugging ⟨57000, 50000, 0⟩) = 1537 ∧
      heleEuroRekenkundig (belastingBox3 pMvAOverbrugging
        (voordeelUitSparenEnBeleggen pMvAOverbrugging ⟨57000, 50000, 0⟩)) = 492 := by
  decide +kernel

/-- [MvA 36204], other assets € 1.000.000: rendement € 61.700, printed voordeel € 58.183 and tax
€ 18.619 (from 58.183,10 and 18.618,59). -/
theorem mva36204_miljoen :
    rendement pMvAOverbrugging .zonderPartner ⟨0, 1000000, 0⟩ = 61700 ∧
      heleEuroRekenkundig (voordeelUitSparenEnBeleggen pMvAOverbrugging ⟨0, 1000000, 0⟩) = 58183 ∧
      heleEuroRekenkundig (belastingBox3 pMvAOverbrugging
        (voordeelUitSparenEnBeleggen pMvAOverbrugging ⟨0, 1000000, 0⟩)) = 18619 := by
  decide +kernel

/-! ## 4. Let homes (leegwaarderatio) -/

/-- [FI 2026] and [FI 2027] hoofdstuk 13, a home with WOZ value € 246.000 let for € 675 a month
(€ 750 minus € 75 for furnishing): the yearly rent of € 8.100 is 3,29% of the WOZ value, so 90%
counts: € 221.400. -/
theorem fi2026_verhuurdeWoning :
    jaarhuur (750 - 75) = 8100 ∧
      waardeVerhuurdeWoning 246000 (jaarhuur (750 - 75)) = 221400 := by
  decide +kernel

/-- [FI 2026] and [FI 2027], WOZ value € 180.000, a yearly ground rent of € 300, let for € 450 a
month: the value first goes down by 17 × € 300 to € 174.900. The rent of € 5.400 is 3,09% of that,
so 90% counts: € 157.410. -/
theorem fi2026_verhuurdeWoningErfpacht :
    wozNaErfpacht 180000 300 = 174900 ∧
      waardeVerhuurdeWoning (wozNaErfpacht 180000 300) (jaarhuur 450) = 157410 := by
  decide +kernel

/-- [FI 2026] and [FI 2027], a let room of 30 m² in a home of 150 m² with WOZ value € 270.000:
€ 54.000 of the WOZ value belongs to the room. -/
theorem fi2026_verhuurdeKamer : wozVerhuurdDeel 270000 30 150 = 54000 := by
  decide +kernel

/-- Own arithmetic: with WOZ value € 300.000 a yearly rent of € 15.000 gives a value of € 285.000,
and one euro of rent more gives € 300.000. -/
theorem leegwaarderatio_klif :
    waardeWoning 300000 15000 true false = 285000 ∧
      waardeWoning 300000 15001 true false = 300000 := by
  decide +kernel

/-! ## 5. The actual return: examples for 2025 [Rekenvoorbeelden]

The actual return is computed per kind of asset, as the page does, and added up. -/

/-- A single saver with € 150.000 and € 1.875 of interest: the actual return is higher than the
deemed 1.264,73, so the deemed amount stays. -/
theorem rekenvoorbeeld_spaarderHogeRente :
    werkelijkRendement { reguliereVoordelen := 1875, saldoBegin := 150000, saldoEinde := 150000 } =
        1875 ∧
      inkomenVoorPersoonsgebondenAftrek (voordeelUitSparenEnBeleggen p2025 ⟨150000, 0, 0⟩)
        (some (werkelijkRendement
          { reguliereVoordelen := 1875, saldoBegin := 150000, saldoEinde := 150000 })) =
        voordeelUitSparenEnBeleggen p2025 ⟨150000, 0, 0⟩ := by
  decide +kernel

/-- The same saver with € 1.050 of interest: the actual return is lower, so box 3 income is
€ 1.050. -/
theorem rekenvoorbeeld_spaarderLageRente :
    inkomenVoorPersoonsgebondenAftrek (voordeelUitSparenEnBeleggen p2025 ⟨150000, 0, 0⟩)
      (some (werkelijkRendement
        { reguliereVoordelen := 1050, saldoBegin := 150000, saldoEinde := 150000 })) = 1050 := by
  decide +kernel

/-- Savings of € 100.000 with € 1.200 of interest, and shares that go from € 150.000 to € 160.000
with € 1.200 bought, € 3.000 sold and € 500 of dividend: actual return 1.200 + 12.300 = 13.500. The
printed deemed amount of € 7.838 is lower, so it stays. -/
theorem rekenvoorbeeld_aandelen :
    werkelijkRendement
        { reguliereVoordelen := 500, saldoBegin := 150000, saldoEinde := 160000,
          stortingen := 1200, onttrekkingen := 3000 } = 12300 ∧
      werkelijkRendement
          { reguliereVoordelen := 1200, saldoBegin := 100000, saldoEinde := 100000 } +
        werkelijkRendement
          { reguliereVoordelen := 500, saldoBegin := 150000, saldoEinde := 160000,
            stortingen := 1200, onttrekkingen := 3000 } = 13500 ∧
      voordeelAfgerond p2025 .zonderPartner ⟨100000, 150000, 0⟩ 1 2 heleEuroRekenkundig = 7838 ∧
      inkomenVoorPersoonsgebondenAftrek (voordeelUitSparenEnBeleggen p2025 ⟨100000, 150000, 0⟩)
        (some 13500) = voordeelUitSparenEnBeleggen p2025 ⟨100000, 150000, 0⟩ := by
  decide +kernel

/-- Crypto that goes from € 80.000 to € 90.000 with € 5.000 bought and € 17.000 sold: actual return
€ 22.000, far above the deemed 1.312,18 (the page prints 1.238, with 2026 figures). -/
theorem rekenvoorbeeld_crypto :
    werkelijkRendement
        { saldoBegin := 80000, saldoEinde := 90000, stortingen := 5000,
          onttrekkingen := 17000 } = 22000 ∧
      voordeelUitSparenEnBeleggen p2025 ⟨0, 80000, 0⟩ = 820113 / 625 ∧
      inkomenVoorPersoonsgebondenAftrek (voordeelUitSparenEnBeleggen p2025 ⟨0, 80000, 0⟩)
        (some 22000) = voordeelUitSparenEnBeleggen p2025 ⟨0, 80000, 0⟩ := by
  decide +kernel

/-- Partners with € 350.000 of savings, half each, and € 3.500 of interest: € 1.750 each is more
than the deemed 1.607,23 (printed 1.606), so the deemed amount stays. -/
theorem rekenvoorbeeld_partnersHogeRente :
    toegerekendWerkelijkRendement (1 / 2) (werkelijkRendement
        { reguliereVoordelen := 3500, saldoBegin := 350000, saldoEinde := 350000 }) = 1750 ∧
      voordeelAfgerond p2025 .metPartner ⟨350000, 0, 0⟩ (1 / 2) 2 heleEuroRekenkundig = 1606 ∧
      inkomenVoorPersoonsgebondenAftrek
        (voordeelUitSparenEnBeleggenPartner p2025 ⟨350000, 0, 0⟩ (1 / 2)) (some 1750) =
        voordeelUitSparenEnBeleggenPartner p2025 ⟨350000, 0, 0⟩ (1 / 2) := by
  decide +kernel

/-- The same partners with € 2.500 of interest: € 1.250 each is lower, so that is the box 3 income
of each. -/
theorem rekenvoorbeeld_partnersLageRente :
    inkomenVoorPersoonsgebondenAftrek
      (voordeelUitSparenEnBeleggenPartner p2025 ⟨350000, 0, 0⟩ (1 / 2))
      (some (toegerekendWerkelijkRendement (1 / 2) (werkelijkRendement
        { reguliereVoordelen := 2500, saldoBegin := 350000, saldoEinde := 350000 }))) = 1250 := by
  decide +kernel

/-- Partners, all to one: savings € 100.000 with € 2.000 of interest, shares from € 150.000 to
€ 151.000. The actual return of € 3.000 is lower than the deemed 5.487,60, so income is € 3.000 for
one partner and nil for the other. -/
theorem rekenvoorbeeld_partnersAllesBijEen :
    gezamenlijkWerkelijkRendement
        (werkelijkRendement
          { reguliereVoordelen := 2000, saldoBegin := 100000, saldoEinde := 100000 })
        (werkelijkRendement { saldoBegin := 150000, saldoEinde := 151000 }) = 3000 ∧
      inkomenVoorPersoonsgebondenAftrek
        (voordeelUitSparenEnBeleggenPartner p2025 ⟨100000, 150000, 0⟩ 1)
        (some (toegerekendWerkelijkRendement 1 3000)) = 3000 ∧
      inkomenVoorPersoonsgebondenAftrek
        (voordeelUitSparenEnBeleggenPartner p2025 ⟨100000, 150000, 0⟩ 0)
        (some (toegerekendWerkelijkRendement 0 3000)) = 0 := by
  decide +kernel

/-- The same partners, with shares that end at € 160.000 (€ 1.200 bought, € 3.000 sold, € 700 of
dividend) and a debt of € 50.000 with € 1.500 of interest paid: actual return 2.000 + 12.500 − 1.500
= 13.000, more than the deemed 4.018,58. -/
theorem rekenvoorbeeld_partnersMetSchuld :
    werkelijkRendement
          { reguliereVoordelen := 2000, saldoBegin := 100000, saldoEinde := 100000 } +
        werkelijkRendement
          { reguliereVoordelen := 700, saldoBegin := 150000, saldoEinde := 160000,
            stortingen := 1200, onttrekkingen := 3000 } +
        werkelijkRendement
          { negatieveReguliereVoordelen := 1500, saldoBegin := -50000,
            saldoEinde := -50000 } = 13000 ∧
      inkomenVoorPersoonsgebondenAftrek
        (voordeelUitSparenEnBeleggenPartner p2025 ⟨100000, 150000, 50000⟩ 1) (some 13000) =
        voordeelUitSparenEnBeleggenPartner p2025 ⟨100000, 150000, 50000⟩ 1 := by
  decide +kernel

/-- Partners, half each: savings € 150.000 with € 2.000 of interest, shares from € 75.000 to
€ 77.000, and a second home let without tenant protection (so at its full WOZ value) that goes from
€ 200.000 to € 205.000 with € 1.300 of rent a month. The actual return is € 24.600, € 12.300 each,
above the deemed 6.638,87 each. -/
theorem rekenvoorbeeld_verhuurdeTweedeWoning :
    werkelijkRendement
          { reguliereVoordelen := 2000, saldoBegin := 150000, saldoEinde := 150000 } +
        werkelijkRendement { saldoBegin := 75000, saldoEinde := 77000 } +
        werkelijkRendement
          { reguliereVoordelen := jaarhuur (1500 - 200),
            saldoBegin := waardeWoning 200000 0 false false,
            saldoEinde := waardeWoning 205000 0 false false } = 24600 ∧
      toegerekendWerkelijkRendement (1 / 2) 24600 = 12300 ∧
      inkomenVoorPersoonsgebondenAftrek
        (voordeelUitSparenEnBeleggenPartner p2025 ⟨150000, 75000 + 200000, 0⟩ (1 / 2))
        (some 12300) =
        voordeelUitSparenEnBeleggenPartner p2025 ⟨150000, 75000 + 200000, 0⟩ (1 / 2) := by
  decide +kernel

/-- The same partners, but they use the second home themselves (the page counts no own-use benefit
for 2025) and have a debt of € 100.000 with € 5.000 of interest: actual return 2.000 + 2.000 + 5.000
− 5.000 = 4.000. That is € 2.000 each, below the deemed 5.136,96 each, so income is € 2.000 each. -/
theorem rekenvoorbeeld_eigenTweedeWoningMetSchuld :
    werkelijkRendement
          { reguliereVoordelen := 2000, saldoBegin := 150000, saldoEinde := 150000 } +
        werkelijkRendement { saldoBegin := 75000, saldoEinde := 77000 } +
        werkelijkRendement { saldoBegin := 200000, saldoEinde := 205000 } +
        werkelijkRendement
          { negatieveReguliereVoordelen := 5000, saldoBegin := -100000,
            saldoEinde := -100000 } = 4000 ∧
      inkomenVoorPersoonsgebondenAftrek
        (voordeelUitSparenEnBeleggenPartner p2025 ⟨150000, 75000 + 200000, 100000⟩ (1 / 2))
        (some (toegerekendWerkelijkRendement (1 / 2) 4000)) = 2000 := by
  decide +kernel

/-! ## 6. The actual return: examples for 2026 and 2027 -/

/-- [Vakantiewoning], the owners of `vakantiewoning_eigenGebruik_exact` use the holiday home
themselves: an own-use benefit of 5,06% of € 250.000 = € 12.650, a value from € 250.000 to € 255.000
and € 5.000 of interest paid give an actual return of € 12.650. The deemed 2.565,45 is lower, so it
stays. -/
theorem vakantiewoning_eigenGebruik_werkelijk :
    voordeelEigenGebruik (economischeHuurwaardeForfaitair 250000) 365 365 = 12650 ∧
      werkelijkRendement
        { reguliereVoordelen := 12650, negatieveReguliereVoordelen := 5000,
          saldoBegin := 250000 - 100000, saldoEinde := 255000 - 100000 } = 12650 ∧
      inkomenVoorPersoonsgebondenAftrek
        (voordeelUitSparenEnBeleggenPartner p2026ZonderPartnerdrempel ⟨0, 250000, 100000⟩ 1)
        (some 12650) =
        voordeelUitSparenEnBeleggenPartner p2026ZonderPartnerdrempel ⟨0, 250000, 100000⟩ 1 := by
  decide +kernel

/-- [Vakantiewoning], the let holiday home of `vakantiewoning_verhuurd_exact`, with € 1.300 of rent
a month and a value from € 200.000 to € 205.000: actual return € 20.600, € 10.300 each, higher than
the deemed 2.438,58 each. -/
theorem vakantiewoning_verhuurd_werkelijk :
    werkelijkRendement
        { reguliereVoordelen := jaarhuur 1300, saldoBegin := 200000,
          saldoEinde := 205000 } = 20600 ∧
      toegerekendWerkelijkRendement (1 / 2) 20600 = 10300 ∧
      inkomenVoorPersoonsgebondenAftrek
        (voordeelUitSparenEnBeleggenPartner p2026Voorlopig ⟨0, 200000, 0⟩ (1 / 2))
        (some 10300) =
        voordeelUitSparenEnBeleggenPartner p2026Voorlopig ⟨0, 200000, 0⟩ (1 / 2) := by
  decide +kernel

/-- [Werkelijk rendement], a second home with WOZ value € 237.000 available for own use on 243 of
the 365 days: exactly € 7.983,85, printed € 7.983 (5,06% of the WOZ value is € 11.992,20, printed
€ 11.992). -/
theorem eigenGebruik_243_dagen :
    heleEuroOmlaag (economischeHuurwaardeForfaitair 237000) = 11992 ∧
      voordeelEigenGebruik (economischeHuurwaardeForfaitair 237000) 243 365 = 14570523 / 1825 ∧
      heleEuroOmlaag (voordeelEigenGebruik (economischeHuurwaardeForfaitair 237000) 243 365) =
        7983 := by
  decide +kernel

/-- [FI 2026] and [FI 2027] hoofdstuk 29, € 1.000 of interest and a loss of € 300 on shares: «In
dat geval is uw werkelijk rendement in 2027 € 700.» -/
theorem fi2026_renteEnKoersverlies :
    werkelijkRendement { reguliereVoordelen := 1000 } +
      werkelijkRendement { saldoBegin := 1000, saldoEinde := 700 } = 700 := by
  decide +kernel

/-- [FI 2026] and [FI 2027] hoofdstuk 29, € 800 of interest and a loss of € 1.200 on crypto: actual
return − € 400, which counts as nil: «Wij zetten uw werkelijk rendement in 2027 daarom op € 0.» The
loss cannot be used in another year. -/
theorem fi2026_negatiefRendement :
    werkelijkRendement { reguliereVoordelen := 800 } +
        werkelijkRendement { saldoBegin := 2000, saldoEinde := 800 } = -400 ∧
      werkelijkRendementTenMinsteNihil (-400) = 0 := by
  decide +kernel

/-! ## 7. The actual return: the explanation of the law [MvT 36706] -/

/-- Example 1: € 100.000 at the start, € 115.400 at the end, € 45.400 of salary and interest put in,
€ 40.000 spent, € 400 of interest: vermogensaanwas € 10.000 and actual return € 10.400. -/
theorem mvt36706_vb1 :
    vermogensaanwas
        { reguliereVoordelen := 400, saldoBegin := 100000, saldoEinde := 115400,
          stortingen := 45400, onttrekkingen := 40000 } = 10000 ∧
      werkelijkRendement
        { reguliereVoordelen := 400, saldoBegin := 100000, saldoEinde := 115400,
          stortingen := 45400, onttrekkingen := 40000 } = 10400 := by
  decide +kernel

/-- Example 2: a let property of € 350.000 and € 50.000 in the bank; rent € 16.000, interest € 400,
€ 1.000 of painting (not deductible) and an improvement of € 10.000. The vermogensaanwas is nil and
the actual return € 16.400. -/
theorem mvt36706_vb2 :
    vermogensaanwas
        { reguliereVoordelen := 16000 + 400, saldoBegin := 400000, saldoEinde := 415400,
          stortingen := 16000 + 400 + 10000, onttrekkingen := 1000 + 10000 } = 0 ∧
      werkelijkRendement
        { reguliereVoordelen := 16000 + 400, saldoBegin := 400000, saldoEinde := 415400,
          stortingen := 16000 + 400 + 10000, onttrekkingen := 1000 + 10000 } = 16400 := by
  decide +kernel

/-- The 2023 figures of example 3: 6,17% and a heffingvrij vermogen of € 57.000. The example has
only shares, so the other percentages do not matter. -/
@[modelkeuze "cijfers 2023 uit voorbeeld 3 van Kamerstuk 36706 nr. 3; alleen voor deze toets"]
def p2023Voorbeeld3 : Parameters where
  rendementBanktegoeden := 0
  rendementOverigeBezittingen := pct 6.17
  rendementSchulden := 0
  schuldendrempel := 0
  schuldendrempelPartners := 0
  heffingvrijVermogen := 57000
  tarief := pct 32

/-- Example 3: shares of € 100.000 have a deemed return of 43.000 × 6,17% = € 2.653,10 (printed
€ 2.653). The taxpayer shows an actual return of € 2.000, so box 3 income is € 2.000. The
heffingvrij vermogen does not reduce the actual return. -/
theorem mvt36706_vb3 :
    voordeelUitSparenEnBeleggen p2023Voorbeeld3 ⟨0, 100000, 0⟩ = 26531 / 10 ∧
      heleEuroOmlaag (voordeelUitSparenEnBeleggen p2023Voorbeeld3 ⟨0, 100000, 0⟩) = 2653 ∧
      inkomenVoorPersoonsgebondenAftrek
        (voordeelUitSparenEnBeleggen p2023Voorbeeld3 ⟨0, 100000, 0⟩) (some 2000) = 2000 := by
  decide +kernel

/-- Example 4, green investments that go from € 40.000 to € 60.000 with € 1.000 of interest credited
and € 15.000 bought: vermogensaanwas € 4.000 and actual return € 5.000. The exemption is checked in
`mvt36706_vb4_vrijstelling`. -/
theorem mvt36706_vb4 :
    vermogensaanwas
        { reguliereVoordelen := 1000, saldoBegin := 40000, saldoEinde := 60000,
          stortingen := 1000 + 15000 } = 4000 ∧
      werkelijkRendement
        { reguliereVoordelen := 1000, saldoBegin := 40000, saldoEinde := 60000,
          stortingen := 1000 + 15000 } = 5000 := by
  decide +kernel

/-- Example 5: partners split the joint grondslag 40/60 and have deemed amounts of € 5.000 and
€ 7.500. The joint actual return of € 10.000 is split the same way into € 4.000 and € 6.000, and
both are lower. -/
theorem mvt36706_vb5 :
    toegerekendWerkelijkRendement (pct 40) 10000 = 4000 ∧
      toegerekendWerkelijkRendement (pct 60) 10000 = 6000 ∧
      inkomenVoorPersoonsgebondenAftrek 5000 (some 4000) = 4000 ∧
      inkomenVoorPersoonsgebondenAftrek 7500 (some 6000) = 6000 := by
  decide +kernel

/-- Example 6: shares worth € 100.000 sold to a relative for € 5.000. The withdrawal counts at
market value, so the actual return is nil. -/
theorem mvt36706_vb6 :
    werkelijkRendement
      { saldoBegin := 100000, saldoEinde := 5000, stortingen := 5000,
        onttrekkingen := 100000 } = 0 := by
  decide +kernel

/-- Note on art. 5.31, example 1: an annuity worth € 81.000 and then € 72.000 that pays out € 9.000
has a vermogensaanwas of nil. -/
theorem mvt36706_art531_vb1 :
    vermogensaanwas { saldoBegin := 81000, saldoEinde := 72000, onttrekkingen := 9000 } = 0 := by
  decide +kernel

/-- Note on art. 5.31, example 2: a home with WOZ value € 300.000 for 2024 and € 320.000 for 2025,
delivered on 1 November 2024 after 305 of 366 days. Its value on delivery is € 316.666,67 (printed
€ 316.667). The seller has € 16.666,67 of vermogensaanwas (printed € 16.667) and the buyer
€ 3.333,33 (printed € 3.333), together the year's € 20.000. -/
theorem mvt36706_art531_vb2 :
    waardeWoningOpTijdstip 300000 320000 305 366 = 950000 / 3 ∧
      heleEuroRekenkundig (waardeWoningOpTijdstip 300000 320000 305 366) = 316667 ∧
      heleEuroRekenkundig (vermogensaanwas
        { saldoBegin := 300000,
          onttrekkingen := waardeWoningOpTijdstip 300000 320000 305 366 }) = 16667 ∧
      heleEuroRekenkundig (vermogensaanwas
        { saldoEinde := 320000,
          stortingen := waardeWoningOpTijdstip 300000 320000 305 366 }) = 3333 ∧
      vermogensaanwas
          { saldoBegin := 300000,
            onttrekkingen := waardeWoningOpTijdstip 300000 320000 305 366 } +
        vermogensaanwas
          { saldoEinde := 320000,
            stortingen := waardeWoningOpTijdstip 300000 320000 305 366 } = 20000 := by
  decide +kernel

/-- Note on art. 5.31, example 3: the same home, but let, with a leegwaarderatio of 84% on 1 January
and 90% from 1 April. It counts for € 252.000 at the start, € 285.000 on delivery and € 288.000 at
the end. The seller has € 33.000 of vermogensaanwas and the buyer € 3.000. -/
theorem mvt36706_art531_vb3 :
    pct 90 * waardeWoningOpTijdstip 300000 320000 305 366 = 285000 ∧
      vermogensaanwas
        { saldoBegin := pct 84 * 300000,
          onttrekkingen := pct 90 * waardeWoningOpTijdstip 300000 320000 305 366 } = 33000 ∧
      vermogensaanwas
        { saldoEinde := pct 90 * 320000,
          stortingen := pct 90 * waardeWoningOpTijdstip 300000 320000 305 366 } = 3000 := by
  decide +kernel

/-- Note on art. 5.31, example 4: as example 3, with a next-year WOZ value of € 340.000 of which
€ 20.000 comes from an improvement. The caller leaves the improvement out of the end value (art.
5.31 lid 3), and the results of example 3 follow. -/
theorem mvt36706_art531_vb4 :
    pct 90 * waardeWoningOpTijdstip 300000 (340000 - 20000) 305 366 = 285000 ∧
      vermogensaanwas
        { saldoBegin := pct 84 * 300000,
          onttrekkingen := pct 90 * waardeWoningOpTijdstip 300000 (340000 - 20000) 305 366 } =
        33000 ∧
      vermogensaanwas
        { saldoEinde := pct 90 * (340000 - 20000),
          stortingen := pct 90 * waardeWoningOpTijdstip 300000 (340000 - 20000) 305 366 } =
        3000 := by
  decide +kernel

/-! ## 8. Own examples (own arithmetic, not official) -/

/-- Single, bank € 40.000, shares € 200.000, loan € 50.000, with an actual return of € 5.000: € 500
of interest, € 7.000 on the shares and € 2.500 of interest paid. The deemed amount is € 7.814,48;
with the tegenbewijsregeling income is € 5.000 and tax € 1.800. After emigration on 10 August
(7 whole months) the deemed amount is 7/12 of it. -/
theorem eigenVoorbeeld_alleenstaande :
    voordeelUitSparenEnBeleggen p2026Voorlopig ⟨40000, 200000, 50000⟩ = 7572233089 / 969000 ∧
      werkelijkRendement
        { reguliereVoordelen := 500 + 3000, negatieveReguliereVoordelen := 2500,
          saldoBegin := 190000, saldoEinde := 192850, stortingen := 47500,
          onttrekkingen := 48650 } = 5000 ∧
      belastingBox3 p2026Voorlopig (belastbaarInkomenSparenEnBeleggen
        (voordeelUitSparenEnBeleggen p2026Voorlopig ⟨40000, 200000, 50000⟩) (some 5000) 0) = 1800 ∧
      naarTijdsgelang (voordeelUitSparenEnBeleggen p2026Voorlopig ⟨40000, 200000, 50000⟩) 7 =
        53005631623 / 11628000 := by
  decide +kernel

/-- Partners 60/40, bank € 100.000, shares € 100.000, second home € 300.000, mortgage € 150.000:
deemed € 8.591,56 and € 5.727,71. With a proven economische huurwaarde of € 11.000 the joint actual
return is € 11.650, split into € 6.990 and € 4.660, so both use it. -/
theorem eigenVoorbeeld_partners :
    voordeelUitSparenEnBeleggenPartner p2026Voorlopig ⟨100000, 100000 + 300000, 150000⟩ (pct 60) =
        1600177871 / 186250 ∧
      voordeelUitSparenEnBeleggenPartner p2026Voorlopig ⟨100000, 100000 + 300000, 150000⟩ (pct 40) =
        1600177871 / 279375 ∧
      werkelijkRendement
        { reguliereVoordelen := 1400 + 1500 + 11000, negatieveReguliereVoordelen := 5250,
          saldoBegin := 100000 + 100000 + 300000 - 150000,
          saldoEinde := 100000 + 97000 + 306000 - 150000 } = 11650 ∧
      inkomenVoorPersoonsgebondenAftrek
        (voordeelUitSparenEnBeleggenPartner p2026Voorlopig ⟨100000, 400000, 150000⟩ (pct 60))
        (some (toegerekendWerkelijkRendement (pct 60) 11650)) = 6990 ∧
      inkomenVoorPersoonsgebondenAftrek
        (voordeelUitSparenEnBeleggenPartner p2026Voorlopig ⟨100000, 400000, 150000⟩ (pct 40))
        (some (toegerekendWerkelijkRendement (pct 40) 11650)) = 4660 := by
  decide +kernel

/-! ## 9. The exemptions and moves around 1 January -/

/-- The wealth of `va2026_groen_exact` and `bd2025_groen` before exemptions: bank € 5.000, a foreign
home of € 250.000 and green investments of € 150.000 that are overige bezittingen. -/
@[modelkeuze "invoer van drie voorbeelden met groene beleggingen; alleen voor deze toets"]
def vermogenMetGroen : VermogenVoorVrijstellingen :=
  { banktegoeden := 5000, overigeBezittingen := 250000, schulden := 0,
    groeneOverigeBezittingen := 150000 }

/-- [VA 2026]: «Groene beleggingen zijn vrijgesteld tot € 26.715 per persoon. Dus voor u en uw
fiscale partner is dat samen € 53.430.» The exempt amount is € 53.430, the overige bezittingen left
are 96.570 + 250.000, and the printed voordeel € 13.814 and tax € 4.973 follow. -/
theorem va2026_groen_vrijstelling :
    (naVrijstellingen vrijstellingen2026 .metPartner vermogenMetGroen).banktegoeden = 5000 ∧
      (naVrijstellingen vrijstellingen2026 .metPartner vermogenMetGroen).overigeBezittingen =
        346570 ∧
      (naVrijstellingen vrijstellingen2026 .metPartner vermogenMetGroen).schulden = 0 ∧
      vrijgesteldeGroeneBeleggingen vrijstellingen2026 .metPartner vermogenMetGroen = 53430 ∧
      voordeelAfgerond p2026Voorlopig .metPartner
        (naVrijstellingen vrijstellingen2026 .metPartner vermogenMetGroen) 1 2 heleEuroOmhoog =
        13814 ∧
      belastingAfgerond p2026Voorlopig 13814 = 4973 := by
  decide +kernel

/-- [VA 2027], the same wealth, all to one partner: «Groene beleggingen zijn vrijgesteld tot € 200
per persoon.» For partners that is € 400, so € 149.600 + € 250.000 of overige bezittingen is left.
Exactly € 17.942,38, printed € 17.941 with tax € 6.458. -/
theorem va2027_groen_vrijstelling :
    vrijgesteldeGroeneBeleggingen vrijstellingen2027 .metPartner vermogenMetGroen = 400 ∧
      (naVrijstellingen vrijstellingen2027 .metPartner vermogenMetGroen).overigeBezittingen =
        399600 ∧
      voordeelUitSparenEnBeleggenPartner p2027Voorlopig
        (naVrijstellingen vrijstellingen2027 .metPartner vermogenMetGroen) 1 =
        1296337257 / 72250 ∧
      voordeelAfgerond p2027Voorlopig .metPartner
        (naVrijstellingen vrijstellingen2027 .metPartner vermogenMetGroen) 1 2 heleEuroOmhoog =
        17941 ∧
      belastingAfgerond p2027Voorlopig 17941 = 6458 := by
  decide +kernel

/-- [Box 3 2025], the same wealth with the 2025 exemption of € 52.624: € 97.376 of green investments
is left, and the printed voordeel of € 13.781 follows. -/
theorem bd2025_groen_vrijstelling :
    (naVrijstellingen vrijstellingen2025 .metPartner vermogenMetGroen).banktegoeden = 5000 ∧
      (naVrijstellingen vrijstellingen2025 .metPartner vermogenMetGroen).overigeBezittingen =
        347376 ∧
      voordeelAfgerond p2025 .metPartner
        (naVrijstellingen vrijstellingen2025 .metPartner vermogenMetGroen) 1 2
          heleEuroRekenkundig = 13781 := by
  decide +kernel

/-- [FI 2026] 13.3.8, cash of a family: «In totaal telt dus € 484 mee bij uw bezittingen in box 3
(€ 1.500 - € 1.344 = € 156 voor u en uw fiscale partner en € 1000 - € 672 = € 328 voor uw kind).»
The other child has € 300, under the exemption. Each child is computed as a person of its own;
art. 2.15 attributes the result to a parent, which the model leaves to the caller. -/
theorem fi2026_contantGeld :
    contantGeldInAanmerking vrijstellingen2026 .metPartner 1500 = 156 ∧
      contantGeldInAanmerking vrijstellingen2026 .zonderPartner 1000 = 328 ∧
      contantGeldInAanmerking vrijstellingen2026 .zonderPartner 300 = 0 ∧
      contantGeldInAanmerking vrijstellingen2026 .metPartner 1500 +
          contantGeldInAanmerking vrijstellingen2026 .zonderPartner 1000 +
          contantGeldInAanmerking vrijstellingen2026 .zonderPartner 300 = 484 := by
  decide +kernel

/-- [FI 2027] 13.3.8.1, the same family in 2027: «In totaal telt dus € 451 mee bij uw bezittingen in
box 3 (€ 1.500 - € 1.366 = € 134 voor u en uw fiscale partner en € 1000 - € 683 = € 317 voor uw
kind).» -/
theorem fi2027_contantGeld :
    contantGeldInAanmerking vrijstellingen2027 .metPartner 1500 = 134 ∧
      contantGeldInAanmerking vrijstellingen2027 .zonderPartner 1000 = 317 ∧
      contantGeldInAanmerking vrijstellingen2027 .zonderPartner 300 = 0 := by
  decide +kernel

/-- The illustrative figures of the art. 5.24 example in [MvT 36204]: 0,01% for banktegoeden and
5,69% for overige bezittingen. Only the rendement is checked, so the other figures do not matter. -/
@[modelkeuze "percentages van het voorbeeld peildatumarbitrage in Kamerstuk 36204 nr. 3"]
def pMvTArbitrage : Parameters where
  rendementBanktegoeden := pct 0.01
  rendementOverigeBezittingen := pct 5.69
  rendementSchulden := 0
  schuldendrempel := 0
  schuldendrempelPartners := 0
  heffingvrijVermogen := 57000
  tarief := pct 32

/-- [MvT 36204], note on art. 5.24: € 100.000 of savings and € 900.000 of overige bezittingen have a
rendement of € 51.220. Selling all of them on 20 December and buying back € 700.000 on 10 January
would lower it to € 100. The correction is limited to the € 700.000 bought back: bank € 300.000,
overige bezittingen € 700.000 and a rendement of € 39.860. With business reasons nothing is
corrected. -/
theorem mvt36204_peildatumarbitrage :
    rendement pMvTArbitrage .zonderPartner ⟨100000, 900000, 0⟩ = 51220 ∧
      rendement pMvTArbitrage .zonderPartner ⟨1000000, 0, 0⟩ = 100 ∧
      arbitrageCorrectieOverigeBezittingen ⟨1000000, 0, 0⟩
        { omgezetInBanktegoeden := 900000, hoogsteOverigeBezittingenNa := 700000,
          laagsteBanktegoedenNa := 300000 } = 700000 ∧
      (naPeildatumarbitrage ⟨1000000, 0, 0⟩
        { omgezetInBanktegoeden := 900000, hoogsteOverigeBezittingenNa := 700000,
          laagsteBanktegoedenNa := 300000 }).banktegoeden = 300000 ∧
      (naPeildatumarbitrage ⟨1000000, 0, 0⟩
        { omgezetInBanktegoeden := 900000, hoogsteOverigeBezittingenNa := 700000,
          laagsteBanktegoedenNa := 300000 }).overigeBezittingen = 700000 ∧
      rendement pMvTArbitrage .zonderPartner (naPeildatumarbitrage ⟨1000000, 0, 0⟩
        { omgezetInBanktegoeden := 900000, hoogsteOverigeBezittingenNa := 700000,
          laagsteBanktegoedenNa := 300000 }) = 39860 ∧
      arbitrageCorrectieOverigeBezittingen ⟨1000000, 0, 0⟩
        { omgezetInBanktegoeden := 900000, hoogsteOverigeBezittingenNa := 700000,
          laagsteBanktegoedenNa := 300000, zakelijkeOverwegingen := true } = 0 := by
  decide +kernel

/-- [FI 2025]: investments of € 100.000 are sold on 12 December 2024 and bought back on 20 January
2025. On 1 January the bank holds € 150.000 and the investments € 10.000; the taxpayer enters
€ 50.000 and € 110.000. «Verkocht u op 12 december geen € 100.000 maar € 80.000? Dan corrigeert u
beide bedragen met € 80.000. Kocht u op 20 januari geen € 100.000 maar € 90.000? Dan corrigeert u
beide bedragen met € 90.000.» The page prints no balances for these two variants; the ones here are
ours. -/
theorem fi2025_peildatumarbitrage :
    (naPeildatumarbitrage ⟨150000, 10000, 0⟩
        { omgezetInBanktegoeden := 100000, hoogsteOverigeBezittingenNa := 110000,
          laagsteBanktegoedenNa := 50000 }).banktegoeden = 50000 ∧
      (naPeildatumarbitrage ⟨150000, 10000, 0⟩
        { omgezetInBanktegoeden := 100000, hoogsteOverigeBezittingenNa := 110000,
          laagsteBanktegoedenNa := 50000 }).overigeBezittingen = 110000 ∧
      arbitrageCorrectieOverigeBezittingen ⟨130000, 30000, 0⟩
        { omgezetInBanktegoeden := 80000, hoogsteOverigeBezittingenNa := 130000,
          laagsteBanktegoedenNa := 30000 } = 80000 ∧
      arbitrageCorrectieOverigeBezittingen ⟨150000, 10000, 0⟩
        { omgezetInBanktegoeden := 100000, hoogsteOverigeBezittingenNa := 100000,
          laagsteBanktegoedenNa := 60000 } = 90000 := by
  decide +kernel

/-- [MvT 36706] example 4, the exemption for green investments of € 40.000 with an actual return of
€ 5.000: «€ 26.312/40.000 = 65,78% van het werkelijke rendement van de groene beleggingen van
€ 5.000 = € 3.289 is dan vrijgesteld.» So € 1.711 counts (art. 5.32 lid 1). -/
theorem mvt36706_vb4_vrijstelling :
    werkelijkRendement
        { reguliereVoordelen := 1000, saldoBegin := 40000, saldoEinde := 60000,
          stortingen := 1000 + 15000 } * (26312 / 40000) = 3289 ∧
      werkelijkRendementGroeneBeleggingen vrijstellingen2025 .zonderPartner
        { reguliereVoordelen := 1000, saldoBegin := 40000, saldoEinde := 60000,
          stortingen := 1000 + 15000 } = 1711 := by
  decide +kernel

end NlTax.Box3.Tests
