import NlTax.Inkomstenbelasting

/-!
# Hoofdstuk 10: the printed 2025 and 2026 figures obey the indexation rules

Hoofdstuk 10 of the Wet IB 2001 says how most amounts and percentages are replaced each year.
The model takes the printed figures as data (`Box1.tarief2026`, `EigenWoning.p2026`,
`Heffingskortingen.p2026`, `Box3.p2026Wettekst`, `Box3.vrijstellingen2026` and their 2025
counterparts). The theorems here check those figures against the rules that produced them. A typo
of one unit in the last printed digit of any figure breaks at least one theorem, except for the
box 3 percentages (from CBS and DNB series, only their two decimals are checked) and the premium
percentages and first-bracket rate that `Heffingskortingen` repeats (checked by
`jaar2026_consistent` and `jaar2025_consistent`). Two kinds of check:

1. Relations between figures of the same year: the correction percentage of art. 2.10 lid 2
   (art. 10.2a), the forfait percentages and fixed amounts (art. 10.3 lid 6 to 8 with art. 10.5
   lid 1), the phase-out percentage of the algemene heffingskorting (art. 10.6b lid 2), the
   arbeidskorting percentages (art. 10.7 lid 2, 3, 5 and 8), the amounts tied to the minimum wage
   (art. 10.6b lid 3, 10.7 lid 4, 6, 7), kolom III of the tables (Belastingplan 2026 art. XLVI)
   and the two decimals of the box 3 percentages (art. 10.6ter lid 8).
2. The step from 2025 to 2026: amounts times the 2026 factor and rounded (art. 10.1, 10.3 lid 2
   to 5, 10.5, 10.6, 10.6bis), the rate changes of Belastingplan 2026 art. I onderdeel A, and the
   figures hoofdstuk 10 leaves alone.

What a theorem can claim is limited in three ways.
* The yearly step does not start from the printed figure. Art. 10.5 lid 1, third sentence, orders
  the unrounded figure of the year before for art. 10.3; art. 10.1 lid 1, third sentence, allows it
  («kan»), and the toelichting of Stcrt. 2025, 40487 takes the 2025 amounts rounded to two
  decimals. Those figures are not published. Starting from the printed 2025 figure is a
  consistency check, not the statutory computation. For the forfait threshold and percentages,
  where the gap matters, the theorems quantify over the unrounded 2025 figure.
* Art. 10.1 orders «de nodig geachte afronding» without saying which. The printed 2026 amounts
  are the printed 2025 amounts times the factor, rounded to whole euros in the taxpayer's favour
  (up for credits, exemptions and bracket ends, down for the IACK threshold). The theorems state
  that as an observation about the figures, not as a rule of law.
* For 2026 most amounts are not multiplied by the tabelcorrectiefactor 1,029 but by 1,015312:
  Belastingplan 2026 art. XLI and the Wet behoud verlaagd btw-tarief op cultuur, media en sport
  art. II each cut it, and Belastingplan 2026 art. XLIX lets the regulation combine the cuts
  (Stcrt. 2025, 40487, toelichting). The heffingvrij vermogen of art. 5.5 is exempt from both
  cuts and gets 1,029.

Findings, each proved below:
* Art. 10.6bis: the printed 71,867% is not 76 2/3% minus 4,8 points (71,8666…%); it is that value
  rounded half up to three decimals, a rounding the article does not order
  (`hillen_2026_not_exact`, `hillen_2026_rounded`).
* Art. 10.3 lid 3 applied to the printed 2025 fourth percentage (0,35%) gives 0,30%, not the
  printed 0,35% (`forfait_pct4_from_printed_2025`): the printed 2026 figure needs an unrounded
  2025 percentage of at least 0,35% / (ih · iw) ≈ 0,3691% (`forfait_pct4_2026_iff`).
* Art. 10.3 lid 6 and 7 do not say whether they start from the rounded or the unrounded fourth
  percentage. From the rounded 0,35% the printed figures follow (`forfait_lid6_7`); from an
  unrounded one the printed 0,55% of lid 7 follows only when it is at least 0,33% and below 0,36%
  (`forfait_lid7_unrounded_iff`). If lid 3 started from the unrounded 2025 percentage, as art. 10.5
  lid 1 orders, the finding above puts that percentage at 0,3691% or more, and lid 7 from it would
  have given 0,60% for 2025, not the printed 0,55%. So the printed figures fit lid 6 and 7 only
  when they start from the rounded fourth percentage (`forfait_lid7_2025_niet_onafgerond`).
* With the printed maxima, art. 10.7 lid 3 gives the printed percentage of arbeidskorting b from
  the thresholds rounded to whole euros, not from the unrounded minimum-wage amounts: those give
  31,010% (2026) and 30,031% (2025) instead of 31,009% and 30,030%
  (`arbeidskorting_percentageB_ongerond`).
* The toelichting of Stcrt. 2025, 40487 says the factor 1,01148 applies to the art. 2.10a table;
  the printed figures fit 1,01148 for art. 2.10 (38.441 → 38.883) and 1,015312 for art. 2.10a
  (40.502 → 41.123), which is what art. 10.1 lid 2 and Belastingplan 2026 art. XLI lid 2 say
  (`grensEersteSchijf_2026`, `grensEersteSchijfVoor1946_2026`).

Sources: statute files in `(working notes, not published)` (wetib2001-2025-01-01, wetib2001-2026-01-01,
bp2026-2026-01-01), Stb. 2025, 339 and its consolidation BWBR0051729 (2026-01-01_0), the
toelichting of Stcrt. 2025, 40487 (`(working notes, not published)`),
Wet minimumloon en minimumvakantiebijslag (BWBR0002638, versions 2025-01-01_0 and 2026-01-01_0,
from the official BWB repository).
-/

namespace NlTax.Theorems.Indexatie

open NlTax

/-! ## Rounding rules and factors -/

/-- Rounding of the percentages of art. 10.3.

Art. 10.5 lid 1, first sentence: «Bij de berekeningen volgens artikel 10.3 worden de percentages
naar beneden afgerond tot op vijfhonderdste nauwkeurig.» Read as five hundredths of a percentage
point (0,05 point), the reading the printed figures support (`vijfhonderdste_reading`).
Percentages are fractions here, so 0,05 point is 1/2000. -/
@[artikel "Wet IB 2001" "10.5 lid 1, eerste volzin"]
def naarBenedenOpVijfhonderdste (p : ℚ) : ℚ := (⌊p * 2000⌋ : ℚ) / 2000

/-- Rounding of the threshold of art. 3.112.

Art. 10.5 lid 1, second sentence: «Bij de berekening volgens artikel 10.3, tweede lid, worden de
bedragen naar beneden afgerond op een veelvoud van € 10 000.» -/
@[artikel "Wet IB 2001" "10.5 lid 1, tweede volzin"]
def naarBenedenOpTienduizend (b : Euro) : Euro := (⌊b / 10000⌋ : ℚ) * 10000

/-- Rounding of the credit percentages.

Art. 10.6b lid 2, second sentence: «Dit berekende percentage wordt rekenkundig afgerond op drie
decimalen.» Art. 10.7 lid 8: «De volgens het tweede, derde en vijfde lid berekende percentages
worden rekenkundig afgerond op drie decimalen.» Half up to three decimals of a percent, so five
decimals of the fraction. -/
@[artikel "Wet IB 2001" "10.6b lid 2, tweede volzin; 10.7 lid 8"]
def rekenkundigOpDrieDecimalen (p : ℚ) : ℚ := (⌊p * 100000 + 1 / 2⌋ : ℚ) / 100000

/-- Rounding of the box 3 percentages.

Art. 10.6ter lid 8: «De percentages, bedoeld in het eerste tot en met vierde lid, en de
langetermijnrendementen, bedoeld in het vijfde, zesde en zevende lid, worden rekenkundig afgerond
op twee decimalen.» Half up to two decimals of a percent. -/
@[artikel "Wet IB 2001" "10.6ter lid 8"]
def rekenkundigOpTweeDecimalen (p : ℚ) : ℚ := (⌊p * 10000 + 1 / 2⌋ : ℚ) / 10000

/-- The tabelcorrectiefactor of art. 10.2 for 2026: «De per 1 januari 2026 toe te passen
tabelcorrectiefactor van artikel 10.2 Wet IB 2001 bedraagt 1,0290.» (Stcrt. 2025, 40487,
toelichting). -/
@[artikel "Wet IB 2001" "10.2 (Stcrt. 2025, 40487, toelichting)"]
def tabelcorrectiefactor2026 : ℚ := 1.029

/-- Belastingplan 2026 art. XLI lid 1: «Bij de toepassing van de artikelen 10.1, eerste lid, 10.3,
tweede lid, en 10bis.12 van de Wet inkomstenbelasting 2001 [...] bij het begin van het
kalenderjaar 2026 worden de betreffende bedragen niet vermenigvuldigd met de
tabelcorrectiefactor, maar met 1,027782.» -/
@[artikel "Belastingplan 2026" "XLI lid 1 (Stb. 2025, 444)"]
def factorBelastingplan2026 : ℚ := 1.027782

/-- Belastingplan 2026 art. XLI lid 2: «Bij de toepassing van artikel 10.1, tweede lid, van de Wet
inkomstenbelasting 2001 [...] wordt het betreffende bedrag niet vermenigvuldigd met de uitkomst
van de daarin opgenomen formule, maar, in afwijking van het eerste lid, met 1,02083650.» -/
@[artikel "Belastingplan 2026" "XLI lid 2 (Stb. 2025, 444)"]
def factorEersteSchijfBelastingplan2026 : ℚ := 1.0208365

/-- Wet behoud verlaagd btw-tarief op cultuur, media en sport art. II lid 1: «[...] worden de
betreffende bedragen niet vermenigvuldigd met de tabelcorrectiefactor, maar met 1,01653.» -/
@[artikel "Wet behoud verlaagd btw-tarief op cultuur, media en sport" "II lid 1 (Stb. 2025, 339)"]
def factorBtwCultuur2026 : ℚ := 1.01653

/-- Wet behoud verlaagd btw-tarief op cultuur, media en sport art. II lid 2: «[...] worden de
betreffende bedragen niet vermenigvuldigd met de uitkomst van de daarin opgenomen formule, maar,
in afwijking van het eerste lid, met 1,0123975.» -/
@[artikel "Wet behoud verlaagd btw-tarief op cultuur, media en sport" "II lid 2 (Stb. 2025, 339)"]
def factorEersteSchijfBtwCultuur2026 : ℚ := 1.0123975

/-- The factor applied in 2026 under art. 10.1 lid 1 and 10.3 lid 2: «Deze bedragen worden niet
geïndexeerd met de tabelcorrectiefactor van 1,0290, maar met een indexatiefactor van 1,0153120.»
(Stcrt. 2025, 40487, toelichting, on the samenloop of the two laws under Belastingplan 2026
art. XLIX). Not for art. 4.17a lid 8 c, 5.5, 9.4 lid 1 c and 9.4a lid 1 a (art. XLI lid 3 and the
btw law art. II lid 3), which get 1,029. -/
@[artikel "Belastingplan 2026" "XLI lid 1 en XLIX; Stcrt. 2025, 40487 (toelichting)"]
def indexatiefactor2026 : ℚ := 1.015312

/-- The factor for the end of the first bracket of art. 2.10 (art. 10.1 lid 2) in 2026.

Art. 10.1 lid 2: «[...] wordt het bedrag dat is vermeld in de eerste regel van de tweede kolom en
in de tweede regel van de eerste kolom van de tabel in artikel 2.10, eerste lid, berekend door het
te vervangen bedrag te vermenigvuldigen met de uitkomst van de formule: 1 + (75% x
(tabelcorrectiefactor – 1)).» Belastingplan 2026 art. XLI lid 2 and the btw law art. II lid 2
replace that outcome by 1,02083650 and 1,0123975; 1,011484 is the two cuts taken together
(`indexatiefactorEersteSchijf2026_samenloop`). The toelichting of Stcrt. 2025, 40487 prints it to
five decimals as 1,01148. -/
@[artikel "Belastingplan 2026" "XLI lid 2 en XLIX; Wet IB 2001 10.1 lid 2"]
def indexatiefactorEersteSchijf2026 : ℚ := 1.011484

/-- The rent index factor for 2026 (factor ih of art. 10.3 lid 4, also the factor of art. 10.6):
«De factor ih bedraagt 132,35/126,19» (Stcrt. 2025, 40487, toelichting). -/
@[artikel "Wet IB 2001" "10.3 lid 4, 10.5 lid 2, 10.6 lid 1 (Stcrt. 2025, 40487, toelichting)"]
def factorWoninghuren2026 : ℚ := 132.35 / 126.19

/-- The home value factor for 2026 (factor iw of art. 10.3 lid 5): «De factor iw bedraagt
daarmee 100/110,6.» (Stcrt. 2025, 40487, toelichting). -/
@[artikel "Wet IB 2001" "10.3 lid 5 (Stcrt. 2025, 40487, toelichting)"]
def factorWoningwaarden2026 : ℚ := 100 / 110.6

/-- The monthly minimum wage for benefit computations on 1 January 2026, € 2.294,40.

Wet minimumloon en minimumvakantiebijslag art. 8 lid 1: «Het minimumloon bedraagt: [...] b. voor
de toepassing van wetten die ten aanzien van de berekening van uitkeringen of tegemoetkomingen
naar deze wet verwijzen: over elke uitbetalingstermijn van een maand [...] per 1 januari 2026:
€ 2.294,40». -/
@[artikel "Wet minimumloon en minimumvakantiebijslag" "8 lid 1 b (tekst 1-1-2026)"]
def minimumloonPerMaand2026 : Euro := 2294.40

/-- The same amount on 1 January 2025: «per 1 januari 2025: € 2.191,80» (art. 8 lid 1 b). -/
@[artikel "Wet minimumloon en minimumvakantiebijslag" "8 lid 1 b (tekst 1-1-2025)"]
def minimumloonPerMaand2025 : Euro := 2191.80

/-- `naarBenedenOpVijfhonderdste x` is `k / 2000` exactly when `k ≤ 2000 x < k + 1`. -/
theorem naarBenedenOpVijfhonderdste_eq_iff (x : ℚ) (k : ℤ) :
    naarBenedenOpVijfhonderdste x = k / 2000 ↔ (k : ℚ) ≤ x * 2000 ∧ x * 2000 < k + 1 := by
  unfold naarBenedenOpVijfhonderdste
  rw [div_left_inj₀ (by norm_num : (2000 : ℚ) ≠ 0), Int.cast_inj, Int.floor_eq_iff]

/-- `naarBenedenOpTienduizend x` is `k · 10.000` exactly when `k ≤ x / 10.000 < k + 1`. -/
theorem naarBenedenOpTienduizend_eq_iff (x : ℚ) (k : ℤ) :
    naarBenedenOpTienduizend x = k * 10000 ↔ (k : ℚ) ≤ x / 10000 ∧ x / 10000 < k + 1 := by
  unfold naarBenedenOpTienduizend
  rw [mul_left_inj' (by norm_num : (10000 : ℚ) ≠ 0), Int.cast_inj, Int.floor_eq_iff]

/-! ## The 2026 factors -/

/-- The 2026 factor 1,015312 is the tabelcorrectiefactor 1,029 with both statutory cuts taken
together: Belastingplan 2026 art. XLI lid 1 cuts it to 1,027782 and the btw law art. II lid 1 to
1,01653, and the cuts add up; 52,8% of the inflation correction is left, as the memorie van
toelichting of Belastingplan 2026 says («voor 52,8% wordt toegepast»). -/
theorem indexatiefactor2026_samenloop :
    indexatiefactor2026 = tabelcorrectiefactor2026
        - (tabelcorrectiefactor2026 - factorBelastingplan2026)
        - (tabelcorrectiefactor2026 - factorBtwCultuur2026) ∧
      indexatiefactor2026 - 1 = 52.8 / 100 * (tabelcorrectiefactor2026 - 1) := by
  decide +kernel

/-- The factor for the end of the first bracket of art. 2.10 is the same whichever way it is
built: the two cuts of Belastingplan 2026 art. XLI lid 2 and the btw law art. II lid 2 taken off
the art. 10.1 lid 2 formula 1 + 75% × (1,029 − 1), or that formula applied to the combined factor
1,015312. Both give 1,011484. -/
theorem indexatiefactorEersteSchijf2026_samenloop :
    let basis := 1 + 75 / 100 * (tabelcorrectiefactor2026 - 1)
    indexatiefactorEersteSchijf2026 = basis - (basis - factorEersteSchijfBelastingplan2026)
        - (basis - factorEersteSchijfBtwCultuur2026) ∧
      indexatiefactorEersteSchijf2026 = 1 + 75 / 100 * (indexatiefactor2026 - 1) := by
  decide +kernel

/-! ## Art. 10.2a: the correction percentage of art. 2.10 lid 2 -/

/-- The 2026 correction percentage for deductions, 11,94%, is the top rate minus the second rate
of the art. 2.10 table, 49,50% − 37,56%, in both tables.

Art. 10.2a: «Dit percentage wordt gesteld op het verschil tussen de in de laatste kolom van de in
artikel 2.10, eerste lid, opgenomen tabel als derde en tweede vermelde percentages.» The
percentage of art. 2.10a lid 2 is tied to the art. 2.10 table too. -/
theorem tariefsaanpassing_2026 :
    Box1.tarief2026.percentageTariefsaanpassing
        = Box1.tarief2026.percentageDerdeSchijf - Box1.tarief2026.percentageTweedeSchijf ∧
      Box1.tarief2026Voor1946.percentageTariefsaanpassing
        = Box1.tarief2026.percentageDerdeSchijf - Box1.tarief2026.percentageTweedeSchijf := by
  decide +kernel

/-- The 2025 correction percentage, 12,02%, is 49,50% − 37,48% the same way (art. 10.2a). -/
theorem tariefsaanpassing_2025 :
    Box1.tarief2025.percentageTariefsaanpassing
        = Box1.tarief2025.percentageDerdeSchijf - Box1.tarief2025.percentageTweedeSchijf ∧
      Box1.tarief2025Voor1946.percentageTariefsaanpassing
        = Box1.tarief2025.percentageDerdeSchijf - Box1.tarief2025.percentageTweedeSchijf := by
  decide +kernel

/-! ## The tables of art. 2.10 and 2.10a from 2025 to 2026 -/

/-- From 2025 to 2026 the first rate fell by 0,07 point and the second rose by 0,08 point in both
tables; the top rate stayed 49,50%, so the correction percentage of art. 2.10 lid 2 fell by
0,08 point.

Belastingplan 2026 art. I onderdeel A (Stb. 2025, 444): «2. In de laatste kolom wordt: a. het als
eerste vermelde percentage verlaagd met 0,07%-punt; b. het als tweede vermelde percentage
verhoogd met 0,08%-punt.» The change for 2026 that Belastingplan 2025 art. II had scheduled
(−0,21 and +0,04 point, + € 1.111) never applied: Stb. 2025, 444 repealed it. -/
theorem tarief_percentages_2025_2026 :
    Box1.tarief2026.percentageEersteSchijf = Box1.tarief2025.percentageEersteSchijf - pct 0.07 ∧
      Box1.tarief2026.percentageTweedeSchijf = Box1.tarief2025.percentageTweedeSchijf + pct 0.08 ∧
      Box1.tarief2026.percentageDerdeSchijf = Box1.tarief2025.percentageDerdeSchijf ∧
      Box1.tarief2026Voor1946.percentageEersteSchijf
        = Box1.tarief2025Voor1946.percentageEersteSchijf - pct 0.07 ∧
      Box1.tarief2026Voor1946.percentageTweedeSchijf
        = Box1.tarief2025Voor1946.percentageTweedeSchijf + pct 0.08 ∧
      Box1.tarief2026Voor1946.percentageDerdeSchijf
        = Box1.tarief2025Voor1946.percentageDerdeSchijf ∧
      Box1.tarief2026.percentageTariefsaanpassing
        = Box1.tarief2025.percentageTariefsaanpassing - pct 0.08 := by
  decide +kernel

/-- The end of the first bracket of art. 2.10 went from € 38.441 to € 38.883: € 38.441 times the
factor of art. 10.1 lid 2 (1,011484, or 1,01148 as printed in the toelichting), rounded up to
whole euros (38.882,46 and 38.882,30).

Art. 10.1 lid 2: «[...] wordt het bedrag dat is vermeld in de eerste regel van de tweede kolom en
in de tweede regel van de eerste kolom van de tabel in artikel 2.10, eerste lid, berekend door het
te vervangen bedrag te vermenigvuldigen met de uitkomst van de formule: 1 + (75% x
(tabelcorrectiefactor – 1)).» The rounding up is an observation on the printed figures. -/
theorem grensEersteSchijf_2026 :
    (⌈Box1.tarief2025.grensEersteSchijf * indexatiefactorEersteSchijf2026⌉ : ℚ)
        = Box1.tarief2026.grensEersteSchijf ∧
      (⌈Box1.tarief2025.grensEersteSchijf * 1.01148⌉ : ℚ) = Box1.tarief2026.grensEersteSchijf := by
  decide +kernel

/-- The end of the first bracket of art. 2.10a (born before 1946) went from € 40.502 to
€ 41.123: € 40.502 times the art. 10.1 lid 1 factor 1,015312, rounded up (41.122,17). Art. 10.1
lid 2 covers only the art. 2.10 table. The factor 1,01148, which the toelichting of Stcrt. 2025,
40487 names for this table, gives € 40.967 instead, so the toelichting's sentence does not fit the
printed figure. -/
theorem grensEersteSchijfVoor1946_2026 :
    (⌈Box1.tarief2025Voor1946.grensEersteSchijf * indexatiefactor2026⌉ : ℚ)
        = Box1.tarief2026Voor1946.grensEersteSchijf ∧
      (⌈Box1.tarief2025Voor1946.grensEersteSchijf * 1.01148⌉ : ℚ) = 40967 := by
  decide +kernel

/-- The start of the top bracket went from € 76.817 to € 78.426: indexed with 1,015312 and
rounded up (77.993,22 becomes 77.994), then raised by € 432. Both tables share it in both years.

Belastingplan 2026 art. I onderdeel A: «1. Het in de eerste en tweede kolom laatstvermelde bedrag
wordt verhoogd met € 432.»; art. L lid 1 a: that change applies «nadat artikel 10.1 van de Wet
inkomstenbelasting 2001 bij het begin van het kalenderjaar 2026 is toegepast». -/
theorem grensTweedeSchijf_2026 :
    (⌈Box1.tarief2025.grensTweedeSchijf * indexatiefactor2026⌉ : ℚ) + 432
        = Box1.tarief2026.grensTweedeSchijf ∧
      Box1.tarief2026Voor1946.grensTweedeSchijf = Box1.tarief2026.grensTweedeSchijf ∧
      Box1.tarief2025Voor1946.grensTweedeSchijf = Box1.tarief2025.grensTweedeSchijf := by
  decide +kernel

/-- Each printed kolom III amount is the exact tax at the start of its row, rounded down to whole
euros: for 2026, 3.149 of 3.149,523 and 18.001 of 18.001,3508 (art. 2.10), 3.330 of 3.330,963
and 17.341 of 17.341,0068 (art. 2.10a).

Belastingplan 2026 art. XLVI: kolom III is changed «in de bedragen die na toepassing van die
bepalingen voortvloeien uit de bij het begin van het kalenderjaar 2026 in de kolommen I en II van
die tabellen vermelde bedragen en de in kolom IV van die tabel vermelde percentages.» The article
names no rounding; the rounding down is an observation, and it is why the tax drops a little at
each boundary. -/
theorem kolomIII_2026 :
    (⌊Box1.tarief2026.percentageEersteSchijf * Box1.tarief2026.grensEersteSchijf⌋ : ℚ)
        = Box1.tarief2026.bedragTweedeSchijf ∧
      (⌊Box1.tarief2026.bedragTweedeSchijf + Box1.tarief2026.percentageTweedeSchijf
          * (Box1.tarief2026.grensTweedeSchijf - Box1.tarief2026.grensEersteSchijf)⌋ : ℚ)
        = Box1.tarief2026.bedragDerdeSchijf ∧
      (⌊Box1.tarief2026Voor1946.percentageEersteSchijf
          * Box1.tarief2026Voor1946.grensEersteSchijf⌋ : ℚ)
        = Box1.tarief2026Voor1946.bedragTweedeSchijf ∧
      (⌊Box1.tarief2026Voor1946.bedragTweedeSchijf
          + Box1.tarief2026Voor1946.percentageTweedeSchijf
            * (Box1.tarief2026Voor1946.grensTweedeSchijf
              - Box1.tarief2026Voor1946.grensEersteSchijf)⌋ : ℚ)
        = Box1.tarief2026Voor1946.bedragDerdeSchijf := by
  decide +kernel

/-- The 2025 tables were built the same way: 3.140 of 3.140,6297 and 17.523 of 17.523,3248
(art. 2.10), 3.309 of 3.309,0134 and 16.919 of 16.919,862 (art. 2.10a).

Belastingplan 2025 art. LIX (Stb. 2024, 434) is the 2025 counterpart of art. XLVI: «worden de
bedragen in kolom III van de tabellen in de artikelen 2.10, eerste lid, en 2.10a, eerste lid, van
de Wet inkomstenbelasting 2001, [...] bij ministeriële regeling gewijzigd in de bedragen die na
toepassing van die artikelen voortvloeien uit de aan het begin van de betreffende kalenderjaren in
de kolommen I en II van die tabellen vermelde bedragen en de in kolom IV van die tabellen vermelde
percentages.» It names no rounding either; the rounding down is an observation. -/
theorem kolomIII_2025 :
    (⌊Box1.tarief2025.percentageEersteSchijf * Box1.tarief2025.grensEersteSchijf⌋ : ℚ)
        = Box1.tarief2025.bedragTweedeSchijf ∧
      (⌊Box1.tarief2025.bedragTweedeSchijf + Box1.tarief2025.percentageTweedeSchijf
          * (Box1.tarief2025.grensTweedeSchijf - Box1.tarief2025.grensEersteSchijf)⌋ : ℚ)
        = Box1.tarief2025.bedragDerdeSchijf ∧
      (⌊Box1.tarief2025Voor1946.percentageEersteSchijf
          * Box1.tarief2025Voor1946.grensEersteSchijf⌋ : ℚ)
        = Box1.tarief2025Voor1946.bedragTweedeSchijf ∧
      (⌊Box1.tarief2025Voor1946.bedragTweedeSchijf
          + Box1.tarief2025Voor1946.percentageTweedeSchijf
            * (Box1.tarief2025Voor1946.grensTweedeSchijf
              - Box1.tarief2025Voor1946.grensEersteSchijf)⌋ : ℚ)
        = Box1.tarief2025Voor1946.bedragDerdeSchijf := by
  decide +kernel

/-! ## Art. 10.1: the credit amounts from 2025 to 2026 -/

/-- Every 2026 credit amount that art. 10.1 indexes is the 2025 amount times 1,015312, rounded to
whole euros in the taxpayer's favour: up for the amounts (3.068 → 3.114,98 → 3.115, 980 →
995,006 → 996, ...), down for the IACK threshold (6.145 → 6.239,09 → 6.239).

Art. 10.1 lid 1 lists «8.11, tweede lid, eerste volzin, onderdeel a, 8.14a, 8.16a, 8.17, 8.18»,
«het in artikel 8.10, tweede lid, eerstvermelde bedrag» and the second amounts of 8.11 lid 2 b
and c: «Deze bedragen worden berekend door de te vervangen bedragen te vermenigvuldigen met de
tabelcorrectiefactor en vervolgens de nodig geachte afronding aan te brengen.» The regulation
started from the 2025 amounts rounded to two decimals (Stcrt. 2025, 40487, toelichting), which are
not published, and the law leaves the rounding open. So this is a consistency check on the printed
amounts, and the direction of the rounding is an observation. -/
theorem heffingskortingen_bedragen_2026 :
    (⌈Heffingskortingen.p2025.ahkBedrag * indexatiefactor2026⌉ : ℚ)
        = Heffingskortingen.p2026.ahkBedrag ∧
      (⌈Heffingskortingen.p2025.akMaximumA * indexatiefactor2026⌉ : ℚ)
        = Heffingskortingen.p2026.akMaximumA ∧
      (⌈Heffingskortingen.p2025.akMaximumB * indexatiefactor2026⌉ : ℚ)
        = Heffingskortingen.p2026.akMaximumB ∧
      (⌈Heffingskortingen.p2025.akMaximumC * indexatiefactor2026⌉ : ℚ)
        = Heffingskortingen.p2026.akMaximumC ∧
      (⌊Heffingskortingen.p2025.iackGrens * indexatiefactor2026⌋ : ℚ)
        = Heffingskortingen.p2026.iackGrens ∧
      (⌈Heffingskortingen.p2025.iackMaximum * indexatiefactor2026⌉ : ℚ)
        = Heffingskortingen.p2026.iackMaximum ∧
      (⌈Heffingskortingen.p2025.jgkBedrag * indexatiefactor2026⌉ : ℚ)
        = Heffingskortingen.p2026.jgkBedrag ∧
      (⌈Heffingskortingen.p2025.oukBedrag * indexatiefactor2026⌉ : ℚ)
        = Heffingskortingen.p2026.oukBedrag ∧
      (⌈Heffingskortingen.p2025.oukAfbouwgrens * indexatiefactor2026⌉ : ℚ)
        = Heffingskortingen.p2026.oukAfbouwgrens ∧
      (⌈Heffingskortingen.p2025.aokBedrag * indexatiefactor2026⌉ : ℚ)
        = Heffingskortingen.p2026.aokBedrag := by
  decide +kernel

/-- The credit percentages that hoofdstuk 10 does not replace are the same in 2025 and 2026:
6,51% of art. 8.11 lid 2 d (art. 10.7 lid 1 lists only the percentages of onderdelen a, b and c),
11,45% of art. 8.14a, 15% of art. 8.17 and 0,1% of art. 8.19 (art. 10.1 lists amounts only). -/
theorem heffingskortingen_vaste_percentages :
    Heffingskortingen.p2026.akAfbouwpercentage = Heffingskortingen.p2025.akAfbouwpercentage ∧
      Heffingskortingen.p2026.iackPercentage = Heffingskortingen.p2025.iackPercentage ∧
      Heffingskortingen.p2026.oukAfbouwpercentage = Heffingskortingen.p2025.oukAfbouwpercentage ∧
      Heffingskortingen.p2026.groenPercentage = Heffingskortingen.p2025.groenPercentage := by
  decide +kernel

/-! ## Art. 10.6b and 10.7: the credit percentages and the minimum-wage amounts -/

/-- The 2026 phase-out percentage of the algemene heffingskorting, 6,398%, is € 3.115 divided by
the distance from € 29.736 to the start of the top bracket € 78.426 (6,39762%), rounded half up
to three decimals, so the credit would reach nil at the start of the top bracket.

Art. 10.6b lid 2: «Het percentage in artikel 8.10, tweede lid, wordt berekend door na toepassing
van het derde lid het in artikel 8.10, tweede lid, eerstvermelde bedrag te delen door het
verschil tussen het in de tabel van artikel 2.10, eerste lid, in de tweede kolom als laatste
vermelde bedrag en het in artikel 8.10, tweede lid, laatstvermelde bedrag. Dit berekende
percentage wordt rekenkundig afgerond op drie decimalen.» -/
theorem ahk_afbouwpercentage_2026 :
    Heffingskortingen.p2026.ahkAfbouwpercentage
      = rekenkundigOpDrieDecimalen (Heffingskortingen.p2026.ahkBedrag
          / (Box1.tarief2026.grensTweedeSchijf - Heffingskortingen.p2026.ahkAfbouwgrens)) := by
  decide +kernel

/-- The 2025 phase-out percentage, 6,337%, is 3.068 / (76.817 − 28.406) = 6,33740% rounded the
same way (art. 10.6b lid 2). -/
theorem ahk_afbouwpercentage_2025 :
    Heffingskortingen.p2025.ahkAfbouwpercentage
      = rekenkundigOpDrieDecimalen (Heffingskortingen.p2025.ahkBedrag
          / (Box1.tarief2025.grensTweedeSchijf - Heffingskortingen.p2025.ahkAfbouwgrens)) := by
  decide +kernel

/-- The 2026 arbeidskorting percentages are the slopes that join the printed maxima at the
printed thresholds, rounded half up to three decimals: 996 / 11.965 = 8,32428% → 8,324%;
4.304 / 13.880 = 31,00865% → 31,009%; 385 / 19.747 = 1,94966% → 1,950%.

Art. 10.7 lid 2: the percentage of onderdeel a is the amount of onderdeel a «te delen door het
volgens het vierde lid berekende bedrag» (the first threshold of b). Lid 3: the percentage of b is
the difference of the maxima of b and a divided by the difference of «93,87% van het twaalfvoud
[...]» of the minimum wage (the amount of lid 6, the first threshold of c) and the amount of
lid 4.
Lid 5: the percentage of c is the difference of the maxima of c and b divided by the difference
of the amounts of lid 7 (the threshold of d) and lid 6. Lid 8: «rekenkundig afgerond op drie
decimalen». The law divides by the unrounded minimum-wage amounts; with the printed amounts this
is a consistency check. -/
theorem arbeidskorting_percentages_2026 :
    let p := Heffingskortingen.p2026
    p.akPercentageA = rekenkundigOpDrieDecimalen (p.akMaximumA / p.akGrensB) ∧
      p.akPercentageB
        = rekenkundigOpDrieDecimalen ((p.akMaximumB - p.akMaximumA) / (p.akGrensC - p.akGrensB)) ∧
      p.akPercentageC = rekenkundigOpDrieDecimalen
        ((p.akMaximumC - p.akMaximumB) / (p.akAfbouwgrens - p.akGrensC)) := by
  decide +kernel

/-- The 2025 arbeidskorting percentages follow the same way: 980 / 12.169 → 8,053%;
4.240 / 14.119 → 30,030%; 379 / 16.783 → 2,258% (art. 10.7 lid 2, 3, 5 and 8, text of 2025). -/
theorem arbeidskorting_percentages_2025 :
    let p := Heffingskortingen.p2025
    p.akPercentageA = rekenkundigOpDrieDecimalen (p.akMaximumA / p.akGrensB) ∧
      p.akPercentageB
        = rekenkundigOpDrieDecimalen ((p.akMaximumB - p.akMaximumA) / (p.akGrensC - p.akGrensB)) ∧
      p.akPercentageC = rekenkundigOpDrieDecimalen
        ((p.akMaximumC - p.akMaximumB) / (p.akAfbouwgrens - p.akGrensC)) := by
  decide +kernel

/-- The four 2026 amounts that art. 10.6b lid 3 and art. 10.7 lid 4, 6 and 7 tie to the minimum
wage come out at their printed values from twelve times € 2.294,40 (€ 27.532,80), each rounded to
whole euros in the taxpayer's favour: 108% (29.735,42) up to € 29.736, 43,46% (11.965,75) and
93,87% (25.845,04) down to € 11.965 and € 25.845, and 93,87% of 239,57% minus € 16.325
(45.591,96) up to € 45.592.

Art. 10.6b lid 3: «[...] wordt gesteld op 108% van het twaalfvoud van het in artikel 8, eerste
lid, onderdeel b, van de Wet minimumloon en minimumvakantiebijslag bedoelde bedrag.» Art. 10.7
lid 4: «43,46% van het twaalfvoud [...]»; lid 6: «93,87% van het twaalfvoud [...]»; lid 7: «93,87%
van 239,57% van het twaalfvoud [...], verminderd met € 16.325.» The articles name no rounding for
these amounts; the direction is an observation. The figure of 1 January 2026 is the one that
fits; that of 1 July 2025 (€ 2.245,80) would give € 29.106 for the first amount. -/
theorem minimumloonbedragen_2026 :
    let m := 12 * minimumloonPerMaand2026
    (⌈108 / 100 * m⌉ : ℚ) = Heffingskortingen.p2026.ahkAfbouwgrens ∧
      (⌊4346 / 10000 * m⌋ : ℚ) = Heffingskortingen.p2026.akGrensB ∧
      (⌊9387 / 10000 * m⌋ : ℚ) = Heffingskortingen.p2026.akGrensC ∧
      (⌈9387 / 10000 * (23957 / 10000 * m) - 16325⌉ : ℚ)
        = Heffingskortingen.p2026.akAfbouwgrens := by
  decide +kernel

/-- The same for 2025 with the 2025 text of art. 10.7 (46,27%, 99,95%, 225% and € 16.079): twelve
times € 2.191,80 (€ 26.301,60) gives 28.405,73, 12.169,75, 26.288,45 and 43.070,01, rounded the
same way to the printed 28.406, 12.169, 26.288 and 43.071 (art. 10.6b lid 3; 10.7 lid 4, 6, 7). -/
theorem minimumloonbedragen_2025 :
    let m := 12 * minimumloonPerMaand2025
    (⌈108 / 100 * m⌉ : ℚ) = Heffingskortingen.p2025.ahkAfbouwgrens ∧
      (⌊4627 / 10000 * m⌋ : ℚ) = Heffingskortingen.p2025.akGrensB ∧
      (⌊9995 / 10000 * m⌋ : ℚ) = Heffingskortingen.p2025.akGrensC ∧
      (⌈9995 / 10000 * (225 / 100 * m) - 16079⌉ : ℚ)
        = Heffingskortingen.p2025.akAfbouwgrens := by
  decide +kernel

/-- The € 16.325 that art. 10.7 lid 7 subtracts was € 16.079 in 2025. Art. 10.1 lid 1 lists the
amounts «vermeld» in art. 10.7, so it was indexed with 1,015312 (16.325,20) and rounded down to
whole euros; it is subtracted from the threshold, so rounding down favours the taxpayer here too.

Stcrt. 2025, 40487, art. I, onderdeel AH: «In artikel 10.7, zevende lid, wordt ‘€ 16.079’
vervangen door ‘€ 16.325’.» The direction of the rounding is an observation. -/
theorem aftrekbedrag_10_7_lid7_2026 :
    (⌊(16079 : ℚ) * indexatiefactor2026⌋ : ℚ) = 16325 := by
  decide +kernel

/-- The printed percentage of arbeidskorting b does not fit the unrounded thresholds: with the
unrounded minimum-wage amounts in the denominator and the printed maxima in the numerator, art.
10.7 lid 3 would give 31,010% for 2026 and 30,031% for 2025, not the printed 31,009% and 30,030%.
With the printed thresholds it gives the printed percentages (`arbeidskorting_percentages_2026`
and `_2025`). For lid 2 and 5 and art. 10.6b lid 2 both ways give the printed percentage. -/
theorem arbeidskorting_percentageB_ongerond :
    let m := 12 * minimumloonPerMaand2026
    let n := 12 * minimumloonPerMaand2025
    let p := Heffingskortingen.p2026
    let q := Heffingskortingen.p2025
    rekenkundigOpDrieDecimalen ((p.akMaximumB - p.akMaximumA)
        / (9387 / 10000 * m - 4346 / 10000 * m)) = pct 31.010 ∧
      pct 31.010 ≠ p.akPercentageB ∧
      rekenkundigOpDrieDecimalen ((q.akMaximumB - q.akMaximumA)
        / (9995 / 10000 * n - 4627 / 10000 * n)) = pct 30.031 ∧
      pct 30.031 ≠ q.akPercentageB ∧
      rekenkundigOpDrieDecimalen (p.akMaximumA / (4346 / 10000 * m)) = p.akPercentageA ∧
      rekenkundigOpDrieDecimalen ((p.akMaximumC - p.akMaximumB)
        / (9387 / 10000 * (23957 / 10000 * m) - 16325 - 9387 / 10000 * m)) = p.akPercentageC ∧
      rekenkundigOpDrieDecimalen (p.ahkBedrag
        / (Box1.tarief2026.grensTweedeSchijf - 108 / 100 * m)) = p.ahkAfbouwpercentage ∧
      rekenkundigOpDrieDecimalen (q.akMaximumA / (4627 / 10000 * n)) = q.akPercentageA ∧
      rekenkundigOpDrieDecimalen ((q.akMaximumC - q.akMaximumB)
        / (9995 / 10000 * (225 / 100 * n) - 16079 - 9995 / 10000 * n)) = q.akPercentageC ∧
      rekenkundigOpDrieDecimalen (q.ahkBedrag
        / (Box1.tarief2025.grensTweedeSchijf - 108 / 100 * n)) = q.ahkAfbouwpercentage := by
  decide +kernel

/-! ## Box 3 from 2025 to 2026 -/

/-- The heffingvrij vermogen went from € 57.684 to € 59.357: times the full tabelcorrectiefactor
1,029 (59.356,836), rounded up. Art. 5.5 is exempt from both 2026 cuts: Belastingplan 2026 art.
XLI lid 3 and the btw law art. II lid 3 (as amended by Stb. 2025, 444): «Het eerste lid is niet
van toepassing op de bedragen, genoemd in de artikelen 4.17a, achtste lid, onderdeel c, 5.5,
[...]». -/
theorem heffingvrijVermogen_2026 :
    (⌈Box3.p2025.heffingvrijVermogen * tabelcorrectiefactor2026⌉ : ℚ)
      = Box3.p2026Wettekst.heffingvrijVermogen := by
  decide +kernel

/-- The debt threshold of art. 5.3 lid 3 f stayed € 3.800 (and € 7.600 for partners):
3.800 × 1,015312 = 3.858,19 is below 3.900, so a rounding down to a multiple of € 100 leaves it.
The toelichting of Stcrt. 2025, 40487 says only «Door de toegepaste afrondingsregel leidt de
inflatiecorrectie [...] niet tot een aanpassing van de bedragen in de artikelen [...] 5.3, derde
lid, onderdeel f»; the € 100 step is a reading. The partners' amount is twice the single amount
in both years (an observation). It does not follow from the same step on its own: 7.600 ×
1,015312 = 7.716,37 would round down to € 7.700. -/
theorem schuldendrempel_2026 :
    Box3.p2026Wettekst.schuldendrempel = Box3.p2025.schuldendrempel ∧
      Box3.p2025.schuldendrempel ≤ Box3.p2025.schuldendrempel * indexatiefactor2026 ∧
      Box3.p2025.schuldendrempel * indexatiefactor2026 < Box3.p2025.schuldendrempel + 100 ∧
      Box3.p2026Wettekst.schuldendrempelPartners = 2 * Box3.p2026Wettekst.schuldendrempel ∧
      Box3.p2025.schuldendrempelPartners = 2 * Box3.p2025.schuldendrempel := by
  decide +kernel

/-- The box 3 percentages in the statute text have at most two decimals, as art. 10.6ter lid 8
orders («rekenkundig afgerond op twee decimalen»), and the rate of art. 2.13 is 36% in both years
(hoofdstuk 10 does not index it). -/
theorem box3_percentages_twee_decimalen :
    rekenkundigOpTweeDecimalen Box3.p2026Wettekst.rendementBanktegoeden
        = Box3.p2026Wettekst.rendementBanktegoeden ∧
      rekenkundigOpTweeDecimalen Box3.p2026Wettekst.rendementOverigeBezittingen
        = Box3.p2026Wettekst.rendementOverigeBezittingen ∧
      rekenkundigOpTweeDecimalen Box3.p2026Wettekst.rendementSchulden
        = Box3.p2026Wettekst.rendementSchulden ∧
      rekenkundigOpTweeDecimalen Box3.p2025.rendementBanktegoeden
        = Box3.p2025.rendementBanktegoeden ∧
      rekenkundigOpTweeDecimalen Box3.p2025.rendementOverigeBezittingen
        = Box3.p2025.rendementOverigeBezittingen ∧
      rekenkundigOpTweeDecimalen Box3.p2025.rendementSchulden = Box3.p2025.rendementSchulden ∧
      Box3.p2026Wettekst.tarief = Box3.p2025.tarief := by
  decide +kernel

/-- The box 3 exemption amounts went up with the factor 1,015312, rounded up to whole euros:
€ 8.769 (8.903,27) to € 8.904 for death-cover insurance (art. 5.10 a), € 661 (671,12) to € 672 for
cash (art. 5.10 d) and € 26.312 (26.714,89) to € 26.715 for green investments (art. 5.13). The
partners' amounts are twice the single ones in both years; 1.322 × 1,015312 rounded up would be
1.343, not the printed € 1.344. The € 123.428 of art. 5.32a is not in the list of art. 10.1 and
did not change.

Art. 10.1 lid 1 names art. 5.10 and 5.13; the rounding and the doubling are observations. -/
theorem box3_vrijstellingen_2026 :
    (⌈Box3.vrijstellingen2025.uitvaartverzekering * indexatiefactor2026⌉ : ℚ)
        = Box3.vrijstellingen2026.uitvaartverzekering ∧
      (⌈Box3.vrijstellingen2025.contantGeld * indexatiefactor2026⌉ : ℚ)
        = Box3.vrijstellingen2026.contantGeld ∧
      (⌈Box3.vrijstellingen2025.groeneBeleggingen * indexatiefactor2026⌉ : ℚ)
        = Box3.vrijstellingen2026.groeneBeleggingen ∧
      (⌈Box3.vrijstellingen2025.contantGeldPartners * indexatiefactor2026⌉ : ℚ) = 1343 ∧
      Box3.vrijstellingen2026.contantGeldPartners = 2 * Box3.vrijstellingen2026.contantGeld ∧
      Box3.vrijstellingen2025.contantGeldPartners = 2 * Box3.vrijstellingen2025.contantGeld ∧
      Box3.vrijstellingen2026.groeneBeleggingenPartners
        = 2 * Box3.vrijstellingen2026.groeneBeleggingen ∧
      Box3.vrijstellingen2025.groeneBeleggingenPartners
        = 2 * Box3.vrijstellingen2025.groeneBeleggingen ∧
      Box3.vrijstellingen2026.kapitaalverzekering = Box3.vrijstellingen2025.kapitaalverzekering ∧
      Box3.vrijstellingen2026.kapitaalverzekeringPartners
        = Box3.vrijstellingen2025.kapitaalverzekeringPartners := by
  decide +kernel

/-! ## Art. 10.3 with 10.5: the eigenwoningforfait -/

/-- The 2026 forfait threshold € 1.350.000 is the 2025 threshold € 1.330.000 times 1,015312
(1.350.364,96), rounded down to a multiple of € 10.000.

Art. 10.3 lid 2: «Het laatstvermelde bedrag in de eerste, tweede en derde kolom [...] in artikel
3.112, eerste lid, en het in artikel 3.112, vijfde lid, tweede volzin, als eerste en als laatste
vermelde bedrag, worden berekend door het te vervangen bedrag te vermenigvuldigen met de
tabelcorrectiefactor [...]»; the factor is 1,015312 in 2026 (Belastingplan 2026 art. XLI lid 1
names art. 10.3 lid 2); art. 10.5 lid 1 rounds down to € 10.000. -/
theorem forfaitgrens_2026 :
    naarBenedenOpTienduizend (EigenWoning.p2025.forfaitGrens5 * indexatiefactor2026)
      = EigenWoning.p2026.forfaitGrens5 := by
  decide +kernel

/-- The law starts from the unrounded 2025 threshold (art. 10.5 lid 1, third sentence). Every
unrounded threshold from € 1.330.000 up to where the product reaches € 1.360.000 (just under
€ 1.339.490) gives the printed € 1.350.000 (art. 10.3 lid 2, 10.5 lid 1). -/
theorem forfaitgrens_2026_ongerond (u : Euro) (h0 : 1330000 ≤ u)
    (h1 : u * indexatiefactor2026 < 1360000) :
    naarBenedenOpTienduizend (u * indexatiefactor2026) = EigenWoning.p2026.forfaitGrens5 := by
  have hf : indexatiefactor2026 = 1.015312 := rfl
  have hp : EigenWoning.p2026.forfaitGrens5 = ((135 : ℤ) : ℚ) * 10000 := by
    norm_num [EigenWoning.p2026]
  rw [hp, naarBenedenOpTienduizend_eq_iff, hf]
  rw [hf] at h1
  push_cast
  constructor <;> linarith

/-- The unrounded base matters: an unrounded 2025 threshold of € 1.339.500, which the 2025 text
also prints as € 1.330.000, would give € 1.360.000 for 2026 (art. 10.3 lid 2, 10.5 lid 1). -/
theorem forfaitgrens_2026_ongerond_hoger :
    naarBenedenOpTienduizend 1339500 = EigenWoning.p2025.forfaitGrens5 ∧
      naarBenedenOpTienduizend (1339500 * indexatiefactor2026) = 1360000 := by
  decide +kernel

/-- The forfait table and the absence rule (lid 5) use the same threshold in both years: art.
10.3 lid 2 indexes the amounts of art. 3.112 lid 1 and lid 5 from the same base with the same
factor. -/
theorem uitzendingsgrens_gelijk :
    EigenWoning.p2026.uitzendingGrens = EigenWoning.p2026.forfaitGrens5 ∧
      EigenWoning.p2025.uitzendingGrens = EigenWoning.p2025.forfaitGrens5 := by
  decide +kernel

/-- The fixed amounts are the threshold times the percentage: € 4.725 = 0,35% of € 1.350.000 and
€ 7.425 = 0,55% of € 1.350.000 in 2026; € 4.655 and € 7.315 of € 1.330.000 in 2025. So the
forfait has no jump at the threshold.

Art. 10.3 lid 8: «Het in de derde kolom van artikel 3.112, eerste lid, eerstvermelde bedrag wordt
berekend door het volgens het tweede lid berekende laatstvermelde bedrag in de eerste kolom van
artikel 3.112, eerste lid, te vermenigvuldigen met het volgens het derde lid berekende, als vierde
vermelde percentage [...]. Het in artikel 3.112, vijfde lid, tweede volzin, als tweede vermelde
bedrag wordt berekend door het volgens het tweede lid berekende eerstvermelde bedrag [...] te
vermenigvuldigen met het volgens het zevende lid berekende percentage [...].» The exact products
fit lid 8 applied to the rounded threshold and percentages. -/
theorem forfait_vaste_bedragen :
    EigenWoning.p2026.forfaitVastBedrag
        = EigenWoning.p2026.forfaitGrens5 * EigenWoning.p2026.forfaitPct4 ∧
      EigenWoning.p2026.uitzendingVastBedrag
        = EigenWoning.p2026.uitzendingGrens * EigenWoning.p2026.uitzendingPct ∧
      EigenWoning.p2025.forfaitVastBedrag
        = EigenWoning.p2025.forfaitGrens5 * EigenWoning.p2025.forfaitPct4 ∧
      EigenWoning.p2025.uitzendingVastBedrag
        = EigenWoning.p2025.uitzendingGrens * EigenWoning.p2025.uitzendingPct := by
  decide +kernel

/-- The three lower forfait percentages and the absence percentage follow from the fourth
percentage 0,35%: 0,4, 0,6 and 0,8 times it (0,14%, 0,21%, 0,28%) round down to 0,10%, 0,20% and
0,25%, and 10/6 times it (0,5833%) to 0,55%, in 2026 and 2025.

Art. 10.3 lid 6: «De in artikel 3.112, eerste lid, derde kolom, eerstvermelde drie percentages
worden achtereenvolgens berekend door het volgens het derde lid berekende, als vierde vermelde
percentage [...] te vermenigvuldigen met 0,4, 0,6 en 0,8.» Lid 7: «[...] te vermenigvuldigen met
10/6.» Art. 10.5 lid 1 rounds down to 0,05 point. This starts from the rounded fourth percentage;
`forfait_lid6_7_unrounded` covers the other reading. -/
theorem forfait_lid6_7 :
    naarBenedenOpVijfhonderdste (4 / 10 * EigenWoning.p2026.forfaitPct4)
        = EigenWoning.p2026.forfaitPct1 ∧
      naarBenedenOpVijfhonderdste (6 / 10 * EigenWoning.p2026.forfaitPct4)
        = EigenWoning.p2026.forfaitPct2 ∧
      naarBenedenOpVijfhonderdste (8 / 10 * EigenWoning.p2026.forfaitPct4)
        = EigenWoning.p2026.forfaitPct3 ∧
      naarBenedenOpVijfhonderdste (10 / 6 * EigenWoning.p2026.forfaitPct4)
        = EigenWoning.p2026.uitzendingPct ∧
      naarBenedenOpVijfhonderdste (4 / 10 * EigenWoning.p2025.forfaitPct4)
        = EigenWoning.p2025.forfaitPct1 ∧
      naarBenedenOpVijfhonderdste (6 / 10 * EigenWoning.p2025.forfaitPct4)
        = EigenWoning.p2025.forfaitPct2 ∧
      naarBenedenOpVijfhonderdste (8 / 10 * EigenWoning.p2025.forfaitPct4)
        = EigenWoning.p2025.forfaitPct3 ∧
      naarBenedenOpVijfhonderdste (10 / 6 * EigenWoning.p2025.forfaitPct4)
        = EigenWoning.p2025.uitzendingPct := by
  decide +kernel

/-- If lid 6 and 7 start from the unrounded fourth percentage `q`, the printed 0,10%, 0,20%,
0,25% and 0,55% still follow for every `q` from 0,35% up to (not including) 0,36%
(art. 10.3 lid 6 and 7, 10.5 lid 1). -/
theorem forfait_lid6_7_unrounded (q : ℚ) (h0 : pct 0.35 ≤ q) (h1 : q < pct 0.36) :
    naarBenedenOpVijfhonderdste (4 / 10 * q) = EigenWoning.p2026.forfaitPct1 ∧
      naarBenedenOpVijfhonderdste (6 / 10 * q) = EigenWoning.p2026.forfaitPct2 ∧
      naarBenedenOpVijfhonderdste (8 / 10 * q) = EigenWoning.p2026.forfaitPct3 ∧
      naarBenedenOpVijfhonderdste (10 / 6 * q) = EigenWoning.p2026.uitzendingPct := by
  norm_num [pct] at h0 h1
  have e1 : EigenWoning.p2026.forfaitPct1 = ((2 : ℤ) : ℚ) / 2000 := by
    norm_num [EigenWoning.p2026, pct]
  have e2 : EigenWoning.p2026.forfaitPct2 = ((4 : ℤ) : ℚ) / 2000 := by
    norm_num [EigenWoning.p2026, pct]
  have e3 : EigenWoning.p2026.forfaitPct3 = ((5 : ℤ) : ℚ) / 2000 := by
    norm_num [EigenWoning.p2026, pct]
  have e4 : EigenWoning.p2026.uitzendingPct = ((11 : ℤ) : ℚ) / 2000 := by
    norm_num [EigenWoning.p2026, pct]
  rw [e1, e2, e3, e4, naarBenedenOpVijfhonderdste_eq_iff, naarBenedenOpVijfhonderdste_eq_iff,
    naarBenedenOpVijfhonderdste_eq_iff, naarBenedenOpVijfhonderdste_eq_iff]
  push_cast
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- From an unrounded fourth percentage of 0,36% or more (below 0,39%), lid 7 would give 0,60%
for temporary absence, not the printed 0,55% (art. 10.3 lid 7, 10.5 lid 1). The exact range that
does give 0,55% is in `forfait_lid7_unrounded_iff`. -/
theorem forfait_lid7_unrounded_fails (q : ℚ) (h0 : pct 0.36 ≤ q) (h1 : q < pct 0.39) :
    naarBenedenOpVijfhonderdste (10 / 6 * q) = pct 0.60 := by
  norm_num [pct] at h0 h1
  rw [show pct 0.60 = ((12 : ℤ) : ℚ) / 2000 by norm_num [pct],
    naarBenedenOpVijfhonderdste_eq_iff]
  push_cast
  constructor <;> linarith

/-- If lid 7 starts from an unrounded fourth percentage `q`, it gives the printed 0,55% exactly
when `q` is at least 0,33% and below 0,36% (art. 10.3 lid 7, 10.5 lid 1). -/
theorem forfait_lid7_unrounded_iff (q : ℚ) :
    naarBenedenOpVijfhonderdste (10 / 6 * q) = EigenWoning.p2026.uitzendingPct ↔
      pct 0.33 ≤ q ∧ q < pct 0.36 := by
  have e : EigenWoning.p2026.uitzendingPct = ((11 : ℤ) : ℚ) / 2000 := by
    norm_num [EigenWoning.p2026, pct]
  rw [e, naarBenedenOpVijfhonderdste_eq_iff]
  norm_num [pct]
  constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith

/-- Art. 10.3 lid 3 applied to the printed 2025 fourth percentage does not give the printed 2026
one: 0,35% × ih × iw = 0,3319% rounds down to 0,30%, not 0,35% (art. 10.3 lid 3 to 5, 10.5
lid 1). The law starts from the unrounded 2025 percentage (art. 10.5 lid 1, third sentence),
which is not published. -/
theorem forfait_pct4_from_printed_2025 :
    naarBenedenOpVijfhonderdste
        (EigenWoning.p2025.forfaitPct4 * factorWoninghuren2026 * factorWoningwaarden2026)
      = pct 0.30 ∧
    naarBenedenOpVijfhonderdste
        (EigenWoning.p2025.forfaitPct4 * factorWoninghuren2026 * factorWoningwaarden2026)
      ≠ EigenWoning.p2026.forfaitPct4 := by
  decide +kernel

/-- For every unrounded 2025 fourth percentage `q` below 0,40% (the 2025 text prints 0,35%, so it
was at least 0,35% and below 0,40%), art. 10.3 lid 3 gives the printed 2026 percentage 0,35%
exactly when `q` is at least 0,35% / (ih · iw), about 0,3691% (art. 10.3 lid 3 to 5, 10.5
lid 1). -/
theorem forfait_pct4_2026_iff (q : ℚ) (h1 : q < pct 0.40) :
    naarBenedenOpVijfhonderdste (q * factorWoninghuren2026 * factorWoningwaarden2026)
        = EigenWoning.p2026.forfaitPct4 ↔
      pct 0.35 / (factorWoninghuren2026 * factorWoningwaarden2026) ≤ q := by
  have hc : factorWoninghuren2026 * factorWoningwaarden2026 = 6617500 / 6978307 := by
    norm_num [factorWoninghuren2026, factorWoningwaarden2026]
  have hp : EigenWoning.p2026.forfaitPct4 = ((7 : ℤ) : ℚ) / 2000 := by
    norm_num [EigenWoning.p2026, pct]
  rw [mul_assoc, hc, hp, naarBenedenOpVijfhonderdste_eq_iff]
  norm_num [pct] at h1 ⊢
  rw [div_le_iff₀ (by norm_num)]
  constructor
  · rintro ⟨h, -⟩; linarith
  · intro h; constructor <;> linarith

/-- The printed figures fit art. 10.3 lid 7 only when it starts from the rounded fourth
percentage. Take any unrounded 2025 fourth percentage `q` below 0,40%. If art. 10.3 lid 3 turns it
into the printed 2026 percentage 0,35% (starting from the unrounded figure, as art. 10.5 lid 1
orders), then 10/6 times that same `q` does not round down to the 0,55% printed for 2025.
`forfait_lid6_7` shows that the rounded 0,35% does give it (art. 10.3 lid 3 and 7, 10.5 lid 1). -/
theorem forfait_lid7_2025_niet_onafgerond (q : ℚ) (h1 : q < pct 0.40)
    (h : naarBenedenOpVijfhonderdste (q * factorWoninghuren2026 * factorWoningwaarden2026)
      = EigenWoning.p2026.forfaitPct4) :
    naarBenedenOpVijfhonderdste (10 / 6 * q) ≠ EigenWoning.p2025.uitzendingPct := by
  have hq := (forfait_pct4_2026_iff q h1).1 h
  have hmin : pct 0.36 ≤ pct 0.35 / (factorWoninghuren2026 * factorWoningwaarden2026) := by
    decide +kernel
  have he : EigenWoning.p2025.uitzendingPct = EigenWoning.p2026.uitzendingPct := by decide +kernel
  rw [he]
  intro h7
  exact absurd ((forfait_lid7_unrounded_iff q).1 h7).2 (not_lt.2 (le_trans hmin hq))

/-- The other reading of «vijfhonderdste» (1/500 of a percent, 0,002 point) would leave
0,4 × 0,35% = 0,14% as it is, not the printed 0,10%; the 0,05-point reading of
`naarBenedenOpVijfhonderdste` gives the printed figure (art. 10.3 lid 6, 10.5 lid 1). -/
theorem vijfhonderdste_reading :
    (⌊4 / 10 * EigenWoning.p2026.forfaitPct4 * 50000⌋ : ℚ) / 50000 = pct 0.14 ∧
      pct 0.14 ≠ EigenWoning.p2026.forfaitPct1 := by
  decide +kernel

/-- The own-home figures that hoofdstuk 10 does not index are the same in 2025 and 2026: the
four lower bounds of the forfait table (art. 10.3 lid 1 names only the last amounts of the first
two columns), the 2,35% above the threshold in lid 1 and lid 5 (not among «de eerste vier
percentages» or «het percentage in de eerste volzin»), the 70% of art. 3.113 and the 1,5% and
€ 3.630 of art. 3.120 lid 5 (neither article is in the list of art. 10.1). -/
theorem eigen_woning_vaste_cijfers :
    let p := EigenWoning.p2026
    let q := EigenWoning.p2025
    p.forfaitGrens1 = q.forfaitGrens1 ∧ p.forfaitGrens2 = q.forfaitGrens2 ∧
      p.forfaitGrens3 = q.forfaitGrens3 ∧ p.forfaitGrens4 = q.forfaitGrens4 ∧
      p.forfaitPctBoven = q.forfaitPctBoven ∧ p.uitzendingPctBoven = q.uitzendingPctBoven ∧
      p.tijdelijkeVerhuurPct = q.tijdelijkeVerhuurPct ∧
      p.afsluitprovisiePct = q.afsluitprovisiePct ∧
      p.afsluitprovisieMax = q.afsluitprovisieMax := by
  decide +kernel

/-! ## Art. 10.6 and 10.6bis: room letting and the Hillen percentage -/

/-- The room-letting limit went from € 6.324 to € 6.633: times the rent index ratio
132,35 / 126,19 (6.632,71), rounded up to whole euros.

Art. 10.6 lid 1: «Dit bedrag wordt berekend door het te vervangen bedrag te vermenigvuldigen met
de verhouding van het indexcijfer van de woninghuren over juli van het voorafgaande kalenderjaar
tot dat indexcijfer over juli van het tweede voorafgaande kalenderjaar, en vervolgens de nodig
geachte afronding aan te brengen.» The direction of the rounding is an observation. -/
theorem kamerverhuurgrens_2026 :
    (⌈EigenWoning.p2025.kamerverhuurGrens * factorWoninghuren2026⌉ : ℚ)
      = EigenWoning.p2026.kamerverhuurGrens := by
  decide +kernel

/-- The printed 2026 Hillen percentage, 71,867%, is not what art. 10.6bis gives: 76 2/3% minus
4,8 points is 71 13/15% = 71,8666…%, which is 1/3000 of a point lower.

Art. 10.6bis: «Dit percentage wordt berekend door het te vervangen percentage te verlagen met
4,8%-punt.» The article orders no rounding. A finding about the printed figure (Stcrt. 2025,
40487), which is law as printed; the model uses it. -/
theorem hillen_2026_not_exact :
    EigenWoning.p2026.hillenPct ≠ EigenWoning.p2025.hillenPct - pct 4.8 ∧
      EigenWoning.p2026.hillenPct - (EigenWoning.p2025.hillenPct - pct 4.8) = 1 / 300000 := by
  decide +kernel

/-- The printed 71,867% is 71,8666…% rounded half up to three decimals, the rounding art. 10.6b
and 10.7 order for the credit percentages (art. 10.6bis has none). The schedule of
`EigenWoning.hillenpercentage` starts from the printed figure. -/
theorem hillen_2026_rounded :
    EigenWoning.p2026.hillenPct
        = rekenkundigOpDrieDecimalen (EigenWoning.p2025.hillenPct - pct 4.8) ∧
      EigenWoning.hillenpercentage 0 = EigenWoning.p2026.hillenPct := by
  decide +kernel

end NlTax.Theorems.Indexatie
