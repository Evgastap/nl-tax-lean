import NlTax.Inkomstenbelasting
import NlTax.Toeslagen

/-!
# Hoofdstuk 10: the printed 2025, 2026 and 2027 figures obey the indexation rules

Hoofdstuk 10 of the Wet IB 2001 says how most amounts and percentages are replaced each year. The
model takes the printed figures as data; the theorems here check them against the rules that
produced them. The figures checked are
* for 2026: the box 1 rates and brackets, the own home, the credits and box 3;
* for 2027: every amount that hoofdstuk 10, the Awir, the Wkb and the Wht index, in all modules, and
  with them the 2026 amounts that the step to 2027 starts from.

A typo of one unit in the last printed digit of one of these figures breaks at least one theorem.
There are two exceptions: the box 3 percentages, of which only the two decimals are checked, and the
€ 153 million for energy investments of 2026, checked in whole millions. The rates that
`Heffingskortingen` repeats from the tariff are checked by `jaar2027_consistent`,
`jaar2026_consistent` and `jaar2025_consistent` in `NlTax.Inkomstenbelasting`.

In this file
* The statutory rounding rules and the 2026 factors.
* Relations within one year: the correction percentage of art. 2.10 lid 2, kolom III, the credit
  percentages and minimum-wage amounts, the eigenwoningforfait, the box 3 percentages.
* The step from 2025 to 2026: amounts times the 2026 factor and rounded, the rate changes of
  Belastingplan 2026, and the figures hoofdstuk 10 leaves alone.
* The step from 2026 to 2027, in the last sections: most tax amounts times 1,015548, the toeslagen
  with the full 1,0260, and the amounts that move in their own way.

Left out
* The yearly computation itself. The law starts from the unrounded figure of the year before (art.
  10.5 lid 1, third sentence), which is not published, so starting from the printed figure is a
  consistency check. For the forfait threshold and percentages, where the gap matters, the theorems
  quantify over the unrounded figure of the year before.
* How the box 3 percentages follow from the CBS and DNB series (art. 10.6ter).
* 2027 figures that an act or decree sets by itself (premiums, standaardpremie, box 2 rates, the
  cuts for businesses, the childcare prices and table) or that follow the AOW (the franchise for
  annuities, the income limits of the huurtoeslag).

Open legal questions
* Art. 10.1 orders «de nodig geachte afronding» without saying which. The printed amounts are
  rounded to whole euros in the taxpayer's favour; the theorems state that as an observation.
* Art. 10.3 lid 6 and 7 do not say whether they start from the rounded or the unrounded fourth
  percentage. The printed figures fit only the rounded one (`forfait_lid6_7`,
  `forfait_lid7_2025_niet_onafgerond`).
* The IACK maximum of 2027: the printed amounts give € 2.926, the official explanation € 2.927
  (`iack_maximum_2027`).

Sources: Wet IB 2001 (texts of 1 January 2025 and 2026); Belastingplan 2026, Stb. 2025, 444; Wet
behoud verlaagd btw-tarief op cultuur, media en sport, Stb. 2025, 339; Bijstellingsregeling directe
belastingen 2026 with its toelichting, Stcrt. 2025, 40487; Wet minimumloon en minimumvakantiebijslag
(texts of 1 January 2025 and 2026). For 2027: Belastingplan 2027, Stb. 2026, 484;
Bijstellingsregeling directe belastingen 2027 with its toelichting, Stcrt. 2026, 43889; Stb. 2026,
326; Stcrt. 2026, 38817, 39507, 40523 and 43045.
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

/-- The monthly minimum wage for benefit computations on 1 January 2025. Those of 2026 and 2027 are
in `NlTax.Toeslagen.Awir`.

Wet minimumloon en minimumvakantiebijslag art. 8 lid 1: «Het minimumloon bedraagt: [...] b. voor
de toepassing van wetten die ten aanzien van de berekening van uitkeringen of tegemoetkomingen
naar deze wet verwijzen: over elke uitbetalingstermijn van een maand [...] per 1 januari 2025:
€ 2.191,80». -/
@[artikel "Wet minimumloon en minimumvakantiebijslag" "8 lid 1 b (tekst 1-1-2025)"]
def minimumloonPerMaand2025 : Euro := 2191.80

/-! ## Helpers -/

/-- `naarBenedenOpVijfhonderdste x` is `k / 2000` exactly when `k ≤ 2000 x < k + 1`. -/
lemma naarBenedenOpVijfhonderdste_eq_iff (x : ℚ) (k : ℤ) :
    naarBenedenOpVijfhonderdste x = k / 2000 ↔ (k : ℚ) ≤ x * 2000 ∧ x * 2000 < k + 1 := by
  unfold naarBenedenOpVijfhonderdste
  rw [div_left_inj₀ (by norm_num : (2000 : ℚ) ≠ 0), Int.cast_inj, Int.floor_eq_iff]

/-- `naarBenedenOpTienduizend x` is `k · 10.000` exactly when `k ≤ x / 10.000 < k + 1`. -/
lemma naarBenedenOpTienduizend_eq_iff (x : ℚ) (k : ℤ) :
    naarBenedenOpTienduizend x = k * 10000 ↔ (k : ℚ) ≤ x / 10000 ∧ x / 10000 < k + 1 := by
  unfold naarBenedenOpTienduizend
  rw [mul_left_inj' (by norm_num : (10000 : ℚ) ≠ 0), Int.cast_inj, Int.floor_eq_iff]

/-! ## The 2026 factors -/

/-- The factor that indexes most 2026 amounts, 1,015312, is the inflation correction 1,029 minus two
statutory cuts, which leaves 52,8% of the inflation correction.

Belastingplan 2026 art. XLI lid 1 cuts 1,029 to 1,027782 and the btw law art. II lid 1 to 1,01653.
The memorie van toelichting of Belastingplan 2026 says the same («voor 52,8% wordt toegepast»). -/
theorem indexatiefactor2026_samenloop :
    indexatiefactor2026 = tabelcorrectiefactor2026
        - (tabelcorrectiefactor2026 - factorBelastingplan2026)
        - (tabelcorrectiefactor2026 - factorBtwCultuur2026) ∧
      indexatiefactor2026 - 1 = 52.8 / 100 * (tabelcorrectiefactor2026 - 1) := by
  decide +kernel

/-- The factor for the end of the first bracket, 1,011484, comes out the same whichever way the two
cuts are combined.

Either both cuts (Belastingplan 2026 art. XLI lid 2 and the btw law art. II lid 2) are taken off
1 + 75% × (1,029 − 1) (art. 10.1 lid 2), or that formula is applied to the combined factor
1,015312. -/
theorem indexatiefactorEersteSchijf2026_samenloop :
    let basis := 1 + 75 / 100 * (tabelcorrectiefactor2026 - 1)
    indexatiefactorEersteSchijf2026 = basis - (basis - factorEersteSchijfBelastingplan2026)
        - (basis - factorEersteSchijfBtwCultuur2026) ∧
      indexatiefactorEersteSchijf2026 = 1 + 75 / 100 * (indexatiefactor2026 - 1) := by
  decide +kernel

/-! ## Art. 10.2a: the correction percentage of art. 2.10 lid 2 -/

/-- The 2026 correction percentage for deductions, 11,94%, is the top rate minus the second rate,
49,50% − 37,56%, also for people born before 1946.

Art. 10.2a: «Dit percentage wordt gesteld op het verschil tussen de in de laatste kolom van de in
artikel 2.10, eerste lid, opgenomen tabel als derde en tweede vermelde percentages.» The
percentage of art. 2.10a lid 2 is tied to the art. 2.10 table too. -/
theorem tariefsaanpassing_2026 :
    Box1.tarief2026.percentageTariefsaanpassing
        = Box1.tarief2026.percentageDerdeSchijf - Box1.tarief2026.percentageTweedeSchijf ∧
      Box1.tarief2026Voor1946.percentageTariefsaanpassing
        = Box1.tarief2026.percentageDerdeSchijf - Box1.tarief2026.percentageTweedeSchijf := by
  decide +kernel

/-- The 2025 correction percentage, 12,02%, follows the same way: 49,50% − 37,48%. Art. 10.2a. -/
theorem tariefsaanpassing_2025 :
    Box1.tarief2025.percentageTariefsaanpassing
        = Box1.tarief2025.percentageDerdeSchijf - Box1.tarief2025.percentageTweedeSchijf ∧
      Box1.tarief2025Voor1946.percentageTariefsaanpassing
        = Box1.tarief2025.percentageDerdeSchijf - Box1.tarief2025.percentageTweedeSchijf := by
  decide +kernel

/-! ## The tables of art. 2.10 and 2.10a from 2025 to 2026 -/

/-- From 2025 to 2026 the first rate fell by 0,07 point and the second rose by 0,08 point, while the
top rate stayed 49,50%.

In both tables, so the correction percentage of art. 2.10 lid 2 fell by 0,08 point. Belastingplan
2026 art. I onderdeel A (Stb. 2025, 444): «2. In de laatste kolom wordt: a. het als eerste vermelde
percentage verlaagd met 0,07%-punt; b. het als tweede vermelde percentage verhoogd met
0,08%-punt.» The change that Belastingplan 2025 art. II had scheduled for 2026 never applied:
Stb. 2025, 444 repealed it. -/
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

/-- The end of the first bracket went from € 38.441 to € 38.883: the old amount times 1,011484,
rounded up to whole euros.

Art. 10.1 lid 2, quoted at `indexatiefactorEersteSchijf2026`. The factor 1,01148 printed in the
toelichting gives the same (38.882,46 and 38.882,30 before rounding). The rounding up is an
observation on the printed figures. -/
theorem grensEersteSchijf_2026 :
    (⌈Box1.tarief2025.grensEersteSchijf * indexatiefactorEersteSchijf2026⌉ : ℚ)
        = Box1.tarief2026.grensEersteSchijf ∧
      (⌈Box1.tarief2025.grensEersteSchijf * 1.01148⌉ : ℚ) = Box1.tarief2026.grensEersteSchijf := by
  decide +kernel

/-- For people born before 1946 the end of the first bracket went from € 40.502 to € 41.123, with
the general factor 1,015312 and not the first-bracket factor.

The product is 41.122,17, rounded up. Art. 10.1 lid 2 covers only the art. 2.10 table, so lid 1
applies to art. 2.10a. The toelichting of Stcrt. 2025, 40487 names 1,01148 for this table, which
gives € 40.967, so that sentence does not fit the printed figure. -/
theorem grensEersteSchijfVoor1946_2026 :
    (⌈Box1.tarief2025Voor1946.grensEersteSchijf * indexatiefactor2026⌉ : ℚ)
        = Box1.tarief2026Voor1946.grensEersteSchijf ∧
      (⌈Box1.tarief2025Voor1946.grensEersteSchijf * 1.01148⌉ : ℚ) = 40967 := by
  decide +kernel

/-- The start of the top bracket went from € 76.817 to € 78.426: indexed and rounded up, then raised
by € 432.

The product with 1,015312 is 77.993,22, rounded up to 77.994; both tables share the amount in both
years. Belastingplan 2026 art. I onderdeel A: «1. Het in de eerste en tweede kolom laatstvermelde
bedrag wordt verhoogd met € 432.»; art. L lid 1 a: that change applies «nadat artikel 10.1 van de
Wet inkomstenbelasting 2001 bij het begin van het kalenderjaar 2026 is toegepast». -/
theorem grensTweedeSchijf_2026 :
    (⌈Box1.tarief2025.grensTweedeSchijf * indexatiefactor2026⌉ : ℚ) + 432
        = Box1.tarief2026.grensTweedeSchijf ∧
      Box1.tarief2026Voor1946.grensTweedeSchijf = Box1.tarief2026.grensTweedeSchijf ∧
      Box1.tarief2025Voor1946.grensTweedeSchijf = Box1.tarief2025.grensTweedeSchijf := by
  decide +kernel

/-- Each printed 2026 kolom III amount is the tax at the start of its row rounded down to whole
euros, which is why the tax drops a little at each boundary.

3.149 of 3.149,523 and 18.001 of 18.001,3508 (art. 2.10); 3.330 of 3.330,963 and 17.341 of
17.341,0068 (art. 2.10a). Belastingplan 2026 art. XLVI: kolom III is changed «in de bedragen die na
toepassing van die bepalingen voortvloeien uit de bij het begin van het kalenderjaar 2026 in de
kolommen I en II van die tabellen vermelde bedragen en de in kolom IV van die tabel vermelde
percentages.» No rounding is named; the rounding down is an observation. -/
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

/-- The 2025 tables were built the same way, with kolom III rounded down to whole euros.

3.140 of 3.140,6297 and 17.523 of 17.523,3248 (art. 2.10); 3.309 of 3.309,0134 and 16.919 of
16.919,862 (art. 2.10a). Belastingplan 2025 art. LIX (Stb. 2024, 434): «worden de bedragen in kolom
III van de tabellen in de artikelen 2.10, eerste lid, en 2.10a, eerste lid, van de Wet
inkomstenbelasting 2001, [...] bij ministeriële regeling gewijzigd in de bedragen die na toepassing
van die artikelen voortvloeien uit de aan het begin van de betreffende kalenderjaren in de kolommen
I en II van die tabellen vermelde bedragen en de in kolom IV van die tabellen vermelde
percentages.» Here too the rounding down is an observation. -/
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

/-- Every indexed 2026 credit amount is the 2025 amount times 1,015312, rounded to whole euros in
the taxpayer's favour.

Up for the amounts (3.068 → 3.114,98 → 3.115, 980 → 995,006 → 996), down for the IACK threshold
(6.145 → 6.239,09 → 6.239). Art. 10.1 lid 1 lists «8.11, tweede lid, eerste volzin, onderdeel a,
8.14a, 8.16a, 8.17, 8.18», «het in artikel 8.10, tweede lid, eerstvermelde bedrag» and the second
amounts of 8.11 lid 2 b and c: «Deze bedragen worden berekend door de te vervangen bedragen te
vermenigvuldigen met de tabelcorrectiefactor en vervolgens de nodig geachte afronding aan te
brengen.» The regulation started from unpublished 2025 amounts with two decimals
(Stcrt. 2025, 40487), so this is a consistency check; the rounding direction is an observation. -/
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

/-- The credit percentages that hoofdstuk 10 does not replace stayed the same from 2025 to 2026.

6,51% of art. 8.11 lid 2 d (art. 10.7 lid 1 lists only the percentages of onderdelen a, b and c),
11,45% of art. 8.14a, 15% of art. 8.17 and 0,1% of art. 8.19 (art. 10.1 lists amounts only). -/
theorem heffingskortingen_vaste_percentages :
    Heffingskortingen.p2026.akAfbouwpercentage = Heffingskortingen.p2025.akAfbouwpercentage ∧
      Heffingskortingen.p2026.iackPercentage = Heffingskortingen.p2025.iackPercentage ∧
      Heffingskortingen.p2026.oukAfbouwpercentage = Heffingskortingen.p2025.oukAfbouwpercentage ∧
      Heffingskortingen.p2026.groenPercentage = Heffingskortingen.p2025.groenPercentage := by
  decide +kernel

/-! ## Art. 10.6b and 10.7: the credit percentages and the minimum-wage amounts -/

/-- The 2026 phase-out percentage of the algemene heffingskorting, 6,398%, is set so that the credit
would reach nil at the start of the top bracket, then rounded to three decimals.

€ 3.115 / (€ 78.426 − € 29.736) = 6,39762%, rounded half up. Art. 10.6b lid 2: «Het percentage in
artikel 8.10, tweede lid, wordt berekend door na toepassing van het derde lid het in artikel 8.10,
tweede lid, eerstvermelde bedrag te delen door het verschil tussen het in de tabel van artikel
2.10, eerste lid, in de tweede kolom als laatste vermelde bedrag en het in artikel 8.10, tweede
lid, laatstvermelde bedrag. Dit berekende percentage wordt rekenkundig afgerond op drie
decimalen.» -/
theorem ahk_afbouwpercentage_2026 :
    Heffingskortingen.p2026.ahkAfbouwpercentage
      = rekenkundigOpDrieDecimalen (Heffingskortingen.p2026.ahkBedrag
          / (Box1.tarief2026.grensTweedeSchijf - Heffingskortingen.p2026.ahkAfbouwgrens)) := by
  decide +kernel

/-- The 2025 phase-out percentage, 6,337%, follows the same way: 3.068 / (76.817 − 28.406) =
6,33740%. Art. 10.6b lid 2. -/
theorem ahk_afbouwpercentage_2025 :
    Heffingskortingen.p2025.ahkAfbouwpercentage
      = rekenkundigOpDrieDecimalen (Heffingskortingen.p2025.ahkBedrag
          / (Box1.tarief2025.grensTweedeSchijf - Heffingskortingen.p2025.ahkAfbouwgrens)) := by
  decide +kernel

/-- The 2026 arbeidskorting percentages are the slopes that join the printed maxima at the printed
thresholds, rounded half up to three decimals.

996 / 11.965 = 8,32428%, 4.304 / 13.880 = 31,00865% and 385 / 19.747 = 1,94966%. Art. 10.7 lid 2:
the a-percentage is the a-amount «te delen door het volgens het vierde lid berekende bedrag» (the
first threshold of b). Lid 3 and 5: the b- and c-percentages divide the difference of two maxima
by the difference of two thresholds (lid 4, 6 and 7). Lid 8: «rekenkundig afgerond op drie
decimalen». The law uses the unrounded minimum-wage amounts, so this is a consistency check. -/
theorem arbeidskorting_percentages_2026 :
    let p := Heffingskortingen.p2026
    p.akPercentageA = rekenkundigOpDrieDecimalen (p.akMaximumA / p.akGrensB) ∧
      p.akPercentageB
        = rekenkundigOpDrieDecimalen ((p.akMaximumB - p.akMaximumA) / (p.akGrensC - p.akGrensB)) ∧
      p.akPercentageC = rekenkundigOpDrieDecimalen
        ((p.akMaximumC - p.akMaximumB) / (p.akAfbouwgrens - p.akGrensC)) := by
  decide +kernel

/-- The 2025 arbeidskorting percentages follow the same way.

980 / 12.169 → 8,053%; 4.240 / 14.119 → 30,030%; 379 / 16.783 → 2,258% (art. 10.7 lid 2, 3, 5 and
8, text of 2025). -/
theorem arbeidskorting_percentages_2025 :
    let p := Heffingskortingen.p2025
    p.akPercentageA = rekenkundigOpDrieDecimalen (p.akMaximumA / p.akGrensB) ∧
      p.akPercentageB
        = rekenkundigOpDrieDecimalen ((p.akMaximumB - p.akMaximumA) / (p.akGrensC - p.akGrensB)) ∧
      p.akPercentageC = rekenkundigOpDrieDecimalen
        ((p.akMaximumC - p.akMaximumB) / (p.akAfbouwgrens - p.akGrensC)) := by
  decide +kernel

/-- Four 2026 credit thresholds follow from twelve times the minimum wage of 1 January 2026,
€ 2.294,40, rounded to whole euros in the taxpayer's favour.

Up: 29.735,42 → 29.736 and 45.591,96 → 45.592; down: 11.965,75 → 11.965 and 25.845,04 → 25.845.
Art. 10.6b lid 3: «[...] wordt gesteld op 108% van het twaalfvoud van het in artikel 8, eerste lid,
onderdeel b, van de Wet minimumloon en minimumvakantiebijslag bedoelde bedrag.» Art. 10.7 lid 4:
«43,46% van het twaalfvoud [...]»; lid 6: «93,87% van het twaalfvoud [...]»; lid 7: «93,87% van
239,57% van het twaalfvoud [...], verminderd met € 16.325.» No rounding is named; the direction is
an observation. The minimum wage of 1 July 2025 (€ 2.245,80) would give € 29.106 for the first. -/
theorem minimumloonbedragen_2026 :
    let m := 12 * Toeslagen.Awir.minimumloonPerMaandJanuari2026
    (⌈108 / 100 * m⌉ : ℚ) = Heffingskortingen.p2026.ahkAfbouwgrens ∧
      (⌊4346 / 10000 * m⌋ : ℚ) = Heffingskortingen.p2026.akGrensB ∧
      (⌊9387 / 10000 * m⌋ : ℚ) = Heffingskortingen.p2026.akGrensC ∧
      (⌈9387 / 10000 * (23957 / 10000 * m) - 16325⌉ : ℚ)
        = Heffingskortingen.p2026.akAfbouwgrens := by
  decide +kernel

/-- The same four thresholds for 2025 follow from twelve times € 2.191,80 with the 2025 figures of
hoofdstuk 10.

108%, 46,27%, 99,95%, 225% and € 16.079 give 28.405,73, 12.169,75, 26.288,45 and 43.070,01,
rounded to the printed 28.406, 12.169, 26.288 and 43.071 (art. 10.6b lid 3; 10.7 lid 4, 6, 7). -/
theorem minimumloonbedragen_2025 :
    let m := 12 * minimumloonPerMaand2025
    (⌈108 / 100 * m⌉ : ℚ) = Heffingskortingen.p2025.ahkAfbouwgrens ∧
      (⌊4627 / 10000 * m⌋ : ℚ) = Heffingskortingen.p2025.akGrensB ∧
      (⌊9995 / 10000 * m⌋ : ℚ) = Heffingskortingen.p2025.akGrensC ∧
      (⌈9995 / 10000 * (225 / 100 * m) - 16079⌉ : ℚ)
        = Heffingskortingen.p2025.akAfbouwgrens := by
  decide +kernel

/-- The fixed amount that the top arbeidskorting threshold subtracts went from € 16.079 to
€ 16.325: times 1,015312, rounded down, which also favours the taxpayer.

The product is 16.325,20. Art. 10.1 lid 1 lists the amounts «vermeld» in art. 10.7. Stcrt. 2025,
40487, art. I, onderdeel AH: «In artikel 10.7, zevende lid, wordt ‘€ 16.079’ vervangen door
‘€ 16.325’.» The direction of the rounding is an observation. -/
theorem aftrekbedrag_10_7_lid7_2026 :
    (⌊(16079 : ℚ) * indexatiefactor2026⌋ : ℚ) = 16325 := by
  decide +kernel

/-- The printed b-percentage of the arbeidskorting fits only the thresholds rounded to whole euros,
not the unrounded minimum-wage amounts.

With the unrounded amounts in the denominator and the printed maxima in the numerator, art. 10.7
lid 3 would give 31,010% for 2026 and 30,031% for 2025, not the printed 31,009% and 30,030%. For
lid 2 and 5 and art. 10.6b lid 2 both ways give the printed percentage. -/
theorem arbeidskorting_percentageB_ongerond :
    let m := 12 * Toeslagen.Awir.minimumloonPerMaandJanuari2026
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

/-- The heffingvrij vermogen went from € 57.684 to € 59.357: times the full inflation correction
1,029 (59.356,836), rounded up.

Art. 5.5 is exempt from both 2026 cuts: Belastingplan 2026 art. XLI lid 3 and the btw law art. II
lid 3 (as amended by Stb. 2025, 444): «Het eerste lid is niet van toepassing op de bedragen,
genoemd in de artikelen 4.17a, achtste lid, onderdeel c, 5.5, [...]». -/
theorem heffingvrijVermogen_2026 :
    (⌈Box3.p2025.heffingvrijVermogen * tabelcorrectiefactor2026⌉ : ℚ)
      = Box3.p2026Wettekst.heffingvrijVermogen := by
  decide +kernel

/-- The box 3 debt threshold stayed € 3.800 (€ 7.600 for partners): indexed it is € 3.858,19, which
a rounding down to a multiple of € 100 brings back to € 3.800.

Art. 5.3 lid 3 f. The toelichting of Stcrt. 2025, 40487 says only «Door de toegepaste
afrondingsregel leidt de inflatiecorrectie [...] niet tot een aanpassing van de bedragen in de
artikelen [...] 5.3, derde lid, onderdeel f»; the € 100 step is a reading. The partners' amount is
twice the single one in both years; on its own the € 100 step would give 7.716,37 → € 7.700. -/
theorem schuldendrempel_2026 :
    Box3.p2026Wettekst.schuldendrempel = Box3.p2025.schuldendrempel ∧
      Box3.p2025.schuldendrempel ≤ Box3.p2025.schuldendrempel * indexatiefactor2026 ∧
      Box3.p2025.schuldendrempel * indexatiefactor2026 < Box3.p2025.schuldendrempel + 100 ∧
      Box3.p2026Wettekst.schuldendrempelPartners = 2 * Box3.p2026Wettekst.schuldendrempel ∧
      Box3.p2025.schuldendrempelPartners = 2 * Box3.p2025.schuldendrempel := by
  decide +kernel

/-- The box 3 percentages in the statute text have at most two decimals, and the box 3 rate is 36%
in both years.

Art. 10.6ter lid 8 orders two decimals («rekenkundig afgerond op twee decimalen»). Hoofdstuk 10
does not index the rate of art. 2.13. -/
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

/-- The box 3 exemption amounts rose with the factor 1,015312, rounded up to whole euros.

€ 8.769 → € 8.904 (8.903,27) for death-cover insurance (art. 5.10 a), € 661 → € 672 (671,12) for
cash (art. 5.10 d) and € 26.312 → € 26.715 (26.714,89) for green investments (art. 5.13). The
partners' amounts are twice the single ones in both years; 1.322 × 1,015312 rounded up would be
1.343, not the printed € 1.344. The € 123.428 of art. 5.32a is not in the list of art. 10.1 and did
not change. The rounding and the doubling are observations. -/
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
tabelcorrectiefactor [...]»; the 2026 factor is 1,015312 (Belastingplan 2026 art. XLI lid 1); art.
10.5 lid 1 rounds down to € 10.000. -/
theorem forfaitgrens_2026 :
    naarBenedenOpTienduizend (EigenWoning.p2025.forfaitGrens5 * indexatiefactor2026)
      = EigenWoning.p2026.forfaitGrens5 := by
  decide +kernel

/-- Every unrounded 2025 threshold from € 1.330.000 up to just under € 1.339.490 gives the printed
€ 1.350.000 for 2026.

The law starts from the unrounded 2025 threshold (art. 10.5 lid 1, third sentence); € 1.339.490 is
where the product with 1,015312 reaches € 1.360.000 (art. 10.3 lid 2, 10.5 lid 1). -/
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

/-- The unrounded 2025 threshold matters: € 1.339.500, which the 2025 text also prints as
€ 1.330.000, would give € 1.360.000 for 2026. Art. 10.3 lid 2, 10.5 lid 1. -/
theorem forfaitgrens_2026_ongerond_hoger :
    naarBenedenOpTienduizend 1339500 = EigenWoning.p2025.forfaitGrens5 ∧
      naarBenedenOpTienduizend (1339500 * indexatiefactor2026) = 1360000 := by
  decide +kernel

/-- The forfait table and the rule for temporary absence use the same threshold in both years.

Art. 10.3 lid 2 indexes the amounts of art. 3.112 lid 1 and lid 5 from the same base with the same
factor. -/
theorem uitzendingsgrens_gelijk :
    EigenWoning.p2026.uitzendingGrens = EigenWoning.p2026.forfaitGrens5 ∧
      EigenWoning.p2025.uitzendingGrens = EigenWoning.p2025.forfaitGrens5 := by
  decide +kernel

/-- The fixed forfait amounts are the threshold times the percentage, so the forfait has no jump at
the threshold: € 4.725 = 0,35% and € 7.425 = 0,55% of € 1.350.000 in 2026; € 4.655 and € 7.315 of
€ 1.330.000 in 2025.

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

/-- If lid 6 and 7 start from the unrounded fourth percentage `q`, the printed 0,10%, 0,20%, 0,25%
and 0,55% still follow for every `q` from 0,35% up to (not including) 0,36%. Art. 10.3 lid 6 and
7, 10.5 lid 1. -/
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

/-- If lid 7 starts from an unrounded fourth percentage `q`, it gives the printed 0,55% exactly when
`q` is at least 0,33% and below 0,36%. Art. 10.3 lid 7, 10.5 lid 1. -/
theorem forfait_lid7_unrounded_iff (q : ℚ) :
    naarBenedenOpVijfhonderdste (10 / 6 * q) = EigenWoning.p2026.uitzendingPct ↔
      pct 0.33 ≤ q ∧ q < pct 0.36 := by
  have e : EigenWoning.p2026.uitzendingPct = ((11 : ℤ) : ℚ) / 2000 := by
    norm_num [EigenWoning.p2026, pct]
  rw [e, naarBenedenOpVijfhonderdste_eq_iff]
  norm_num [pct]
  constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith

/-- From an unrounded fourth percentage of 0,36% or more (below 0,39%), lid 7 would give 0,60% for
temporary absence, not the printed 0,55%. Art. 10.3 lid 7, 10.5 lid 1. -/
theorem forfait_lid7_unrounded_fails (q : ℚ) (h0 : pct 0.36 ≤ q) (h1 : q < pct 0.39) :
    naarBenedenOpVijfhonderdste (10 / 6 * q) = pct 0.60 := by
  norm_num [pct] at h0 h1
  rw [show pct 0.60 = ((12 : ℤ) : ℚ) / 2000 by norm_num [pct],
    naarBenedenOpVijfhonderdste_eq_iff]
  push_cast
  constructor <;> linarith

/-- The printed 2026 fourth percentage, 0,35%, does not follow from the printed 2025 one: the rule
gives 0,30%.

0,35% × ih × iw = 0,3319% rounds down to 0,30% (art. 10.3 lid 3 to 5, 10.5 lid 1). The law starts
from the unrounded 2025 percentage (art. 10.5 lid 1, third sentence), which is not published. -/
theorem forfait_pct4_from_printed_2025 :
    naarBenedenOpVijfhonderdste
        (EigenWoning.p2025.forfaitPct4 * factorWoninghuren2026 * factorWoningwaarden2026)
      = pct 0.30 ∧
    naarBenedenOpVijfhonderdste
        (EigenWoning.p2025.forfaitPct4 * factorWoninghuren2026 * factorWoningwaarden2026)
      ≠ EigenWoning.p2026.forfaitPct4 := by
  decide +kernel

/-- The printed 2026 fourth percentage 0,35% needs an unrounded 2025 percentage of at least about
0,3691%.

For every unrounded 2025 percentage `q` below 0,40% (the 2025 text prints 0,35%, so `q` was at
least 0,35% and below 0,40%), art. 10.3 lid 3 gives 0,35% exactly when `q` is at least
0,35% / (ih · iw) (art. 10.3 lid 3 to 5, 10.5 lid 1). -/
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

/-- The printed 2025 absence percentage 0,55% fits only the rounded fourth percentage 0,35%, not the
unrounded one that the 2026 figure needs.

Take any unrounded 2025 fourth percentage `q` below 0,40%. If art. 10.3 lid 3 turns it into the
printed 2026 percentage 0,35% (starting from the unrounded figure, as art. 10.5 lid 1 orders), then
10/6 times that same `q` does not round down to the 0,55% printed for 2025. `forfait_lid6_7` shows
that the rounded 0,35% does give it (art. 10.3 lid 3 and 7, 10.5 lid 1). -/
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

/-- Reading «vijfhonderdste» as 1/500 of a percent would leave 0,4 × 0,35% = 0,14%, not the printed
0,10%, so `naarBenedenOpVijfhonderdste` reads it as 0,05 percentage point. Art. 10.3 lid 6, 10.5
lid 1. -/
theorem vijfhonderdste_reading :
    (⌊4 / 10 * EigenWoning.p2026.forfaitPct4 * 50000⌋ : ℚ) / 50000 = pct 0.14 ∧
      pct 0.14 ≠ EigenWoning.p2026.forfaitPct1 := by
  decide +kernel

/-- The own-home figures that hoofdstuk 10 does not index are the same in 2025 and 2026.

The four lower bounds of the forfait table (art. 10.3 lid 1 names only the last amounts of the
first two columns), the 2,35% above the threshold in lid 1 and lid 5 (not among «de eerste vier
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

/-- The printed 2026 Hillen percentage, 71,867%, is 1/3000 of a point higher than the rule gives.

76 2/3% minus 4,8 points is 71 13/15% = 71,8666…%. Art. 10.6bis: «Dit percentage wordt berekend
door het te vervangen percentage te verlagen met 4,8%-punt.» The article orders no rounding. The
printed figure (Stcrt. 2025, 40487) is law as printed; the model uses it. -/
theorem hillen_2026_not_exact :
    EigenWoning.p2026.hillenPct ≠ EigenWoning.p2025.hillenPct - pct 4.8 ∧
      EigenWoning.p2026.hillenPct - (EigenWoning.p2025.hillenPct - pct 4.8) = 1 / 300000 := by
  decide +kernel

/-- The printed 71,867% is 71,8666…% rounded half up to three decimals, a rounding the Hillen rule
does not order.

The rounding is the one art. 10.6b lid 2 and 10.7 lid 8 order for the credit percentages; art.
10.6bis has none. The schedule of `EigenWoning.hillenpercentage` starts from the printed figure. -/
theorem hillen_2026_rounded :
    EigenWoning.p2026.hillenPct
        = rekenkundigOpDrieDecimalen (EigenWoning.p2025.hillenPct - pct 4.8) ∧
      EigenWoning.hillenpercentage 0 = EigenWoning.p2026.hillenPct := by
  decide +kernel

/-! ## 2027: the factors -/

/-- The tabelcorrectiefactor of art. 10.2 for 2027: «De tabelcorrectiefactor die per 1 januari 2027
uit artikel 10.2 Wet IB 2001 volgt, bedraagt 1,0260.» (Stcrt. 2026, 43889, toelichting). The Awir,
the zorgtoeslag and the kindgebonden budget use it in full. -/
@[artikel "Wet IB 2001" "10.2 (Stcrt. 2026, 43889, toelichting)"]
def tabelcorrectiefactor2027 : ℚ := 1.026

/-- The factor for most 2027 amounts. Belastingplan 2027 art. LI lid 1: «Bij de toepassing van de
artikelen 10.1, eerste lid, 10.3, tweede lid, en 10bis.12 van de Wet inkomstenbelasting 2001 bij het
begin van het kalenderjaar 2027 worden de betreffende bedragen niet vermenigvuldigd met de
tabelcorrectiefactor, bedoeld in artikel 10.2 van die wet, maar met 1,015548.»

Art. LIII says the same of the yearly cuts of the IACK. Only art. 4.17a lid 8 c, 9.4 lid 1 c and
9.4a lid 1 a keep 1,0260 (art. LI lid 3); the model has none of them. -/
@[artikel "Belastingplan 2027" "LI lid 1 en LIII (Stb. 2026, 484)"]
def indexatiefactor2027 : ℚ := 1.015548

/-- The 2027 factor for the end of the first bracket of art. 2.10 (art. 10.1 lid 2). Belastingplan
2027 art. LI lid 2: «[...] wordt het betreffende bedrag niet vermenigvuldigd met de uitkomst van de
daarin opgenomen formule, maar met 1,011661.» -/
@[artikel "Belastingplan 2027" "LI lid 2 (Stb. 2026, 484); Wet IB 2001 10.1 lid 2"]
def indexatiefactorEersteSchijf2027 : ℚ := 1.011661

/-- The rent index factor for 2027: «De factor ih bedraagt 106,91/102,38» (Stcrt. 2026, 43889,
toelichting). -/
@[artikel "Wet IB 2001" "10.3 lid 4, 10.5 lid 2, 10.6 lid 1 (Stcrt. 2026, 43889, toelichting)"]
def factorWoninghuren2027 : ℚ := 106.91 / 102.38

/-- The home value factor for 2027: «De factor iw bedraagt daarmee 100/106,5.» (Stcrt. 2026, 43889,
toelichting). -/
@[artikel "Wet IB 2001" "10.3 lid 5 (Stcrt. 2026, 43889, toelichting)"]
def factorWoningwaarden2027 : ℚ := 100 / 106.5

/-- The 2027 factor for the highest rent of the huurtoeslag, a tabelcorrectiefactor with its own
price index: «de verhouding van de gemiddelde consumentenprijsindex over juli 2025 tot en met juni
2026 ten opzichte van de gemiddelde consumentenprijsindex over juli 2024 tot en met juni 2025,
zijnde 1,0287» (Stcrt. 2026, 39507, toelichting). -/
@[artikel "Wet op de huurtoeslag" "27 lid 1 (Stcrt. 2026, 39507, toelichting)"]
def factorHuurgrens2027 : ℚ := 1.0287

/-- The 2027 factor for the other rents of the huurtoeslag, the expected rise of rents: «gewijzigd
met het percentage van de huurprijsontwikkeling, zoals die naar redelijke verwachting in het tijdvak
dat loopt van 1 juli 2026 tot 1 juli 2027 zal plaatsvinden, zijnde 3,8» (Stcrt. 2026, 39507,
toelichting). -/
@[artikel "Wet op de huurtoeslag" "27 lid 3 (Stcrt. 2026, 39507, toelichting)"]
def factorHuurprijzen2027 : ℚ := 1 + pct 3.8

/-- In 2027 most tax amounts rise by 1,5548%, which is 59,8% of the inflation of 2,6%; the first
bracket rises by three quarters of that, 1,1661%.

The law prints only the outcomes (Belastingplan 2027 art. LI). The formulas are in the third nota
van wijziging (Kamerstukken II, 37 022, nr. 29): «1 + (59,8% x (tabelcorrectiefactor – 1))» and
«1 + (59,8% x (75% x (tabelcorrectiefactor – 1)))». Both are exact, without rounding. -/
theorem indexatiefactoren_2027 :
    indexatiefactor2027 = 1 + pct 59.8 * (tabelcorrectiefactor2027 - 1) ∧
      indexatiefactorEersteSchijf2027
        = 1 + pct 59.8 * (pct 75 * (tabelcorrectiefactor2027 - 1)) := by
  decide +kernel

/-! ## 2027: box 1 rates -/

/-- From 2026 to 2027 the first rate rose by 0,09 point to 8,19% and the second by 0,46 point to
38,02%, while the top rate stayed 49,50%.

The same in both tables, which Belastingplan 2027 art. I onderdelen A and B prints whole. The
correction percentage of art. 2.10 lid 2, which keeps a deduction in the top bracket at the second
rate, is the top rate minus the second rate (art. 10.2a), so it was «verlaagd met 0,46%-punt en
gesteld op 11,48%» (Stcrt. 2026, 43889, toelichting). -/
theorem tarief_percentages_2026_2027 :
    ∀ t ∈ [(Box1.tarief2026, Box1.tarief2027),
        (Box1.tarief2026Voor1946, Box1.tarief2027Voor1946)],
      t.2.percentageEersteSchijf = t.1.percentageEersteSchijf + pct 0.09 ∧
        t.2.percentageTweedeSchijf = t.1.percentageTweedeSchijf + pct 0.46 ∧
        t.2.percentageDerdeSchijf = t.1.percentageDerdeSchijf ∧
        t.2.percentageTariefsaanpassing
          = Box1.tarief2027.percentageDerdeSchijf - Box1.tarief2027.percentageTweedeSchijf ∧
        t.2.percentageTariefsaanpassing = t.1.percentageTariefsaanpassing - pct 0.46 := by
  decide +kernel

/-- The 2027 brackets are the 2026 ones indexed and rounded up: € 39.337 with 1,011661, € 41.763
for people born before 1946 with 1,015548, and € 80.819 with 1,015548 plus a step of € 1.173.

Before rounding: 39.336,41, 41.762,38 and 79.645,37. The act prints the tables with the indexation
in them (Belastingplan 2027 art. I and XLVIII) and explains no step. The € 1.173 is a
reconstruction: the € 1.143 that Belastingplan 2025 art. III onderdeel A had for 2027 (Stcrt. 2025,
40487, art. IX), times 1,0260 and rounded up. The same step gives the € 80.578 of an earlier version
of the bill, when the factor was 1,01248 (Kamerstukken II, 37 022, nr. 22). -/
theorem schijfgrenzen_2027 :
    let stap : ℚ := ⌈1143 * tabelcorrectiefactor2027⌉
    (⌈Box1.tarief2026.grensEersteSchijf * indexatiefactorEersteSchijf2027⌉ : ℚ)
        = Box1.tarief2027.grensEersteSchijf ∧
      (⌈Box1.tarief2026Voor1946.grensEersteSchijf * indexatiefactor2027⌉ : ℚ)
        = Box1.tarief2027Voor1946.grensEersteSchijf ∧
      stap = 1173 ∧
      (⌈Box1.tarief2026.grensTweedeSchijf * indexatiefactor2027⌉ : ℚ) + stap
        = Box1.tarief2027.grensTweedeSchijf ∧
      Box1.tarief2027Voor1946.grensTweedeSchijf = Box1.tarief2027.grensTweedeSchijf ∧
      (⌈Box1.tarief2026.grensTweedeSchijf * 1.01248⌉ : ℚ) + stap = 80578 := by
  decide +kernel

/-- Each 2027 kolom III amount, in box 1 and in box 2, is the tax at the start of its row rounded
down to whole euros, so the tax still drops a little at each boundary.

3.221 of 3.221,7003 and 18.992 of 18.992,4564 (art. 2.10); 3.420 of 3.420,3897 and 18.269 of
18.269,0912 (art. 2.10a); 16.178 of 16.178,105 (art. 2.12). The top row starts from the rounded
second row: with the exact 3.221,7003 it would be € 18.993. The rounding is an observation. -/
theorem kolomIII_2027 :
    (∀ t ∈ [Box1.tarief2027, Box1.tarief2027Voor1946],
      (⌊t.percentageEersteSchijf * t.grensEersteSchijf⌋ : ℚ) = t.bedragTweedeSchijf ∧
        (⌊t.bedragTweedeSchijf
            + t.percentageTweedeSchijf * (t.grensTweedeSchijf - t.grensEersteSchijf)⌋ : ℚ)
          = t.bedragDerdeSchijf) ∧
      (⌊Box2.p2027.percentageEersteSchijf * Box2.p2027.grensEersteSchijf⌋ : ℚ)
        = Box2.p2027.bedragTweedeSchijf ∧
      (let t := Box1.tarief2027
       (⌊t.percentageEersteSchijf * t.grensEersteSchijf
            + t.percentageTweedeSchijf * (t.grensTweedeSchijf - t.grensEersteSchijf)⌋ : ℚ)
          = t.bedragDerdeSchijf + 1) := by
  decide +kernel

/-! ## 2027: the credits -/

/-- The 2027 credit amounts are those of 2026 times 1,015548, rounded up to whole euros; the three
amounts of the arbeidskorting then get € 17 extra.

For example 3.115 → 3.163,43 → € 3.164, and 5.685 → 5.773,39 → 5.774 + 17 = € 5.791 (art. 10.1
lid 1; Belastingplan 2027 art. LI lid 1). Art. L gives the order for the arbeidskorting: «te
vermenigvuldigen met 1,015548 en vervolgens te verhogen met het in artikel I, onderdeel J, onder 1,
vermelde bedrag». `naar_beneden_2027` and `iack_maximum_2027` have the two amounts of the IACK. -/
theorem heffingskortingen_bedragen_2027 :
    let p := Heffingskortingen.p2026
    let q := Heffingskortingen.p2027
    (∀ b ∈ [(p.ahkBedrag, q.ahkBedrag), (p.jgkBedrag, q.jgkBedrag), (p.oukBedrag, q.oukBedrag),
        (p.oukAfbouwgrens, q.oukAfbouwgrens), (p.aokBedrag, q.aokBedrag)],
      (⌈b.1 * indexatiefactor2027⌉ : ℚ) = b.2) ∧
      ∀ b ∈ [(p.akMaximumA, q.akMaximumA), (p.akMaximumB, q.akMaximumB),
          (p.akMaximumC, q.akMaximumC)],
        (⌈b.1 * indexatiefactor2027⌉ : ℚ) + 17 = b.2 := by
  decide +kernel

/-- The highest IACK of 2027 is € 2.927 in the official explanation and in this model, one euro more
than the two printed amounts give.

The regulation prints € 3.079 (3.032 × 1,015548 = 3.079,14) and a cut of € 153 (151 × 1,015548 =
153,35) (Stcrt. 2026, 43889, art. I onderdeel AC and VIII onderdeel A). That leaves € 2.926, but its
explanation says: «Het maximumkortingsbedrag voor de IACK per 1 januari 2027 bedraagt daarmee (na
afronding) € 2.927.» No source prints the steps. From the printed 2026 amount, 3.079,14 minus 153
and then rounded up also ends at € 2.927. That is one calculation that fits, not the official one:
the law starts from a lower amount with cents, which is not published (`naar_beneden_2027`). -/
theorem iack_maximum_2027 :
    let p := Heffingskortingen.p2026
    let q := Heffingskortingen.p2027
    (⌊p.iackMaximum * indexatiefactor2027⌋ : ℚ) = 3079 ∧
      (⌊(151 : ℚ) * indexatiefactor2027⌋ : ℚ) = 153 ∧
      (3079 : ℚ) - 153 = 2926 ∧ q.iackMaximum = 2926 + 1 ∧
      (⌈p.iackMaximum * indexatiefactor2027 - 153⌉ : ℚ) = q.iackMaximum := by
  decide +kernel

/-- The 2027 credit percentages follow from the printed 2027 amounts, rounded half up to three
decimals.

3.164 / (80.819 − 30.910) = 6,33954% → 6,340% (art. 10.6b lid 2); 1.029 / 12.438 → 8,273%,
4.371 / 14.427 → 30,297% and 391 / 20.919 → 1,869% (art. 10.7 lid 2, 3, 5 and 8). With 108% of the
minimum wage before rounding, € 30.909,60, the first would be 6,339%. -/
theorem heffingskortingen_percentages_2027 :
    let q := Heffingskortingen.p2027
    let top := Box1.tarief2027.grensTweedeSchijf
    q.ahkAfbouwpercentage
        = rekenkundigOpDrieDecimalen (q.ahkBedrag / (top - q.ahkAfbouwgrens)) ∧
      q.akPercentageA = rekenkundigOpDrieDecimalen (q.akMaximumA / q.akGrensB) ∧
      q.akPercentageB
        = rekenkundigOpDrieDecimalen ((q.akMaximumB - q.akMaximumA) / (q.akGrensC - q.akGrensB)) ∧
      q.akPercentageC = rekenkundigOpDrieDecimalen
        ((q.akMaximumC - q.akMaximumB) / (q.akAfbouwgrens - q.akGrensC)) ∧
      rekenkundigOpDrieDecimalen (q.ahkBedrag
          / (top - 108 / 100 * (12 * Toeslagen.Awir.minimumloonPerMaandJanuari2027)))
        = pct 6.339 := by
  decide +kernel

/-- Four 2027 credit thresholds follow from twelve times the minimum wage of 1 January 2027,
€ 2.385,00, with the percentages and the directions of rounding of 2026.

Up: 30.909,60 → 30.910 and 47.783,90 → 47.784; down: 12.438,25 → 12.438 and 26.865,59 → 26.865 (art.
10.6b lid 3; 10.7 lid 4, 6 and 7). The minimum wage rose by 3,9%, so these thresholds rose more than
the 1,5548% of the other amounts. In lid 7 the € 16.325 became € 16.578. -/
theorem minimumloonbedragen_2027 :
    let m := 12 * Toeslagen.Awir.minimumloonPerMaandJanuari2027
    (⌈108 / 100 * m⌉ : ℚ) = Heffingskortingen.p2027.ahkAfbouwgrens ∧
      (⌊4346 / 10000 * m⌋ : ℚ) = Heffingskortingen.p2027.akGrensB ∧
      (⌊9387 / 10000 * m⌋ : ℚ) = Heffingskortingen.p2027.akGrensC ∧
      (⌈9387 / 10000 * (23957 / 10000 * m) - 16578⌉ : ℚ)
        = Heffingskortingen.p2027.akAfbouwgrens := by
  decide +kernel

/-! ## 2027: business, annuities, care costs, own home and box 3 -/

/-- The 2027 amounts for businesses, annuities and care costs are those of 2026 times 1,015548,
rounded up to whole euros.

For example the S&O-aftrek 15.979 → 16.227,44 → € 16.228 (art. 3.77) and the limit for the costs of
home help 39.701 → 40.318,27 → € 40.319 (art. 6.17 lid 3). Art. 10.1 lid 1; Belastingplan 2027 art.
LI lid 1. The other amounts of these articles are in `naar_beneden_2027` and `grote_stappen_2027`.
The rounding is an observation. -/
theorem aftrekposten_bedragen_2027 :
    let w := Winst.p2026
    let w' := Winst.p2027
    let v := Inkomensvoorzieningen.p2026
    let v' := Inkomensvoorzieningen.p2027
    let a := PersoonsgebondenAftrek.p2026
    let a' := PersoonsgebondenAftrek.p2027
    ∀ b ∈ [(w.soAftrek, w'.soAftrek), (w.soAftrekStarter, w'.soAftrekStarter),
        (w.kia.beginAfbouw, w'.kia.beginAfbouw), (w.kia.bovengrens, w'.kia.bovengrens),
        (v.maximumReserveringsruimte, v'.maximumReserveringsruimte),
        (v.maximumStakingA, v'.maximumStakingA), (v.maximumStakingB, v'.maximumStakingB),
        (v.maximumStakingC, v'.maximumStakingC), (v.grensKleineAfkoop, v'.grensKleineAfkoop),
        (v.grensArbeidsongeschikt, v'.grensArbeidsongeschikt),
        (a.gezinshulpGrens1, a'.gezinshulpGrens1), (a.gezinshulpGrens2, a'.gezinshulpGrens2),
        (a.gezinshulpGrens3, a'.gezinshulpGrens3), (a.drempelgrens, a'.drempelgrens),
        (a.drempelgrensPartners, a'.drempelgrensPartners),
        (a.drempelgrensHoog, a'.drempelgrensHoog)],
      (⌈b.1 * indexatiefactor2027⌉ : ℚ) = b.2 := by
  decide +kernel

/-- Six 2027 amounts come out one euro lower than the printed 2026 amount, indexed and rounded up,
would give.

The IACK threshold € 6.336, the IACK maximum before its cut € 3.079, the € 16.578 of art. 10.7 lid
7, the KIA limit € 72.797 and fixed amount € 20.384 (art. 3.41) and the care cost threshold € 168
(art. 6.20). The law starts from the 2026 amounts with cents («op twee decimalen rekenkundig
afgeronde bedragen», Stcrt. 2026, 43889, toelichting), which are not published. A 2026 amount 90
cents lower rounds up to the same printed 2026 amount and gives the printed 2027 one. -/
theorem naar_beneden_2027 :
    let p := Heffingskortingen.p2026
    let q := Heffingskortingen.p2027
    let a := PersoonsgebondenAftrek.p2026
    let a' := PersoonsgebondenAftrek.p2027
    ∀ b ∈ [(p.iackGrens, q.iackGrens), (p.iackMaximum, 3079), (16325, 16578),
        (Winst.kia2026.eindePercentage, Winst.kia2027.eindePercentage),
        (Winst.kia2026.vastBedrag, Winst.kia2027.vastBedrag),
        (a.drempelbedrag, a'.drempelbedrag)],
      (⌈b.1 * indexatiefactor2027⌉ : ℚ) = b.2 + 1 ∧
        (⌊b.1 * indexatiefactor2027⌋ : ℚ) = b.2 ∧
        (⌈b.1 - 0.9⌉ : ℚ) = b.1 ∧ (⌈(b.1 - 0.9) * indexatiefactor2027⌉ : ℚ) = b.2 := by
  decide +kernel

/-- Some amounts move in larger steps: the KIA threshold and the one for selling business goods go
from € 2.900 to € 3.000, the box 3 debt threshold from € 3.800 to € 3.900 (€ 7.800 for partners) and
the maximum for energy investments from € 153 to € 155 million.

2.900 and 3.800 times 1,015548 are 2.945,09 and 3.859,08. Rounded up to a multiple of € 100 they
give the printed amounts; rounded down they would stay as they were, as in 2026
(`schuldendrempel_2026`). The energy maximum, the same per business and per person, is 155.378.844
rounded down to a whole million (art. 3.41, 3.42, 3.47 and 5.3 lid 3 f; art. 10.1). No source names
these steps. -/
theorem grote_stappen_2027 :
    (∀ b ∈ [(Winst.kia2026.ondergrens, Winst.kia2027.ondergrens),
        (Winst.p2026.desinvesteringsdrempel, Winst.p2027.desinvesteringsdrempel),
        (Box3.p2026Wettekst.schuldendrempel, Box3.p2027Wettekst.schuldendrempel)],
      (⌈b.1 * indexatiefactor2027 / 100⌉ : ℚ) * 100 = b.2 ∧
        (⌊b.1 * indexatiefactor2027 / 100⌋ : ℚ) * 100 = b.1) ∧
      Box3.p2027Wettekst.schuldendrempelPartners = 2 * Box3.p2027Wettekst.schuldendrempel ∧
      (⌊Winst.p2026.eiaMaximum * indexatiefactor2027 / 1000000⌋ : ℚ) * 1000000
        = Winst.p2027.eiaMaximum ∧
      Winst.p2027.eiaTotaalMaximum = some Winst.p2027.eiaMaximum := by
  decide +kernel

/-- The tax-free wealth of box 3 went from € 59.357 to € 60.280, and the exemptions for death-cover
insurance and cash to € 9.043 and € 683: times 1,015548, rounded up.

Before rounding: 60.279,88, 9.042,44 and 682,45 (art. 5.5, 5.10 a and d; Belastingplan 2027 art. LI
lid 1). In 2026 art. 5.5 still got the full inflation correction (`heffingvrijVermogen_2026`); with
1,0260 it would now be € 60.901. Amounts for partners are twice the single ones, also the € 336 of
art. 6.20. The € 200 for green investments is set by law (Stb. 2025, 444, art. II). -/
theorem box3_bedragen_2027 :
    let p := Box3.vrijstellingen2026
    let q := Box3.vrijstellingen2027
    (∀ b ∈ [(Box3.p2026Wettekst.heffingvrijVermogen, Box3.p2027Wettekst.heffingvrijVermogen),
        (p.uitvaartverzekering, q.uitvaartverzekering), (p.contantGeld, q.contantGeld)],
      (⌈b.1 * indexatiefactor2027⌉ : ℚ) = b.2) ∧
      (⌈Box3.p2026Wettekst.heffingvrijVermogen * tabelcorrectiefactor2027⌉ : ℚ) = 60901 ∧
      q.contantGeldPartners = 2 * q.contantGeld ∧
      q.groeneBeleggingenPartners = 2 * q.groeneBeleggingen ∧
      PersoonsgebondenAftrek.p2027.drempelbedragPartners
        = 2 * PersoonsgebondenAftrek.p2027.drempelbedrag := by
  decide +kernel

/-- The 2027 own-home figures: above a home value of € 1.370.000 the extra 2,35% starts, room rent
is exempt up to € 6.927, and the Hillen deduction is 67,067%.

1.350.000 × 1,015548 = 1.370.989,80, rounded down to a multiple of € 10.000 (art. 10.3 lid 2, 10.5
lid 1). € 4.795 and € 7.535 are 0,35% and 0,55% of it (art. 10.3 lid 8). 6.633 × 106,91 / 102,38 =
6.926,49, rounded up (art. 10.6). 71,867 − 4,8 = 67,067 (art. 10.6bis). The law starts from the
unrounded 2026 threshold, which is not published (`forfaitgrens_2027_ongerond`). -/
theorem eigen_woning_2027 :
    let p := EigenWoning.p2026
    let q := EigenWoning.p2027
    naarBenedenOpTienduizend (p.forfaitGrens5 * indexatiefactor2027) = q.forfaitGrens5 ∧
      q.uitzendingGrens = q.forfaitGrens5 ∧
      q.forfaitVastBedrag = q.forfaitGrens5 * q.forfaitPct4 ∧
      q.uitzendingVastBedrag = q.uitzendingGrens * q.uitzendingPct ∧
      (⌈p.kamerverhuurGrens * factorWoninghuren2027⌉ : ℚ) = q.kamerverhuurGrens ∧
      q.hillenPct = p.hillenPct - pct 4.8 ∧ q.hillenPct = EigenWoning.hillenpercentage 1 := by
  decide +kernel

/-- Every unrounded 2026 threshold from € 1.350.000 up to about € 1.358.872,25 gives the printed
€ 1.370.000 for 2027.

The law starts from the unrounded 2026 threshold (art. 10.5 lid 1, third sentence). From about
€ 1.358.872,25 the product with 1,015548 reaches € 1.380.000 (art. 10.3 lid 2, 10.5 lid 1). -/
theorem forfaitgrens_2027_ongerond (u : Euro) (h0 : 1350000 ≤ u)
    (h1 : u * indexatiefactor2027 < 1380000) :
    naarBenedenOpTienduizend (u * indexatiefactor2027) = EigenWoning.p2027.forfaitGrens5 := by
  have hf : indexatiefactor2027 = 1.015548 := rfl
  have hp : EigenWoning.p2027.forfaitGrens5 = ((137 : ℤ) : ℚ) * 10000 := by
    norm_num [EigenWoning.p2027]
  rw [hp, naarBenedenOpTienduizend_eq_iff, hf]
  rw [hf] at h1
  push_cast
  constructor <;> linarith

/-- The forfait percentage for most homes stays 0,35% in 2027, but the printed 0,35% of 2026 would
give 0,30%.

Rents rose less than home values, so 0,35% × ih × iw = 0,3432%, rounded down to 0,30% (art. 10.3 lid
3 to 5, 10.5 lid 1). The law starts from the unrounded percentage, which is not published. For every
unrounded 2026 percentage `q` below 0,40% the outcome is 0,35% exactly when `q` is at least
0,35% / (ih · iw), about 0,35696%. -/
theorem forfait_pct4_2027 :
    naarBenedenOpVijfhonderdste
        (EigenWoning.p2026.forfaitPct4 * factorWoninghuren2027 * factorWoningwaarden2027)
      = pct 0.30 ∧
      ∀ q < pct 0.40,
        (naarBenedenOpVijfhonderdste (q * factorWoninghuren2027 * factorWoningwaarden2027)
            = EigenWoning.p2027.forfaitPct4 ↔
          pct 0.35 / (factorWoninghuren2027 * factorWoningwaarden2027) ≤ q) := by
  refine ⟨by decide +kernel, fun q h1 => ?_⟩
  have hc : factorWoninghuren2027 * factorWoningwaarden2027 = 1069100 / 1090347 := by
    norm_num [factorWoninghuren2027, factorWoningwaarden2027]
  have hp : EigenWoning.p2027.forfaitPct4 = ((7 : ℤ) : ℚ) / 2000 := by
    norm_num [EigenWoning.p2027, EigenWoning.p2026, pct]
  rw [mul_assoc, hc, hp, naarBenedenOpVijfhonderdste_eq_iff]
  norm_num [pct] at h1 ⊢
  rw [div_le_iff₀ (by norm_num)]
  constructor
  · rintro ⟨h, -⟩; linarith
  · intro h; constructor <;> linarith

/-- Three amounts did not move from 2026 to 2027, so inflation makes them worth less: the box 2
bracket of € 68.843, the income of € 137.800 that counts for annuities and the € 123.428 for old
capital insurance.

Belastingplan 2027 stops art. 10.1 for art. 2.12 until 2031 (art. XLVIIIB) and art. 10.2b lid 1 for
art. 3.127 lid 3 «bij het begin van de kalenderjaren 2027 tot en met 2032» (art. LVII). Art. 10.1
does not list art. 5.32a. The percentages of four credits, the KIA and box 3 that hoofdstuk 10 does
not replace stayed the same too. -/
theorem vaste_cijfers_2027 :
    let p := Heffingskortingen.p2026
    let q := Heffingskortingen.p2027
    let r := Box3.vrijstellingen2026
    let s := Box3.vrijstellingen2027
    Box2.p2027.grensEersteSchijf = Box2.p2026.grensEersteSchijf ∧
      Inkomensvoorzieningen.ruimte2027.maximumInkomen
        = Inkomensvoorzieningen.ruimte2026.maximumInkomen ∧
      s.kapitaalverzekering = r.kapitaalverzekering ∧
      s.kapitaalverzekeringPartners = r.kapitaalverzekeringPartners ∧
      q.akAfbouwpercentage = p.akAfbouwpercentage ∧ q.iackPercentage = p.iackPercentage ∧
      q.oukAfbouwpercentage = p.oukAfbouwpercentage ∧ q.groenPercentage = p.groenPercentage ∧
      Winst.kia2027.percentage = Winst.kia2026.percentage ∧
      Winst.kia2027.afbouwpercentage = Winst.kia2026.afbouwpercentage ∧
      Box3.p2027Wettekst.tarief = Box3.p2026Wettekst.tarief := by
  decide +kernel

/-! ## 2027: the toeslagen -/

/-- The Awir and kindgebonden budget amounts of 2027 follow the full inflation of 2,6%, rounded up
to whole euros, but the wealth limits of the zorgtoeslag and the kindgebonden budget were cut by
€ 29.908 first, so they fell.

146.011 − 29.908 = 116.103 → € 119.122, and 184.633 − 29.908 = 154.725 → € 158.748 for partners
(Stb. 2026, 326, art. IV and VI). The amount per child also got € 68 (€ 66 indexed, Wkb art. 3 lid
7): 2.580 → 2.648 → € 2.716. The others: Awir art. 7 (€ 78.960 is twice € 39.480) and Wkb art. 2 lid
4, 5, 6 and 8. The rounding is an observation. -/
theorem toeslagen_bedragen_2027 :
    let a := Toeslagen.Awir.p2026
    let a' := Toeslagen.Awir.p2027
    let z := Toeslagen.Zorgtoeslag.p2026
    let z' := Toeslagen.Zorgtoeslag.p2027
    let k := Toeslagen.KindgebondenBudget.p2026
    let k' := Toeslagen.KindgebondenBudget.p2027
    (∀ b ∈ [(a.vermogensgrens, a'.vermogensgrens),
        (a.vrijgesteldInkomenKind, a'.vrijgesteldInkomenKind),
        (z.vermogensgrens - 29908, z'.vermogensgrens),
        (z.vermogensgrensPartners - 29908, z'.vermogensgrensPartners),
        (k.vermogensgrens - 29908, k'.vermogensgrens),
        (k.vermogensgrensPartners - 29908, k'.vermogensgrensPartners),
        (k.verhoging12Tot16, k'.verhoging12Tot16), (k.verhoging16En17, k'.verhoging16En17),
        (k.verhogingAlleenstaandeOuder, k'.verhogingAlleenstaandeOuder),
        (k.verhogingDrempelPartners, k'.verhogingDrempelPartners)],
      (⌈b.1 * tabelcorrectiefactor2027⌉ : ℚ) = b.2) ∧
      a'.vermogensgrensPartners = 2 * a'.vermogensgrens ∧
      (⌈(66 : ℚ) * tabelcorrectiefactor2027⌉ : ℚ) = 68 ∧
      (⌈k.bedragPerKind * tabelcorrectiefactor2027⌉ : ℚ) + 68 = k'.bedragPerKind := by
  decide +kernel

/-- The rents of the huurtoeslag for 2027 are those of 2026 times 1,0287 for the highest rent that
counts (€ 959,71) and times 1,038 for the others, rounded up to whole cents.

Wht art. 13, 17 lid 2 and 20, indexed by art. 27 lid 1 and 3. This rounding is in the law: «naar
boven afgerond op hele eurocenten» (Stcrt. 2026, 39507, toelichting, on art. 27 lid 5). -/
theorem huurtoeslag_huren_2027 :
    let p := Toeslagen.Huurtoeslag.p2026
    let q := Toeslagen.Huurtoeslag.p2027
    (⌈p.maximaleHuurgrens * factorHuurgrens2027 * 100⌉ : ℚ) / 100 = q.maximaleHuurgrens ∧
      ∀ b ∈ [(p.maximaleHuurgrensJongeren, q.maximaleHuurgrensJongeren),
          (p.kwaliteitskortingsgrens, q.kwaliteitskortingsgrens),
          (p.aftoppingsgrensEenOfTwee, q.aftoppingsgrensEenOfTwee),
          (p.aftoppingsgrensDrieOfMeer, q.aftoppingsgrensDrieOfMeer), (p.normhuur, q.normhuur)],
        (⌈b.1 * factorHuurprijzen2027 * 100⌉ : ℚ) / 100 = b.2 := by
  decide +kernel

end NlTax.Theorems.Indexatie
