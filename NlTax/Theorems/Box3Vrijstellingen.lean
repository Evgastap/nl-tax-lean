import NlTax.Heffingskortingen
import NlTax.Theorems.Box3

/-!
# Theorems: box 3 exemptions, let homes and moves around 1 January (2026)

Results about the exemptions with an amount (Wet IB 2001 art. 5.10 a and d, 5.13; Invoeringswet IB
2001 onderdeel AN), their counterparts in the tegenbewijsregeling (art. 5.31a to 5.32a), the value
of a let home (UB IB 2001 art. 17a and 17b) and moves around 1 January (art. 5.24). The 2026 results
hold for both `p2026Wettekst` and `p2026Voorlopig`. Most of them only use the 6% for overige
bezittingen, which both sets share.

In this file
1. Without exempt items, the exemption step changes nothing.
2. Death-cover insurance is all or nothing at € 8.904 per holder.
3. What the exemption for green investments saves, with the amounts of 2026. In 2027 only € 200 is
   exempt (partners € 400).
4. The korting voor groene beleggingen and its split between partners.
5. The market-value cap on a let home is a cliff at exactly 10%.
6. A round trip around 1 January is undone exactly.
7. The same exemptions in the tegenbewijsregeling: no cliffs, except for death-cover insurance.

Where the Belastingdienst differs from the statute
* It words the test of UB IB 2001 art. 17a lid 6 as «10% of meer lager». The statute says the table
  value is «ten minste 10% hoger». With a table value of € 270.000 and a market value of € 244.000
  the statute gives € 244.000 and the Belastingdienst's wording € 270.000
  (`marktwaardeplafond_strenger_bij_belastingdienst`).

The open legal questions behind these results are listed in `NlTax.Box3.Forfaitair`.
-/

namespace NlTax.Theorems.Box3Vrijstellingen

open NlTax NlTax.Box3

/-! ## Helpers -/

/-- `naVrijstellingen` written out field by field. -/
lemma naVrijstellingen_eq (q : Vrijstellingen) (s : Situatie) (w : VermogenVoorVrijstellingen) :
    naVrijstellingen q s w =
      ⟨w.banktegoeden + contantGeldInAanmerking q s w.contantGeld
          + (w.groeneBanktegoeden - groenVrijgesteldBank q s w),
        w.overigeBezittingen + uitvaartverzekeringenInAanmerking q w.uitvaartverzekeringen
          + kapitaalverzekeringInAanmerking q s w.kapitaalverzekeringen
          + (w.groeneOverigeBezittingen - groenVrijgesteldOverig q s w),
        w.schulden⟩ := rfl

/-- With no cash, green investments or old capital insurance, `naVrijstellingen` only adds the
counted death-cover insurance to the overige bezittingen. -/
lemma naVrijstellingen_uitvaart (q : Vrijstellingen) (s : Situatie)
    (hc : 0 ≤ contantGeldVrijstellingVan q s) (hg : 0 ≤ groeneVrijstellingVan q s)
    (hk : 0 ≤ kapitaalverzekeringVrijstellingVan q s) (B O S : Euro)
    (l : List (List Uitvaartverzekering)) :
    naVrijstellingen q s
        { banktegoeden := B, overigeBezittingen := O, schulden := S, uitvaartverzekeringen := l } =
      ⟨B, O + uitvaartverzekeringenInAanmerking q l, S⟩ := by
  have h1 : contantGeldInAanmerking q s 0 = 0 := max_eq_left (by linarith)
  have h4 : kapitaalverzekeringInAanmerking q s 0 = 0 := max_eq_left (by linarith)
  have h2 : groenVrijgesteldOverig q s
      { banktegoeden := B, overigeBezittingen := O, schulden := S, uitvaartverzekeringen := l } =
        0 := min_eq_left hg
  have h3 : groenVrijgesteldBank q s
      { banktegoeden := B, overigeBezittingen := O, schulden := S, uitvaartverzekeringen := l } =
        0 := by
    simp only [groenVrijgesteldBank, h2, sub_zero]
    exact min_eq_left hg
  rw [naVrijstellingen_eq, h2, h3]
  simp [h1, h4]

/-- With only other assets above the heffingvrij vermogen `H` and no debts that count, the deemed
return of a single person is `rO · (O − H)`. -/
lemma voordeel_only_other_assets (p : Parameters) (hrO : 0 ≤ p.rendementOverigeBezittingen)
    (O S : Euro) (hH : 0 ≤ p.heffingvrijVermogen) (hO : p.heffingvrijVermogen ≤ O)
    (hS : S ≤ p.schuldendrempel) :
    voordeelUitSparenEnBeleggen p ⟨0, O, S⟩ =
      p.rendementOverigeBezittingen * (O - p.heffingvrijVermogen) := by
  rw [voordeelUitSparenEnBeleggen, Box3.deemed_only_other_assets p .zonderPartner hrO hH O S hS]
  exact congrArg _ (max_eq_right (sub_nonneg.2 hO))

/-- The market value `m` counts when the table value `X` is at least `m + 10% · m`. -/
lemma marktwaardeplafond_some (X m : Euro) :
    marktwaardeplafond X (some m) = if m + pct 10 * m ≤ X then m else X := rfl

/-! ## 1. Without exempt items -/

/-- If you have no cash, death-cover insurance, old capital insurance or green investments, the
exemptions change nothing in your box 3 wealth.
Exact claim: `naVrijstellingen q s {B, O, S} = ⟨B, O, S⟩` for exemption amounts that are not
negative, as in 2025 and 2026 (art. 5.10 a and d, 5.13). -/
theorem naVrijstellingen_zonder_vrijgestelde_bestanddelen (q : Vrijstellingen) (s : Situatie)
    (hc : 0 ≤ contantGeldVrijstellingVan q s) (hg : 0 ≤ groeneVrijstellingVan q s)
    (hk : 0 ≤ kapitaalverzekeringVrijstellingVan q s) (B O S : Euro) :
    naVrijstellingen q s { banktegoeden := B, overigeBezittingen := O, schulden := S } =
      ⟨B, O, S⟩ := by
  simpa [uitvaartverzekeringenInAanmerking] using naVrijstellingen_uitvaart q s hc hg hk B O S []

/-! ## 2. Death-cover insurance: all or nothing at € 8.904 -/

/-- Death-cover insurance is all or nothing: one policy that insures more than € 8.904 counts as nil
when it is worth exactly € 8.904, and in full when it is worth any amount more. Policies that insure
at most € 8.904 per person never count.
Exact claim: for `L` the amount of art. 5.10 a (€ 8.904 in 2026), `L < K` and `ε > 0`, the counted
value of `[⟨K, L⟩]` is 0 and of `[⟨K, L + ε⟩]` is `L + ε`. It is 0 for every list of one holder
whose insured capitals are all `≤ L` (art. 5.10 a, 1° and 2°). -/
theorem uitvaartverzekering_klif (q : Vrijstellingen) (K ε : Euro)
    (hK : q.uitvaartverzekering < K) (hε : 0 < ε) :
    uitvaartverzekeringInAanmerking q [⟨K, q.uitvaartverzekering⟩] = 0 ∧
      uitvaartverzekeringInAanmerking q [⟨K, q.uitvaartverzekering + ε⟩] =
        q.uitvaartverzekering + ε ∧
      ∀ l : List Uitvaartverzekering, (∀ u ∈ l, u.verzekerdKapitaal ≤ q.uitvaartverzekering) →
        uitvaartverzekeringInAanmerking q l = 0 := by
  refine ⟨?_, ?_, fun l hl => ?_⟩
  · simp [uitvaartverzekeringInAanmerking]
  · simp [uitvaartverzekeringInAanmerking, hK, hε]
  · have hf : l.filter (fun u => decide (q.uitvaartverzekering < u.verzekerdKapitaal)) = [] :=
      List.filter_eq_nil_iff.mpr fun u hu => by simpa using hl u hu
    simp [uitvaartverzekeringInAanmerking, hf]

/-- The € 8.904 test on the value of death-cover insurance looks at all your policies together: when
each person is insured for more than € 8.904, either none of them counts or all of them do.
Exact claim: for a list of one holder with `L < verzekerdKapitaal` in every entry and `W` the sum of
the values, the counted value is 0 if `W ≤ L` and `W` otherwise (art. 5.10 a, 2°: «de som van de
waarde van die rechten per persoon»). -/
theorem uitvaartverzekering_per_persoon (q : Vrijstellingen) (l : List Uitvaartverzekering)
    (hl : ∀ u ∈ l, q.uitvaartverzekering < u.verzekerdKapitaal) :
    uitvaartverzekeringInAanmerking q l =
      if (l.map Uitvaartverzekering.waarde).sum ≤ q.uitvaartverzekering then 0
      else (l.map Uitvaartverzekering.waarde).sum := by
  have hf : l.filter (fun u => decide (q.uitvaartverzekering < u.verzekerdKapitaal)) = l :=
    List.filter_eq_self.mpr fun u hu => by simpa using hl u hu
  simp only [uitvaartverzekeringInAanmerking, hf]

/-- In 2026 two funeral policies, each worth € 5.000 with € 10.000 insured on two different people,
are exempt when two people hold one each, and count for the full € 10.000 when one person holds
both.
Exact claim: the kernel computes the three cases. One policy alone stays under € 8.904, two of one
holder do not (art. 5.10 a, 2°; own example). -/
theorem uitvaartverzekering_per_persoon_2026 :
    uitvaartverzekeringInAanmerking vrijstellingen2026 [⟨10000, 5000⟩] = 0 ∧
    uitvaartverzekeringenInAanmerking vrijstellingen2026 [[⟨10000, 5000⟩], [⟨10000, 5000⟩]] = 0 ∧
    uitvaartverzekeringenInAanmerking vrijstellingen2026 [[⟨10000, 5000⟩, ⟨10000, 5000⟩]] =
      10000 := by
  decide +kernel

/-- For a single person whose other wealth is overige bezittingen above the heffingvrij vermogen, a
death-cover policy that becomes worth just more than the exempt amount raises the deemed return by
the percentage for overige bezittingen of its whole value, if it insures more than that amount.
Exact claim: for `rO ≥ 0`, `0 ≤ H ≤ O`, `S ≤ drempel`, `L < K` and `W₀ ≤ L < W₁`, `voordeel(policy
⟨K, W₁⟩) − voordeel(policy ⟨K, W₀⟩) = rO · W₁`, with no bank balance, cash, green investments or old
capital insurance (art. 5.2 lid 1 and 2, 5.10 a). -/
theorem uitvaartverzekering_klif_voordeel (p : Parameters) (q : Vrijstellingen)
    (hrO : 0 ≤ p.rendementOverigeBezittingen) (hH : 0 ≤ p.heffingvrijVermogen)
    (hc : 0 ≤ q.contantGeld) (hg : 0 ≤ q.groeneBeleggingen) (hk : 0 ≤ q.kapitaalverzekering)
    (hL : 0 ≤ q.uitvaartverzekering)
    (O S K W₀ W₁ : Euro) (hO : p.heffingvrijVermogen ≤ O) (hS : S ≤ p.schuldendrempel)
    (hK : q.uitvaartverzekering < K) (h₀ : W₀ ≤ q.uitvaartverzekering)
    (h₁ : q.uitvaartverzekering < W₁) :
    voordeelUitSparenEnBeleggen p (naVrijstellingen q .zonderPartner
        { banktegoeden := 0, overigeBezittingen := O, schulden := S,
          uitvaartverzekeringen := [[⟨K, W₁⟩]] }) -
      voordeelUitSparenEnBeleggen p (naVrijstellingen q .zonderPartner
        { banktegoeden := 0, overigeBezittingen := O, schulden := S,
          uitvaartverzekeringen := [[⟨K, W₀⟩]] }) =
      p.rendementOverigeBezittingen * W₁ := by
  have c₀ : uitvaartverzekeringInAanmerking q [⟨K, W₀⟩] = 0 := by
    simp [uitvaartverzekeringInAanmerking, h₀]
  have c₁ : uitvaartverzekeringInAanmerking q [⟨K, W₁⟩] = W₁ := by
    simp [uitvaartverzekeringInAanmerking, hK, h₁]
  rw [naVrijstellingen_uitvaart q .zonderPartner hc hg hk,
    naVrijstellingen_uitvaart q .zonderPartner hc hg hk]
  simp only [uitvaartverzekeringenInAanmerking, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, c₀, c₁]
  rw [voordeel_only_other_assets p hrO _ S hH (by linarith) hS,
    voordeel_only_other_assets p hrO _ S hH hO hS]
  ring

/-- In 2026 one euro more policy value can cost € 192,35 of box 3 tax: for a single person whose
other box 3 wealth is at least € 59.357 of overige bezittingen, with debts up to € 3.800, a
death-cover policy that insures more than € 8.904 and goes from € 8.904 to € 8.905 in value raises
the deemed return by € 534,30.
Exact claim: the voordeel rises by 5.343 / 10 and the tax by 48.087 / 250, which is € 192,348, under
both 2026 sets and without the tegenbewijsregeling (art. 2.13, 5.2, 5.10 a). -/
theorem uitvaartverzekering_klif_2026 (p : Parameters)
    (hp : p = p2026Wettekst ∨ p = p2026Voorlopig) (O S K : Euro) (hO : 59357 ≤ O) (hS : S ≤ 3800)
    (hK : 8904 < K) :
    voordeelUitSparenEnBeleggen p (naVrijstellingen vrijstellingen2026 .zonderPartner
        { banktegoeden := 0, overigeBezittingen := O, schulden := S,
          uitvaartverzekeringen := [[⟨K, 8905⟩]] }) -
      voordeelUitSparenEnBeleggen p (naVrijstellingen vrijstellingen2026 .zonderPartner
        { banktegoeden := 0, overigeBezittingen := O, schulden := S,
          uitvaartverzekeringen := [[⟨K, 8904⟩]] }) = 5343 / 10 ∧
    belastingBox3 p (voordeelUitSparenEnBeleggen p
        (naVrijstellingen vrijstellingen2026 .zonderPartner
          { banktegoeden := 0, overigeBezittingen := O, schulden := S,
            uitvaartverzekeringen := [[⟨K, 8905⟩]] })) -
      belastingBox3 p (voordeelUitSparenEnBeleggen p
        (naVrijstellingen vrijstellingen2026 .zonderPartner
          { banktegoeden := 0, overigeBezittingen := O, schulden := S,
            uitvaartverzekeringen := [[⟨K, 8904⟩]] })) = 48087 / 250 := by
  have hrO : p.rendementOverigeBezittingen = pct 6 := by rcases hp with rfl | rfl <;> rfl
  have hH : p.heffingvrijVermogen = 59357 := by rcases hp with rfl | rfl <;> rfl
  have hd : p.schuldendrempel = 3800 := by rcases hp with rfl | rfl <;> rfl
  have ht : p.tarief = pct 36 := by rcases hp with rfl | rfl <;> rfl
  have hv := uitvaartverzekering_klif_voordeel p vrijstellingen2026 (by rw [hrO]; norm_num [pct])
    (by rw [hH]; norm_num) (by norm_num [vrijstellingen2026]) (by norm_num [vrijstellingen2026])
    (by norm_num [vrijstellingen2026]) (by norm_num [vrijstellingen2026]) O S K 8904 8905
    (by rw [hH]; exact hO) (by rw [hd]; exact hS) (by norm_num [vrijstellingen2026]; exact hK)
    (by norm_num [vrijstellingen2026]) (by norm_num [vrijstellingen2026])
  rw [hrO] at hv
  constructor
  · rw [hv]
    norm_num [pct]
  · simp only [belastingBox3]
    rw [← mul_sub, hv, ht]
    norm_num [pct]

/-! ## 3. The exemption for green investments -/

/-- The exempt part of your green investments is the smaller of all you have and the exemption. The
order in which the exemption applies changes what it comes off, not how much it is.
Exact claim: for green deposits `gB ≥ 0` and green overige bezittingen `gO`,
`vrijgesteld = min (gO + gB) L` (art. 5.13 lid 1 and 2). -/
theorem groen_vrijgesteld_totaal (q : Vrijstellingen) (s : Situatie)
    (w : VermogenVoorVrijstellingen) (hB : 0 ≤ w.groeneBanktegoeden) :
    vrijgesteldeGroeneBeleggingen q s w =
      min (w.groeneOverigeBezittingen + w.groeneBanktegoeden) (groeneVrijstellingVan q s) := by
  simp only [vrijgesteldeGroeneBeleggingen, groenVrijgesteldBank, groenVrijgesteldOverig]
  rcases le_total w.groeneOverigeBezittingen (groeneVrijstellingVan q s) with h | h
  · rw [min_eq_left h]
    rcases le_total w.groeneBanktegoeden
      (groeneVrijstellingVan q s - w.groeneOverigeBezittingen) with h' | h'
    · rw [min_eq_left h', min_eq_left (by linarith)]
    · rw [min_eq_right h', min_eq_right (by linarith)]
      ring
  · rw [min_eq_right h, sub_self, min_eq_right hB, min_eq_right (by linarith), add_zero]

/-- The order in which the green exemption applies works in your favour when the percentage for
overige bezittingen is the higher one, as in 2026: while your green funds cover the whole exemption,
it lowers your rendement by that percentage of the exempt amount. Taken off green bank deposits it
would only save the bank percentage.
Exact claim: with `b`, `o` the wealth with all green investments counted and `L` the exemption, for
`0 ≤ L ≤ gO`, `0 ≤ gB`, `rB ≤ rO`, `rO ≥ 0` and a positive rendement after the exemption,
`rendement ⟨b, o, S⟩ − rendement(after) = rO · L` and
`rendement ⟨b − L, o, S⟩ − rendement(after) = (rO − rB) · L` (art. 5.2 lid 2, 5.13 lid 2). -/
theorem groene_vrijstelling_eerst_overige (p : Parameters) (q : Vrijstellingen) (s : Situatie)
    (w : VermogenVoorVrijstellingen) (hr : p.rendementBanktegoeden ≤ p.rendementOverigeBezittingen)
    (hrO : 0 ≤ p.rendementOverigeBezittingen) (hL : 0 ≤ groeneVrijstellingVan q s)
    (hO : groeneVrijstellingVan q s ≤ w.groeneOverigeBezittingen) (hB : 0 ≤ w.groeneBanktegoeden)
    (hR : 0 < rendement p s (naVrijstellingen q s w)) :
    rendement p s
        ⟨w.banktegoeden + contantGeldInAanmerking q s w.contantGeld + w.groeneBanktegoeden,
          w.overigeBezittingen + uitvaartverzekeringenInAanmerking q w.uitvaartverzekeringen
            + kapitaalverzekeringInAanmerking q s w.kapitaalverzekeringen
            + w.groeneOverigeBezittingen, w.schulden⟩ -
      rendement p s (naVrijstellingen q s w) =
        p.rendementOverigeBezittingen * groeneVrijstellingVan q s ∧
    rendement p s
        ⟨w.banktegoeden + contantGeldInAanmerking q s w.contantGeld + w.groeneBanktegoeden
            - groeneVrijstellingVan q s,
          w.overigeBezittingen + uitvaartverzekeringenInAanmerking q w.uitvaartverzekeringen
            + kapitaalverzekeringInAanmerking q s w.kapitaalverzekeringen
            + w.groeneOverigeBezittingen, w.schulden⟩ -
      rendement p s (naVrijstellingen q s w) =
        (p.rendementOverigeBezittingen - p.rendementBanktegoeden) * groeneVrijstellingVan q s := by
  have hov : groenVrijgesteldOverig q s w = groeneVrijstellingVan q s := min_eq_right hO
  have hbk : groenVrijgesteldBank q s w = 0 := by
    simp only [groenVrijgesteldBank, hov, sub_self]
    exact min_eq_right hB
  rw [naVrijstellingen_eq, hov, hbk] at hR ⊢
  simp only [rendement, schuldenInAanmerking] at hR ⊢
  have hX := (lt_max_iff.mp hR).resolve_left (lt_irrefl _)
  have hrL : 0 ≤ p.rendementOverigeBezittingen * groeneVrijstellingVan q s := mul_nonneg hrO hL
  have hrrL : 0 ≤ (p.rendementOverigeBezittingen - p.rendementBanktegoeden) *
      groeneVrijstellingVan q s := mul_nonneg (by linarith) hL
  constructor
  · rw [max_eq_right hX.le, max_eq_right (by nlinarith)]
    ring
  · rw [max_eq_right hX.le, max_eq_right (by nlinarith)]
    ring

/-- If all your box 3 wealth is overige bezittingen, the green exemption lowers your deemed return
by the percentage for overige bezittingen of the exempt amount, while the green investments cover it
and the rest stays above the heffingvrij vermogen.
Exact claim: for `rO ≥ 0`, `0 ≤ L ≤ gO`, `0 ≤ H ≤ O + gO − L` and `S ≤ drempel`, effective
percentage times grondslag after the exemption equals that of `⟨0, O + gO, S⟩` minus `rO · L`
(art. 5.2 lid 1, 2 and 5, 5.13). For a single person this is the voordeel, for partners the joint
amount they split. -/
theorem groene_vrijstelling_voordeel (p : Parameters) (q : Vrijstellingen) (s : Situatie)
    (hrO : 0 ≤ p.rendementOverigeBezittingen) (hc : 0 ≤ contantGeldVrijstellingVan q s)
    (hk : 0 ≤ kapitaalverzekeringVrijstellingVan q s) (hL : 0 ≤ groeneVrijstellingVan q s)
    (O gO S : Euro)
    (hO : groeneVrijstellingVan q s ≤ gO) (hH : 0 ≤ heffingvrijVermogenVan p s)
    (hHO : heffingvrijVermogenVan p s ≤ O + gO - groeneVrijstellingVan q s)
    (hS : S ≤ schuldendrempelVan p s) :
    effectiefRendementspercentage p s (naVrijstellingen q s
        { banktegoeden := 0, overigeBezittingen := O, schulden := S,
          groeneOverigeBezittingen := gO }) *
      grondslagSparenEnBeleggen p s (naVrijstellingen q s
        { banktegoeden := 0, overigeBezittingen := O, schulden := S,
          groeneOverigeBezittingen := gO }) =
      effectiefRendementspercentage p s ⟨0, O + gO, S⟩ *
          grondslagSparenEnBeleggen p s ⟨0, O + gO, S⟩ -
        p.rendementOverigeBezittingen * groeneVrijstellingVan q s := by
  have hv : naVrijstellingen q s
      { banktegoeden := 0, overigeBezittingen := O, schulden := S,
        groeneOverigeBezittingen := gO } = ⟨0, O + gO - groeneVrijstellingVan q s, S⟩ := by
    have h1 : contantGeldInAanmerking q s 0 = 0 := max_eq_left (by linarith)
    have h4 : kapitaalverzekeringInAanmerking q s 0 = 0 := max_eq_left (by linarith)
    have h2 : groenVrijgesteldOverig q s
        { banktegoeden := 0, overigeBezittingen := O, schulden := S,
          groeneOverigeBezittingen := gO } = groeneVrijstellingVan q s := min_eq_right hO
    have h3 : groenVrijgesteldBank q s
        { banktegoeden := 0, overigeBezittingen := O, schulden := S,
          groeneOverigeBezittingen := gO } = 0 := by
      simp only [groenVrijgesteldBank, h2, sub_self]
      exact min_eq_right le_rfl
    rw [naVrijstellingen_eq, h2, h3]
    simp only [h1, h4, uitvaartverzekeringenInAanmerking, List.map_nil, List.sum_nil,
      Vermogen.mk.injEq]
    refine ⟨by ring, by ring, trivial⟩
  rw [hv, Box3.deemed_only_other_assets p s hrO hH _ S hS,
    Box3.deemed_only_other_assets p s hrO hH _ S hS, max_eq_right (by linarith),
    max_eq_right (by linarith)]
  ring

/-- In 2026 the exemption for green investments saves a single person whose box 3 wealth is only
overige bezittingen € 577,04 of box 3 tax, when the green part is at least € 26.715 and at least
€ 59.357 is left.
Exact claim: the voordeel falls by 16.029 / 10 and the tax by 144.261 / 250, under both 2026 sets,
with debts up to € 3.800. For full-year partners the joint voordeel falls by 16.029 / 5, when the
green part is at least € 53.430, at least € 118.714 is left and debts are up to € 7.600 (art. 2.13,
5.2, 5.13). This is the forfait, without the tegenbewijsregeling. -/
theorem groene_vrijstelling_2026 (p : Parameters) (hp : p = p2026Wettekst ∨ p = p2026Voorlopig)
    (O gO S : Euro) :
    (26715 ≤ gO → 59357 ≤ O + gO - 26715 → S ≤ 3800 →
      voordeelUitSparenEnBeleggen p ⟨0, O + gO, S⟩ -
          voordeelUitSparenEnBeleggen p (naVrijstellingen vrijstellingen2026 .zonderPartner
            { banktegoeden := 0, overigeBezittingen := O, schulden := S,
              groeneOverigeBezittingen := gO }) = 16029 / 10 ∧
        belastingBox3 p (voordeelUitSparenEnBeleggen p ⟨0, O + gO, S⟩) -
          belastingBox3 p (voordeelUitSparenEnBeleggen p
            (naVrijstellingen vrijstellingen2026 .zonderPartner
              { banktegoeden := 0, overigeBezittingen := O, schulden := S,
                groeneOverigeBezittingen := gO })) = 144261 / 250) ∧
    (53430 ≤ gO → 118714 ≤ O + gO - 53430 → S ≤ 7600 →
      effectiefRendementspercentage p .metPartner ⟨0, O + gO, S⟩ *
            grondslagSparenEnBeleggen p .metPartner ⟨0, O + gO, S⟩ -
          effectiefRendementspercentage p .metPartner
              (naVrijstellingen vrijstellingen2026 .metPartner
                { banktegoeden := 0, overigeBezittingen := O, schulden := S,
                  groeneOverigeBezittingen := gO }) *
            grondslagSparenEnBeleggen p .metPartner
              (naVrijstellingen vrijstellingen2026 .metPartner
                { banktegoeden := 0, overigeBezittingen := O, schulden := S,
                  groeneOverigeBezittingen := gO }) = 16029 / 5) := by
  have hrO : p.rendementOverigeBezittingen = pct 6 := by rcases hp with rfl | rfl <;> rfl
  have hH : p.heffingvrijVermogen = 59357 := by rcases hp with rfl | rfl <;> rfl
  have hd : p.schuldendrempel = 3800 := by rcases hp with rfl | rfl <;> rfl
  have hd' : p.schuldendrempelPartners = 7600 := by rcases hp with rfl | rfl <;> rfl
  have ht : p.tarief = pct 36 := by rcases hp with rfl | rfl <;> rfl
  constructor
  · intro h1 h2 h3
    have hL : groeneVrijstellingVan vrijstellingen2026 .zonderPartner = 26715 := rfl
    have hv := groene_vrijstelling_voordeel p vrijstellingen2026 .zonderPartner
      (by rw [hrO]; norm_num [pct]) (by norm_num [contantGeldVrijstellingVan, vrijstellingen2026])
      (by norm_num [kapitaalverzekeringVrijstellingVan, vrijstellingen2026])
      (by rw [hL]; norm_num) O gO S (by rw [hL]; exact h1)
      (by simp only [heffingvrijVermogenVan, hH]; norm_num)
      (by simp only [heffingvrijVermogenVan, hH, hL]; exact h2)
      (by simp only [schuldendrempelVan, hd]; exact h3)
    rw [hL, hrO] at hv
    have hv' : voordeelUitSparenEnBeleggen p ⟨0, O + gO, S⟩ -
          voordeelUitSparenEnBeleggen p (naVrijstellingen vrijstellingen2026 .zonderPartner
            { banktegoeden := 0, overigeBezittingen := O, schulden := S,
              groeneOverigeBezittingen := gO }) = 16029 / 10 := by
      simp only [voordeelUitSparenEnBeleggen]
      rw [hv]
      norm_num [pct]
    refine ⟨hv', ?_⟩
    simp only [belastingBox3]
    rw [← mul_sub, hv', ht]
    norm_num [pct]
  · intro h1 h2 h3
    have hL : groeneVrijstellingVan vrijstellingen2026 .metPartner = 53430 := rfl
    have hv := groene_vrijstelling_voordeel p vrijstellingen2026 .metPartner
      (by rw [hrO]; norm_num [pct]) (by norm_num [contantGeldVrijstellingVan, vrijstellingen2026])
      (by norm_num [kapitaalverzekeringVrijstellingVan, vrijstellingen2026])
      (by rw [hL]; norm_num) O gO S (by rw [hL]; exact h1)
      (by simp only [heffingvrijVermogenVan, hH]; norm_num)
      (by simp only [heffingvrijVermogenVan, hH, hL]; linarith)
      (by simp only [schuldendrempelVan, hd']; exact h3)
    rw [hL, hrO] at hv
    rw [hv]
    norm_num [pct]

/-! ## 4. The korting voor groene beleggingen -/

/-- In 2026 the korting voor groene beleggingen is at most € 26,72 for a person without a full-year
partner and € 53,43 for full-year partners together, reached when the green investments are at least
the exemption.
Exact claim: the korting is at most 26.715 / 1.000 (partners 53.430 / 1.000), with equality when the
green investments are at least 26.715 (partners 53.430) (art. 5.13 lid 1, 8.19 lid 2). -/
theorem korting_groene_beleggingen_maximum (w : VermogenVoorVrijstellingen)
    (hB : 0 ≤ w.groeneBanktegoeden) :
    (Heffingskortingen.kortingGroeneBeleggingen Heffingskortingen.p2026
        (vrijgesteldeGroeneBeleggingen vrijstellingen2026 .zonderPartner w) ≤ 26715 / 1000 ∧
      (26715 ≤ w.groeneOverigeBezittingen + w.groeneBanktegoeden →
        Heffingskortingen.kortingGroeneBeleggingen Heffingskortingen.p2026
          (vrijgesteldeGroeneBeleggingen vrijstellingen2026 .zonderPartner w) = 26715 / 1000)) ∧
    (Heffingskortingen.kortingGroeneBeleggingen Heffingskortingen.p2026
        (vrijgesteldeGroeneBeleggingen vrijstellingen2026 .metPartner w) ≤ 53430 / 1000 ∧
      (53430 ≤ w.groeneOverigeBezittingen + w.groeneBanktegoeden →
        Heffingskortingen.kortingGroeneBeleggingen Heffingskortingen.p2026
          (vrijgesteldeGroeneBeleggingen vrijstellingen2026 .metPartner w) = 53430 / 1000)) := by
  have hg : Heffingskortingen.p2026.groenPercentage = 1 / 1000 := by
    norm_num [Heffingskortingen.p2026, pct]
  have h1 : groeneVrijstellingVan vrijstellingen2026 .zonderPartner = 26715 := rfl
  have h2 : groeneVrijstellingVan vrijstellingen2026 .metPartner = 53430 := rfl
  simp only [Heffingskortingen.kortingGroeneBeleggingen, hg]
  rw [groen_vrijgesteld_totaal _ _ w hB, groen_vrijgesteld_totaal _ _ w hB, h1, h2]
  refine ⟨⟨?_, fun h => ?_⟩, ⟨?_, fun h => ?_⟩⟩
  · have := min_le_right (w.groeneOverigeBezittingen + w.groeneBanktegoeden) (26715 : ℚ)
    linarith
  · rw [min_eq_right h]
    norm_num
  · have := min_le_right (w.groeneOverigeBezittingen + w.groeneBanktegoeden) (53430 : ℚ)
    linarith
  · rw [min_eq_right h]
    norm_num

/-- Partners never lose or double the joint korting voor groene beleggingen: their two shares always
add up to one.
Exact claim: for any joint grondslag `G`, shares `a` and `1 − a`, verzamelinkomens `x` and `y` and
any answer `o` to who is older, `aandeel(a, G, x, y, o) + aandeel(1 − a, G, y, x, ¬o) = 1`
(art. 2.17 lid 2, second to fourth sentence). -/
theorem aandeel_korting_groene_beleggingen_som (a : ℚ) (G x y : Euro) (o : Bool) :
    aandeelKortingGroeneBeleggingen a G x y o +
      aandeelKortingGroeneBeleggingen (1 - a) G y x (!o) = 1 := by
  unfold aandeelKortingGroeneBeleggingen
  by_cases hG : G = 0
  · simp only [hG, ite_true]
    rcases lt_trichotomy x y with h | h | h
    · simp [h, not_lt.mpr h.le]
    · subst h
      cases o <;> simp
    · simp [h, not_lt.mpr h.le]
  · simp only [hG, ite_false]
    ring

/-! ## 5. The value of a let home (UB IB 2001 art. 17a lid 4 and 6, 17b) -/

/-- The market-value cap on a let home is a cliff: at a market value of exactly 10/11 of the table
value the market value counts, and at any amount more the full table value does, a jump of 1/11 of
the table value.
Exact claim: for a table value `X` and `ε > 0`, `cap X (10/11 · X) = 10/11 · X` and
`cap X (10/11 · X + ε) = X`, a difference of `X / 11` (UB IB 2001 art. 17a lid 6: «ten minste 10%
hoger»). -/
theorem marktwaardeplafond_klif (X ε : Euro) (hε : 0 < ε) :
    marktwaardeplafond X (some (10 / 11 * X)) = 10 / 11 * X ∧
      marktwaardeplafond X (some (10 / 11 * X + ε)) = X ∧
      marktwaardeplafond X (some (10 / 11 * X + ε)) - marktwaardeplafond X (some (10 / 11 * X)) =
        X / 11 := by
  have h1 : marktwaardeplafond X (some (10 / 11 * X)) = 10 / 11 * X := by
    rw [marktwaardeplafond_some]
    exact ite_eq_left (by unfold pct; linarith)
  have h2 : marktwaardeplafond X (some (10 / 11 * X + ε)) = X := by
    rw [marktwaardeplafond_some]
    exact ite_eq_right (by unfold pct; rw [not_le]; linarith)
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  ring

/-- For a single person with only overige bezittingen, above the heffingvrij vermogen, a market
value of a let home that goes just above 10/11 of the table value raises the deemed return by the
percentage for overige bezittingen of 1/11 of the table value.
Exact claim: for `rO ≥ 0`, `0 ≤ H ≤ O + 10/11 · X`, `S ≤ drempel`, other overige bezittingen `O`,
table value `X > 0` and `ε > 0`, the voordeel at market value `10/11 · X + ε` is `rO · X / 11` more
than at `10/11 · X` (art. 5.2; UB IB 2001 art. 17a lid 6). -/
theorem marktwaardeplafond_klif_voordeel (p : Parameters)
    (hrO : 0 ≤ p.rendementOverigeBezittingen) (hH : 0 ≤ p.heffingvrijVermogen)
    (O S X ε : Euro) (hX : 0 < X) (hε : 0 < ε) (hO : p.heffingvrijVermogen ≤ O + 10 / 11 * X)
    (hS : S ≤ p.schuldendrempel) :
    voordeelUitSparenEnBeleggen p ⟨0, O + marktwaardeplafond X (some (10 / 11 * X + ε)), S⟩ -
        voordeelUitSparenEnBeleggen p ⟨0, O + marktwaardeplafond X (some (10 / 11 * X)), S⟩ =
      p.rendementOverigeBezittingen * (X / 11) := by
  obtain ⟨h1, h2, _⟩ := marktwaardeplafond_klif X ε hε
  rw [h1, h2, voordeel_only_other_assets p hrO _ S hH (by linarith) hS,
    voordeel_only_other_assets p hrO _ S hH hO hS]
  ring

/-- In 2026 one euro more market value of a let home can cost € 530,19 of box 3 tax: with a WOZ
value of € 300.000 and a rent of € 10.500 a year, a market value in let state of € 245.454 counts as
€ 245.454, and one of € 245.455 counts as € 270.000.
Exact claim: the table value is 90% of the WOZ value, or 270.000. For a single owner with no other
box 3 wealth the voordeel rises by 36.819 / 25 (€ 1.472,76) and the tax by 331.371 / 625, under both
2026 sets and without the tegenbewijsregeling (art. 2.13, 5.2, 5.20 lid 3; UB IB 2001 art. 17a
lid 1, 2 and 6). -/
theorem marktwaardeplafond_klif_2026 :
    waardeVerhuurdeWoning 300000 10500 = 270000 ∧
    waardeVerhuurdeWoningUB 300000 10500 false (some 245454) = 245454 ∧
    waardeVerhuurdeWoningUB 300000 10500 false (some 245455) = 270000 ∧
    voordeelUitSparenEnBeleggen p2026Voorlopig
          ⟨0, waardeVerhuurdeWoningUB 300000 10500 false (some 245455), 0⟩ -
        voordeelUitSparenEnBeleggen p2026Voorlopig
          ⟨0, waardeVerhuurdeWoningUB 300000 10500 false (some 245454), 0⟩ = 36819 / 25 ∧
    belastingBox3 p2026Voorlopig (voordeelUitSparenEnBeleggen p2026Voorlopig
          ⟨0, waardeVerhuurdeWoningUB 300000 10500 false (some 245455), 0⟩) -
        belastingBox3 p2026Voorlopig (voordeelUitSparenEnBeleggen p2026Voorlopig
          ⟨0, waardeVerhuurdeWoningUB 300000 10500 false (some 245454), 0⟩) = 331371 / 625 ∧
    voordeelUitSparenEnBeleggen p2026Wettekst
          ⟨0, waardeVerhuurdeWoningUB 300000 10500 false (some 245455), 0⟩ -
        voordeelUitSparenEnBeleggen p2026Wettekst
          ⟨0, waardeVerhuurdeWoningUB 300000 10500 false (some 245454), 0⟩ = 36819 / 25 ∧
    belastingBox3 p2026Wettekst (voordeelUitSparenEnBeleggen p2026Wettekst
          ⟨0, waardeVerhuurdeWoningUB 300000 10500 false (some 245455), 0⟩) -
        belastingBox3 p2026Wettekst (voordeelUitSparenEnBeleggen p2026Wettekst
          ⟨0, waardeVerhuurdeWoningUB 300000 10500 false (some 245454), 0⟩) = 331371 / 625 := by
  decide +kernel

/-- The Belastingdienst's wording of the market-value cap on a let home is stricter than the
statute: between 90% and 10/11 (90,9%) of the table value the statute lets the lower market value
count, and the Belastingdienst's wording does not.
Exact claim: for a table value `X > 0` and market value `m` with `90% · X < m ≤ X / 1,1`, the cap of
art. 17a lid 6 UB IB 2001 («ten minste 10% hoger», so `X ≥ 110% · m`) gives `m`, while `m ≤ 90% · X`
(«10% of meer lager», Fiscale informatie 2026, 13.3.2.5) fails. With `X` = 270.000 and `m` = 244.000
the statute gives 244.000. -/
theorem marktwaardeplafond_strenger_bij_belastingdienst :
    (∀ X m : Euro, 0 < X → pct 90 * X < m → m ≤ X / (11 / 10) →
      marktwaardeplafond X (some m) = m ∧ ¬ m ≤ X - pct 10 * X) ∧
    marktwaardeplafond 270000 (some 244000) = 244000 ∧
      ¬ (244000 : ℚ) ≤ 270000 - pct 10 * 270000 := by
  refine ⟨fun X m _ h1 h2 => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [marktwaardeplafond_some]
    refine ite_eq_left ?_
    rw [le_div_iff₀ (by norm_num)] at h2
    unfold pct
    linarith
  · rw [not_le]
    unfold pct at h1 ⊢
    linarith
  · decide +kernel
  · decide +kernel

/-- The € 20.000 reduction for a let apartment that cannot be sold on its own can be worth less than
it looks: with a WOZ value of € 220.000 and a rent of € 10.500 a year it lowers the box 3 value by
€ 9.000, because the rent becomes a higher percentage of the lower value.
Exact claim: the value goes from 209.000 (4,77% rent, ratio 95%) to 200.000 (5,25% rent, ratio
100%). And a ground rent of € 2.000 a year for a building with four such apartments of equal WOZ
value is worth € 10.000 for each (twenty times € 500), not € 8.500 (seventeen times) (UB IB 2001
art. 17a lid 4, 17b; own arithmetic). -/
theorem nietZelfstandig_2026 :
    waardeVerhuurdeWoningUB 220000 10500 false none = 209000 ∧
    waardeVerhuurdeWoningUB 220000 10500 true none = 200000 ∧
    waardeErfpachtcanonNietZelfstandig 2000 (250000 - verlagingNietZelfstandigeWoning)
        (4 * (250000 - verlagingNietZelfstandigeWoning)) = 10000 ∧
    waardeErfpachtcanon (2000 / 4) = 8500 := by
  decide +kernel

/-! ## 6. Moves around 1 January (art. 5.24) -/

/-- Selling investments just before 1 January and buying them back soon after, or borrowing just
before and repaying soon after, leaves your box 3 wealth exactly as if nothing had happened, unless
you show business reasons.
Exact claim: from `⟨B, O, S⟩`, moving `x ≥ 0` to the bank and borrowing `y ≥ 0` into it shows
`⟨B + x + y, O − x, S + y⟩` on 1 January. If afterwards, within the three-month period, the overige
bezittingen reach at least `O`, the bank falls to at most `B` and the debts to at most `S`, the
correction gives `⟨B, O, S⟩` back (art. 5.24 lid 1 and 2). -/
theorem peildatumarbitrage_heen_en_terug (B O S x y hoogste laagste laagsteS : Euro)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : O ≤ hoogste) (h2 : laagste ≤ B) (h3 : laagsteS ≤ S) :
    naPeildatumarbitrage ⟨B + x + y, O - x, S + y⟩
        { omgezetInBanktegoeden := x, hoogsteOverigeBezittingenNa := hoogste,
          laagsteBanktegoedenNa := laagste, aangeganeSchulden := y,
          laagsteSchuldenNa := laagsteS } =
      ⟨B, O, S⟩ := by
  simp only [naPeildatumarbitrage, arbitrageCorrectieOverigeBezittingen,
    arbitrageCorrectieSchulden, Bool.false_eq_true, ite_false]
  rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right hx,
    min_eq_left (by linarith), max_eq_right hy]
  simp only [Vermogen.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- Selling investments or borrowing just before 1 January and undoing it soon after changes nothing
in your deemed return, alone or as a partner, unless you show business reasons.
Exact claim: under any parameters and any share `a`, the voordeel after the correction is that of
`⟨B, O, S⟩`, under the conditions of `peildatumarbitrage_heen_en_terug` (art. 5.2, 5.24 lid 1 and
2). -/
theorem peildatumarbitrage_neutraal (p : Parameters) (B O S x y hoogste laagste laagsteS : Euro)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : O ≤ hoogste) (h2 : laagste ≤ B) (h3 : laagsteS ≤ S) :
    voordeelUitSparenEnBeleggen p (naPeildatumarbitrage ⟨B + x + y, O - x, S + y⟩
        { omgezetInBanktegoeden := x, hoogsteOverigeBezittingenNa := hoogste,
          laagsteBanktegoedenNa := laagste, aangeganeSchulden := y,
          laagsteSchuldenNa := laagsteS }) =
      voordeelUitSparenEnBeleggen p ⟨B, O, S⟩ ∧
    ∀ a : ℚ, voordeelUitSparenEnBeleggenPartner p (naPeildatumarbitrage ⟨B + x + y, O - x, S + y⟩
        { omgezetInBanktegoeden := x, hoogsteOverigeBezittingenNa := hoogste,
          laagsteBanktegoedenNa := laagste, aangeganeSchulden := y,
          laagsteSchuldenNa := laagsteS }) a =
      voordeelUitSparenEnBeleggenPartner p ⟨B, O, S⟩ a := by
  rw [peildatumarbitrage_heen_en_terug B O S x y hoogste laagste laagsteS hx hy h1 h2 h3]
  exact ⟨rfl, fun _ => rfl⟩

/-- If you buy back only part of what you sold before 1 January, only that part is undone.
Exact claim: after selling `x` of overige bezittingen and buying back `r ≤ x`, without business
reasons and without a loan, the correction is exactly `r`, and `⟨B + x, O − x, S⟩` becomes
`⟨B + x − r, O − x + r, S⟩` (art. 5.24 lid 1, «voor zover»). -/
theorem peildatumarbitrage_gedeeltelijk (B O S x r : Euro) (hr0 : 0 ≤ r) (hr : r ≤ x) :
    arbitrageCorrectieOverigeBezittingen ⟨B + x, O - x, S⟩
        { omgezetInBanktegoeden := x, hoogsteOverigeBezittingenNa := O - x + r,
          laagsteBanktegoedenNa := B + x - r, laagsteSchuldenNa := S } = r ∧
      naPeildatumarbitrage ⟨B + x, O - x, S⟩
        { omgezetInBanktegoeden := x, hoogsteOverigeBezittingenNa := O - x + r,
          laagsteBanktegoedenNa := B + x - r, laagsteSchuldenNa := S } =
        ⟨B + x - r, O - x + r, S⟩ := by
  have h : max 0 (min x r) = r := by rw [min_eq_right hr, max_eq_right hr0]
  constructor <;> simp [naPeildatumarbitrage, arbitrageCorrectieOverigeBezittingen,
    arbitrageCorrectieSchulden, h]

/-- If you show business reasons for your moves around 1 January, nothing is corrected.
Exact claim: `naPeildatumarbitrage v a = v` when `zakelijkeOverwegingen` is true (art. 5.24 lid 1
and 2, last sentence). -/
theorem peildatumarbitrage_zakelijk (v : Vermogen) (a : Peildatumarbitrage)
    (h : a.zakelijkeOverwegingen = true) : naPeildatumarbitrage v a = v := by
  simp only [naPeildatumarbitrage, arbitrageCorrectieOverigeBezittingen, arbitrageCorrectieSchulden,
    h, ite_true, sub_zero, add_zero]

/-- Selling investments before 1 January and buying them back would lower your rendement by the
difference between the two percentages times the amount, in 2026 4,63% of it (4,72% with the
provisional bank percentage), and the correction for such moves puts exactly that back.
Exact claim: for `rB ≤ rO`, `x ≥ 0` and a positive rendement on 1 January, the rendement after the
correction of a full round trip of `x` is `(rO − rB) · x` more than that of `⟨B + x, O − x, S⟩`
(art. 5.2 lid 2, 5.24 lid 1). -/
theorem peildatumarbitrage_rendement (p : Parameters) (s : Situatie)
    (hr : p.rendementBanktegoeden ≤ p.rendementOverigeBezittingen) (B O S x : Euro) (hx : 0 ≤ x)
    (hR : 0 < rendement p s ⟨B + x, O - x, S⟩) :
    rendement p s (naPeildatumarbitrage ⟨B + x, O - x, S⟩
        { omgezetInBanktegoeden := x, hoogsteOverigeBezittingenNa := O,
          laagsteBanktegoedenNa := B, laagsteSchuldenNa := S }) -
        rendement p s ⟨B + x, O - x, S⟩ =
      (p.rendementOverigeBezittingen - p.rendementBanktegoeden) * x := by
  have h := peildatumarbitrage_heen_en_terug B O S x 0 O B S hx le_rfl le_rfl le_rfl le_rfl
  simp only [add_zero] at h
  rw [h]
  simp only [rendement, schuldenInAanmerking] at hR ⊢
  have hX := (lt_max_iff.mp hR).resolve_left (lt_irrefl _)
  have := mul_nonneg (sub_nonneg.mpr hr) hx
  rw [max_eq_right hX.le, max_eq_right (by nlinarith)]
  ring

/-! ## 7. The exemptions in the tegenbewijsregeling (art. 5.31a to 5.32a) -/

/-- If you have no cash, green investments, old capital insurance or death-cover insurance, the
exemptions of the tegenbewijsregeling change nothing in your actual return.
Exact claim: `werkelijkRendementMetVrijstellingen q s { overig := i } = werkelijkRendement i`
(art. 5.26, 5.31a to 5.32a). -/
theorem werkelijkRendementMetVrijstellingen_zonder (q : Vrijstellingen) (s : Situatie)
    (i : WerkelijkRendementInvoer) :
    werkelijkRendementMetVrijstellingen q s { overig := i } = werkelijkRendement i := by
  have h0 : werkelijkRendement {} = 0 := by
    norm_num [werkelijkRendement, vermogensaanwas]
  have hn (L : Euro) : werkelijkRendementNaarRato L 0 0 = 0 := by
    unfold werkelijkRendementNaarRato
    split_ifs <;> simp
  simp only [werkelijkRendementMetVrijstellingen, werkelijkRendementContantGeld,
    werkelijkRendementGroeneBeleggingen, werkelijkRendementKapitaalverzekering, h0, hn,
    List.map_nil, List.sum_nil, add_zero]

/-- In the tegenbewijsregeling the exemptions for cash, green investments and old capital insurance
have no cliff: at the exempt amount nothing of the actual return counts, and just above it only a
small share does.
Exact claim: for an amount `L > 0`, an actual return `W` and a value `v > L` at the start of the
year, `naarRato L L W = 0`, `naarRato L v W = W · (v − L) / v`, and
`|naarRato L v W| ≤ |W| · (v − L) / L` (art. 5.31b lid 1, 5.32 lid 1, 5.32a lid 1). -/
theorem naarRato_geen_klif (L W : Euro) (hL : 0 < L) :
    werkelijkRendementNaarRato L L W = 0 ∧
      (∀ v : Euro, L < v → werkelijkRendementNaarRato L v W = W * (v - L) / v) ∧
      ∀ v : Euro, L < v → |werkelijkRendementNaarRato L v W| ≤ |W| * (v - L) / L := by
  have hgen (v : Euro) (hv : L < v) :
      werkelijkRendementNaarRato L v W = W * (v - L) / v := by
    have hv0 : v ≠ 0 := (hL.trans hv).ne'
    unfold werkelijkRendementNaarRato
    rw [ite_eq_right (not_le.mpr hv)]
    field_simp
  refine ⟨?_, hgen, fun v hv => ?_⟩
  · unfold werkelijkRendementNaarRato
    exact ite_eq_left le_rfl
  · rw [hgen v hv, abs_div, abs_mul, abs_of_pos (sub_pos.mpr hv), abs_of_pos (hL.trans hv)]
    exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg W) (sub_pos.mpr hv).le) hL hv.le

/-- Death-cover insurance is all or nothing in the tegenbewijsregeling too: if your policies
together were worth at most € 8.904 at the start of 2026, none of their return counts, and if they
were worth more and insure more than € 8.904 per person, all of it does.
Exact claim: for a list of one holder and `L` the amount of art. 5.10 a, the counted return is 0 if
every insured capital is `≤ L`, 0 if the values at the start of the year add up to at most `L`, and
the sum of all returns if every insured capital is `> L` and the values add up to more than `L`
(art. 5.31a). -/
theorem uitvaartverzekering_tegenbewijs_klif (q : Vrijstellingen)
    (l : List (Euro × WerkelijkRendementInvoer)) :
    ((∀ u ∈ l, u.1 ≤ q.uitvaartverzekering) → werkelijkRendementUitvaartverzekering q l = 0) ∧
    ((l.map (fun u => u.2.saldoBegin)).sum ≤ q.uitvaartverzekering →
      werkelijkRendementUitvaartverzekering q l = 0) ∧
    ((∀ u ∈ l, q.uitvaartverzekering < u.1) →
      q.uitvaartverzekering < (l.map (fun u => u.2.saldoBegin)).sum →
      werkelijkRendementUitvaartverzekering q l =
        (l.map (fun u => werkelijkRendement u.2)).sum) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · have hf : l.filter (fun u => decide (q.uitvaartverzekering < u.1)) = [] :=
      List.filter_eq_nil_iff.mpr fun u hu => by simpa using h u hu
    simp [werkelijkRendementUitvaartverzekering, hf]
  · unfold werkelijkRendementUitvaartverzekering
    exact ite_eq_left h
  · have hf : l.filter (fun u => decide (q.uitvaartverzekering < u.1)) = l :=
      List.filter_eq_self.mpr fun u hu => by simpa using h1 u hu
    unfold werkelijkRendementUitvaartverzekering
    rw [hf]
    exact ite_eq_right (not_le.mpr h2)

end NlTax.Theorems.Box3Vrijstellingen
