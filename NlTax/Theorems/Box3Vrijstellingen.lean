import NlTax.Box3.Forfaitair
import NlTax.Box3.Tegenbewijs
import NlTax.Heffingskortingen

/-!
# Theorems: box 3 exemptions, let-dwelling valuation and peildatumarbitrage (2026)

Results about the exemptions with an amount (Wet IB 2001 art. 5.10 a and d, 5.13, Invoeringswet
IB 2001 onderdeel AN, with art. 8.19 and 2.17 lid 2), their counterparts in the
tegenbewijsregeling (art. 5.31a to 5.32a), the valuation rules of UB IB 2001 art. 17a lid 4 and 6
and 17b, and peildatumarbitrage (art. 5.24). General theorems take any parameters with the sign
conditions they need. The 2026 statements hold for both `p2026Wettekst` (1,37%) and
`p2026Voorlopig` (1,28%): the percentage that matters in most of them is the 6% for overige
bezittingen, which both share.

## In this file
1. Without exempt items, `naVrijstellingen` changes nothing.
2. Art. 5.10 a is a cliff: one euro more policy value makes the whole policy taxable, and the test
   is made per holder.
3. Art. 5.13: the green exemption comes off the overige bezittingen first, so it lowers the
   rendement by 6% of the exempt amount.
4. Art. 8.19 and 2.17 lid 2: the size of the green korting and its split between partners.
5. UB IB 2001 art. 17a lid 6 is a cliff at exactly 10%; art. 17a lid 4 and 17b in examples.
6. Art. 5.24: a round trip around 1 January is undone exactly, so it changes nothing.
7. The tegenbewijsregeling: art. 5.31b, 5.32 and 5.32a have no cliff, art. 5.31a has one.

## Findings
* The Belastingdienst words the test of art. 17a lid 6 as «10% of meer lager»; the statute says
  the table value is «ten minste 10% hoger». With a table value of € 270.000 and a market value of
  € 244.000 the statute gives € 244.000 and the Belastingdienst's wording € 270.000
  (`marktwaardeplafond_strenger_bij_belastingdienst`).

## Open legal questions
The readings behind these results (the sum of art. 5.10 a, 2°; borrowed money in art. 5.24 lid 2;
the 10% test of art. 17a lid 6) are listed in `NlTax.Box3.Forfaitair`.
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
counted death-cover insurance to the overige bezittingen (non-negative exemption amounts). -/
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

/-- With only overige bezittingen `O` (no bank, debts up to the threshold), effective percentage
times grondslag is `rO · (O − H)`, for `rO ≥ 0`, `0 ≤ H ≤ O` (art. 5.2 lid 1, 2 and 5). For a
single person this is the voordeel; for partners the joint benefit they split. -/
lemma deemed_only_other_assets (p : Parameters) (s : Situatie)
    (hrO : 0 ≤ p.rendementOverigeBezittingen) (O S : Euro)
    (hH : 0 ≤ heffingvrijVermogenVan p s) (hO : heffingvrijVermogenVan p s ≤ O)
    (hS : S ≤ schuldendrempelVan p s) :
    effectiefRendementspercentage p s ⟨0, O, S⟩ * grondslagSparenEnBeleggen p s ⟨0, O, S⟩ =
      p.rendementOverigeBezittingen * (O - heffingvrijVermogenVan p s) := by
  have hK : schuldenInAanmerking p s ⟨0, O, S⟩ = 0 := max_eq_left (by simp only; linarith)
  have hG : rendementsgrondslag p s ⟨0, O, S⟩ = O := by
    simp only [rendementsgrondslag, hK]
    ring
  have hR : rendement p s ⟨0, O, S⟩ = p.rendementOverigeBezittingen * O := by
    simp only [rendement, hK, mul_zero, zero_add, sub_zero]
    exact max_eq_right (mul_nonneg hrO (hH.trans hO))
  have hg : grondslagSparenEnBeleggen p s ⟨0, O, S⟩ = O - heffingvrijVermogenVan p s := by
    simp only [grondslagSparenEnBeleggen, voorZoverMeerDan, hG]
    exact max_eq_right (by linarith)
  simp only [effectiefRendementspercentage, hR, hG, hg]
  rcases eq_or_lt_of_le (hH.trans hO) with h0 | h0
  · rw [← h0]
    have : heffingvrijVermogenVan p s = 0 := le_antisymm (h0 ▸ hO) hH
    rw [this]
    ring
  · field_simp

/-- The single-person form of `deemed_only_other_assets`: `voordeel ⟨0, O, S⟩ = rO · (O − H)`. -/
lemma voordeel_only_other_assets (p : Parameters) (hrO : 0 ≤ p.rendementOverigeBezittingen)
    (O S : Euro) (hH : 0 ≤ p.heffingvrijVermogen) (hO : p.heffingvrijVermogen ≤ O)
    (hS : S ≤ p.schuldendrempel) :
    voordeelUitSparenEnBeleggen p ⟨0, O, S⟩ =
      p.rendementOverigeBezittingen * (O - p.heffingvrijVermogen) :=
  deemed_only_other_assets p .zonderPartner hrO O S hH hO hS

/-- The market value `m` counts when the table value `X` is at least `m + 10% · m` (UB IB 2001
art. 17a lid 6). -/
lemma marktwaardeplafond_some (X m : Euro) :
    marktwaardeplafond X (some m) = if m + pct 10 * m ≤ X then m else X := rfl

/-! ## 1. Without exempt items -/

/-- Without cash, death-cover insurance, old capital insurance or green investments, the exemption
step changes nothing, so wealth after exemptions can be passed straight to the forfait.
For non-negative exemption amounts (as in 2025 and 2026):
`naVrijstellingen q s {B, O, S} = ⟨B, O, S⟩` (art. 5.10 a and d, 5.13). -/
theorem naVrijstellingen_zonder_vrijgestelde_bestanddelen (q : Vrijstellingen) (s : Situatie)
    (hc : 0 ≤ contantGeldVrijstellingVan q s) (hg : 0 ≤ groeneVrijstellingVan q s)
    (hk : 0 ≤ kapitaalverzekeringVrijstellingVan q s) (B O S : Euro) :
    naVrijstellingen q s { banktegoeden := B, overigeBezittingen := O, schulden := S } =
      ⟨B, O, S⟩ := by
  have := naVrijstellingen_uitvaart q s hc hg hk B O S []
  simp only [uitvaartverzekeringenInAanmerking, List.map_nil, List.sum_nil, add_zero] at this
  exact this

/-! ## 2. Art. 5.10 a: all or nothing at € 8.904 -/

/-- Death-cover insurance is all or nothing: for a holder of one policy with insured capital above
the amount, a policy worth exactly the amount counts as nil and a policy worth any amount more
counts in full; policies with insured capital up to the amount never count.
For `L` the amount of art. 5.10 a (€ 8.904 in 2026), `L < K` and `ε > 0`:
`counted [⟨K, L⟩] = 0`, `counted [⟨K, L + ε⟩] = L + ε`, and `counted l = 0` for every list `l`
of one holder whose entries all have insured capital `≤ L` (art. 5.10 a, 1° and 2°). -/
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

/-- The € 8.904 test on value is made per holder, not per policy: when the insured capital on every
insured person is above the amount, the values of all the holder's policies are added up, and the
total counts either not at all or in full.
For a list `l` of one holder with `L < verzekerdKapitaal` in every entry and `W = Σ waarde`:
`counted l = if W ≤ L then 0 else W` (art. 5.10 a, 2°: «de som van de waarde van die rechten per
persoon»). -/
theorem uitvaartverzekering_per_persoon (q : Vrijstellingen) (l : List Uitvaartverzekering)
    (hl : ∀ u ∈ l, q.uitvaartverzekering < u.verzekerdKapitaal) :
    uitvaartverzekeringInAanmerking q l =
      if (l.map Uitvaartverzekering.waarde).sum ≤ q.uitvaartverzekering then 0
      else (l.map Uitvaartverzekering.waarde).sum := by
  have hf : l.filter (fun u => decide (q.uitvaartverzekering < u.verzekerdKapitaal)) = l :=
    List.filter_eq_self.mpr fun u hu => by simpa using hl u hu
  simp only [uitvaartverzekeringInAanmerking, hf]

/-- In 2026 two funeral policies, each worth € 5.000 with € 10.000 insured on two different people,
are exempt when two people hold one each, but count for the full € 10.000 when one person holds
both: each alone stays under € 8.904, together they do not (art. 5.10 a, 2°; own example). -/
theorem uitvaartverzekering_per_persoon_2026 :
    uitvaartverzekeringInAanmerking vrijstellingen2026 [⟨10000, 5000⟩] = 0 ∧
    uitvaartverzekeringenInAanmerking vrijstellingen2026 [[⟨10000, 5000⟩], [⟨10000, 5000⟩]] = 0 ∧
    uitvaartverzekeringenInAanmerking vrijstellingen2026 [[⟨10000, 5000⟩, ⟨10000, 5000⟩]] =
      10000 := by
  decide +kernel

/-- The 5.10 a cliff in the deemed benefit: for a single person whose other wealth is overige
bezittingen above the heffingvrij vermogen, a policy (insured capital above the amount) worth just
over the amount raises the voordeel by the overige-bezittingen percentage of its WHOLE value.
For `rO ≥ 0`, `0 ≤ H ≤ O`, `S ≤ drempel`, non-negative exemption amounts, `L < K` and
`W₀ ≤ L < W₁`: `voordeel(policy ⟨K, W₁⟩) − voordeel(policy ⟨K, W₀⟩) = rO · W₁`, with no bank,
cash, green investments or old capital insurance (art. 5.2 lid 1 and 2, 5.10 a). -/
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

/-- In 2026 one euro more policy value, from € 8.904 to € 8.905 (insured capital above € 8.904),
raises the deemed benefit by € 534,30 and the box 3 tax by € 192,348 for every single person whose
other wealth is overige bezittingen of at least € 59.357 with debts up to € 3.800, under both 2026
parameter sets.
`voordeel([[⟨K, 8.905⟩]]) − voordeel([[⟨K, 8.904⟩]]) = 5.343 / 10` and the tax difference is
`48.087 / 250` (art. 2.13, 5.2, 5.10 a). -/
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

/-! ## 3. Art. 5.13: the green exemption comes off the overige bezittingen first -/

/-- The order of art. 5.13 lid 2 does not change how much is exempt, only what it comes off: the
exempt amount is the smaller of all green investments and the exemption.
For green deposits `gB ≥ 0`: `vrijgesteld = min (gO + gB) L` (art. 5.13 lid 1 and 2). -/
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

/-- While your green overige bezittingen cover the whole green exemption, the exemption lowers your
rendement by the overige-bezittingen percentage of the exempt amount; taken off the green bank
deposits instead, it would lower it by only the bank percentage.
With `b`, `o` the wealth with all green investments counted and `L` the exemption, for
`0 ≤ L ≤ gO`, `0 ≤ gB`, `rB ≤ rO`, `rO ≥ 0` and a positive rendement after the exemption:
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

/-- With only overige bezittingen, the green exemption lowers the deemed benefit by the
overige-bezittingen percentage of the exempt amount, while the green investments cover it and the
rest stays above the heffingvrij vermogen.
For `rO ≥ 0`, `0 ≤ L ≤ gO`, `0 ≤ H ≤ O + gO − L` and `S ≤ drempel` (amounts of the situation),
with `O` the other and `gO` the green overige bezittingen: `effectief · grondslag` after the
exemption equals that of `⟨0, O + gO, S⟩` minus `rO · L` (art. 5.2 lid 1, 2 and 5, 5.13). For a
single person this is the voordeel; for partners the joint benefit they split. -/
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
  rw [hv, deemed_only_other_assets p s hrO _ S hH hHO hS,
    deemed_only_other_assets p s hrO _ S hH (by linarith) hS]
  ring

/-- In 2026 the green exemption saves a single person whose box 3 wealth is only overige bezittingen
€ 1.602,90 of deemed benefit and € 577,044 of box 3 tax, and full-year partners € 3.205,80 of joint
deemed benefit, under both 2026 parameter sets (6% of € 26.715 and of € 53.430).
This holds when the green investments are at least the exemption (€ 26.715; partners € 53.430),
what is left is at least the heffingvrij vermogen (€ 59.357; partners € 118.714) and the debts are
up to the threshold (€ 3.800; partners € 7.600) (art. 2.13, 5.2, 5.13). -/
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

/-! ## 4. The korting voor groene beleggingen (art. 8.19) and its split (art. 2.17 lid 2) -/

/-- In 2026 the korting voor groene beleggingen is at most € 26,715 for a person without a
full-year partner and € 53,43 for full-year partners together, reached when the green investments
are at least the exemption.
`0,1% · vrijgesteld ≤ 0,1% · 26.715`, with equality when `gO + gB ≥ 26.715` (partners 53.430)
(art. 5.13 lid 1, 8.19 lid 2). -/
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

/-- Whichever rule of art. 2.17 lid 2 applies, the two partners' shares of the joint green korting
add up to one: none of it is lost or counted twice.
For any joint grondslag `G`, shares `a` and `1 − a`, verzamelinkomens `x` and `y` and any answer
to who is older: `aandeel(a, G, x, y, o) + aandeel(1 − a, G, y, x, ¬o) = 1` (art. 2.17 lid 2,
second to fourth sentence). -/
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

/-! ## 5. Valuation of a let dwelling: UB IB 2001 art. 17a lid 4 and 6, 17b -/

/-- Art. 17a lid 6 is a cliff at exactly 10%: at a market value of 10/11 of the table value the
market value counts, and any amount more makes the full table value count, a jump of 1/11 of the
table value.
For a table value `X` (WOZ value times leegwaarderatio) and any `ε > 0`:
`cap X (10/11 · X) = 10/11 · X`, `cap X (10/11 · X + ε) = X`, difference `X / 11`
(UB IB 2001 art. 17a lid 6: «ten minste 10% hoger»). -/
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

/-- The 17a lid 6 cliff in the deemed benefit: for a single person with only overige bezittingen,
a market value in let state that rises by any amount from 10/11 of the table value raises the
voordeel by the overige-bezittingen percentage of 1/11 of the table value.
For `rO ≥ 0`, `0 ≤ H ≤ O + 10/11 · X`, `S ≤ drempel`, other overige bezittingen `O`, table value
`X > 0` and `ε > 0`, with `c(m) = cap X m`: `voordeel ⟨0, O + c(10/11·X + ε), S⟩ −
voordeel ⟨0, O + c(10/11·X), S⟩ = rO · X / 11` (art. 5.2; UB IB 2001 art. 17a lid 6). -/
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

/-- In 2026, for a let home with a WOZ value of € 300.000 and a yearly rent of € 10.500 (3,5%, so
a table value of 90% or € 270.000), a market value in let state of € 245.454 counts as € 245.454
and a market value of € 245.455 as € 270.000: one euro more market value raises the box 3 value by
€ 24.546. For an owner with no other box 3 wealth this raises the deemed benefit by € 1.472,76
(36.819 / 25) and the box 3 tax by € 530,19 (331.371 / 625) under both 2026 parameter sets
(art. 2.13, 5.2, 5.20 lid 3; UB IB 2001 art. 17a lid 1, 2 and 6). -/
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

/-- FINDING: the Belastingdienst's wording of the market-value cap is stricter than the statute.
The Belastingdienst writes that the market value must be «10% of meer lager» than the table value
(Fiscale informatie 2026, 13.3.2.5), which is `m ≤ 90% · X`; art. 17a lid 6 UB IB 2001 says the
table value must be «ten minste 10% hoger», which is `X ≥ 110% · m`. For every table value `X > 0`
and market value `m` with `90% · X < m ≤ X / 1,1` the statute lets the market value count and the
Belastingdienst's wording does not: with a table value of € 270.000 and a market value of
€ 244.000 the statute gives € 244.000, the Belastingdienst's wording € 270.000. -/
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

/-- The € 20.000 reduction of art. 17a lid 4 can also raise the leegwaarderatio: for a let
apartment that cannot be sold on its own, WOZ value € 220.000 and yearly rent € 10.500, it lowers
the value from € 209.000 (4,77% rent, ratio 95%) to € 200.000 (5,25% rent on € 200.000, ratio
100%), that is by € 9.000 and not by 95% of € 20.000.
The canon of a building (€ 2.000 a year) with four such apartments of equal WOZ value (€ 250.000,
lowered to € 230.000) gives each € 500 a year, valued at twenty times that, € 10.000, instead of
the seventeen times, € 8.500, of the ordinary rule (UB IB 2001 art. 17a lid 4, 17b; own
arithmetic, not an official example). -/
theorem nietZelfstandig_2026 :
    waardeVerhuurdeWoningUB 220000 10500 false none = 209000 ∧
    waardeVerhuurdeWoningUB 220000 10500 true none = 200000 ∧
    waardeErfpachtcanonNietZelfstandig 2000 (250000 - verlagingNietZelfstandigeWoning)
        (4 * (250000 - verlagingNietZelfstandigeWoning)) = 10000 ∧
    waardeErfpachtcanon (2000 / 4) = 8500 := by
  decide +kernel

/-! ## 6. Art. 5.24: a round trip around 1 January is undone -/

/-- Moving money from overige bezittingen to the bank just before 1 January and back within the
period, and borrowing into the bank just before and repaying within the period, leaves the wealth
for box 3 exactly as if nothing had happened, when there are no business reasons.
From `⟨B, O, S⟩`, move `x ≥ 0` to the bank and borrow `y ≥ 0` into it, so the peildatum shows
`⟨B + x + y, O − x, S + y⟩`. If afterwards, in the period, the overige bezittingen reach at least
`O`, the bank falls to at most `B` and the debts to at most `S`, then
`naPeildatumarbitrage … = ⟨B, O, S⟩` (art. 5.24 lid 1 and 2). -/
theorem peildatumarbitrage_heen_en_terug (B O S x y hoogste laagste laagsteS : Euro)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : O ≤ hoogste) (h2 : laagste ≤ B) (h3 : laagsteS ≤ S) :
    naPeildatumarbitrage ⟨B + x + y, O - x, S + y⟩ ⟨x, hoogste, laagste, y, laagsteS, false⟩ =
      ⟨B, O, S⟩ := by
  have c1 : arbitrageCorrectieOverigeBezittingen ⟨B + x + y, O - x, S + y⟩
      ⟨x, hoogste, laagste, y, laagsteS, false⟩ = x := by
    simp only [arbitrageCorrectieOverigeBezittingen, Bool.false_eq_true, ite_false]
    rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right hx]
  have c2 : arbitrageCorrectieSchulden ⟨B + x + y, O - x, S + y⟩
      ⟨x, hoogste, laagste, y, laagsteS, false⟩ = y := by
    simp only [arbitrageCorrectieSchulden, Bool.false_eq_true, ite_false]
    rw [min_eq_left (by linarith), max_eq_right hy]
  simp only [naPeildatumarbitrage, c1, c2, Vermogen.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- So the round trip changes nothing in the deemed benefit: under any parameters the voordeel
after the art. 5.24 correction is that of the wealth without the moves, for a single person and for
a partner with any share `a` (art. 5.2, 5.24 lid 1 and 2). -/
theorem peildatumarbitrage_neutraal (p : Parameters) (B O S x y hoogste laagste laagsteS : Euro)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : O ≤ hoogste) (h2 : laagste ≤ B) (h3 : laagsteS ≤ S) :
    voordeelUitSparenEnBeleggen p (naPeildatumarbitrage ⟨B + x + y, O - x, S + y⟩
        ⟨x, hoogste, laagste, y, laagsteS, false⟩) = voordeelUitSparenEnBeleggen p ⟨B, O, S⟩ ∧
      ∀ a : ℚ, voordeelUitSparenEnBeleggenPartner p (naPeildatumarbitrage
          ⟨B + x + y, O - x, S + y⟩ ⟨x, hoogste, laagste, y, laagsteS, false⟩) a =
        voordeelUitSparenEnBeleggenPartner p ⟨B, O, S⟩ a := by
  rw [peildatumarbitrage_heen_en_terug B O S x y hoogste laagste laagsteS hx hy h1 h2 h3]
  exact ⟨rfl, fun _ => rfl⟩

/-- When only part of the move is reversed, only that part is undone: sell `x` of overige
bezittingen before 1 January and buy back `r ≤ x` after it, and the correction is exactly `r`.
From `⟨B, O, S⟩`, with no business reasons and no loan: the peildatum `⟨B + x, O − x, S⟩` is
corrected to `⟨B + x − r, O − x + r, S⟩` (art. 5.24 lid 1, «voor zover»; the Belastingdienst
example with € 90.000 bought back, Fiscale informatie 2025, 32). -/
theorem peildatumarbitrage_gedeeltelijk (B O S x r : Euro) (hr0 : 0 ≤ r) (hr : r ≤ x) :
    arbitrageCorrectieOverigeBezittingen ⟨B + x, O - x, S⟩
        ⟨x, O - x + r, B + x - r, 0, S, false⟩ = r ∧
      naPeildatumarbitrage ⟨B + x, O - x, S⟩ ⟨x, O - x + r, B + x - r, 0, S, false⟩ =
        ⟨B + x - r, O - x + r, S⟩ := by
  have c1 : arbitrageCorrectieOverigeBezittingen ⟨B + x, O - x, S⟩
      ⟨x, O - x + r, B + x - r, 0, S, false⟩ = r := by
    simp only [arbitrageCorrectieOverigeBezittingen, Bool.false_eq_true, ite_false]
    have e1 : O - x + r - (O - x) = r := by ring
    have e2 : B + x - (B + x - r) = r := by ring
    rw [e1, e2, min_self, min_eq_right hr, max_eq_right hr0]
  have c2 : arbitrageCorrectieSchulden ⟨B + x, O - x, S⟩
      ⟨x, O - x + r, B + x - r, 0, S, false⟩ = 0 := by
    simp only [arbitrageCorrectieSchulden, Bool.false_eq_true, ite_false, sub_self, min_self,
      max_self]
  exact ⟨c1, by simp [naPeildatumarbitrage, c1, c2]⟩

/-- With business reasons shown, art. 5.24 corrects nothing: the wealth on the peildatum stands as
it is (art. 5.24 lid 1 and 2, last sentence). -/
theorem peildatumarbitrage_zakelijk (v : Vermogen) (a : Peildatumarbitrage)
    (h : a.zakelijkeOverwegingen = true) : naPeildatumarbitrage v a = v := by
  simp only [naPeildatumarbitrage, arbitrageCorrectieOverigeBezittingen, arbitrageCorrectieSchulden,
    h, ite_true, sub_zero, add_zero]

/-- Without art. 5.24 the round trip of lid 1 would lower the rendement by exactly the difference
between the overige-bezittingen and the bank percentage times the amount moved; the correction
puts that back.
For `rB ≤ rO`, `x ≥ 0` and a positive rendement on the peildatum: the rendement after the
correction of a full round trip of `x` is `(rO − rB) · x` more than that of `⟨B + x, O − x, S⟩`
(art. 5.2 lid 2, 5.24 lid 1). In 2026 that is 4,63% (1,37%) or 4,72% (1,28%) of the amount. -/
theorem peildatumarbitrage_rendement (p : Parameters) (s : Situatie)
    (hr : p.rendementBanktegoeden ≤ p.rendementOverigeBezittingen) (B O S x : Euro) (hx : 0 ≤ x)
    (hR : 0 < rendement p s ⟨B + x, O - x, S⟩) :
    rendement p s (naPeildatumarbitrage ⟨B + x, O - x, S⟩ ⟨x, O, B, 0, S, false⟩) -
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

/-- With no cash, green investments, old capital insurance or death-cover insurance, the actual
return with exemptions is the plain actual return.
`werkelijkRendementMetVrijstellingen q s { overig := i } = werkelijkRendement i` (art. 5.26,
5.31a to 5.32a). -/
theorem werkelijkRendementMetVrijstellingen_zonder (q : Vrijstellingen) (s : Situatie)
    (i : WerkelijkRendementInvoer) :
    werkelijkRendementMetVrijstellingen q s { overig := i } = werkelijkRendement i := by
  have h0 : werkelijkRendement ⟨0, 0, 0, 0, 0, 0⟩ = 0 := by
    norm_num [werkelijkRendement, vermogensaanwas]
  have hn (L : Euro) : werkelijkRendementNaarRato L 0 0 = 0 := by
    unfold werkelijkRendementNaarRato
    split_ifs <;> simp
  simp only [werkelijkRendementMetVrijstellingen, werkelijkRendementContantGeld,
    werkelijkRendementGroeneBeleggingen, werkelijkRendementKapitaalverzekering, h0, hn,
    List.map_nil, List.sum_nil, add_zero]

/-- The pro-rata exemptions of the tegenbewijsregeling have no cliff: at the amount nothing of the
actual return counts, and just above it only a share that shrinks to nil with the excess.
For an amount `L > 0`, an actual return `W` and a value `v > L` at the start of the year:
`naarRato L L W = 0`, `naarRato L v W = W · (v − L) / v`, and so
`|naarRato L v W| ≤ |W| · (v − L) / L` (art. 5.31b lid 1, 5.32 lid 1, 5.32a lid 1). `L > 0` is
needed: with an amount of nil the whole return counts from the first euro. -/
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

/-- Death-cover insurance is all or nothing in the tegenbewijsregeling too: when the insured capital
on every insured person is above the amount, one holder's rights worth up to the amount together at
the start of the year leave their whole actual return out, and rights worth any amount more bring
the whole return in; with insured capital up to the amount nothing counts.
For a list `l` of one holder and `L` the amount of art. 5.10 a: 0 if every sum insured is `≤ L`;
0 if `Σ saldoBegin ≤ L`; `Σ werkelijkRendement` if every sum insured is `> L` and
`Σ saldoBegin > L` (art. 5.31a). -/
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
