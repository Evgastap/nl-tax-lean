import NlTax.Box3.WerkelijkRendement

/-!
# Theorems: partners, the 90% letting cliff, small cash and the added rules of the future box 3

**Not law in force.** The Wet werkelijk rendement box 3 (Kamerstuk 36 748), its novelle (37 053)
and the rate table of Belastingplan 2027 art. LXIA (37 022) were adopted by the Eerste Kamer on
15 December 2026 and are not in the Staatsblad; the intended start is 1 January 2029. Article
numbers are those of the Wet IB 2001 as these texts renumber them.

Facts about `NlTax.WerkelijkRendement` with the adopted parameters `pAangenomen`: heffingsvrij
resultaat € 1.800 per person (art. 5.40), € 3.600 for partners together (5.2 lid 3), loss
threshold € 500 (5.65), the table of art. 2.13: 35,5% up to € 60.000 and 38,5% above. The tax uses
the module's reading that a negative taxable income costs nil (`belasting`). No personal deduction
(6.2) is taken into account anywhere in this file.

Sections
1. Partners (`jaarPartners`, art. 5.2 lid 2-3, 2.17 lid 2). The joint allowance is € 3.600 and
   the two shares add up to the joint income. For one year without carried losses, the tax of two
   singles minus the tax of the couple is, exactly,
   `35,5% · (x + y − G) + 3% · (f x + f y − f (a·G) − f ((1 − a)·G))`, with `x`, `y` the singles'
   taxable amounts `max 0 (r − 1.800)`, `G = max 0 (rB + rP − 3.600)` the couple's,
   `f z = max 0 (z − 60.000)` and `a` the share chosen. So:
   * with the 50/50 default the couple never pays more than two singles;
   * the couple pays less exactly when the allowance and offsets it pools (`x + y − G`, taxed at
     35,5%) plus the singles' excess over € 60.000 outweigh the excess over € 60.000 its split
     creates (taxed at 3%), and more exactly in the reverse case;
   * with both results between € 1.800 and € 61.800 the couple pays more exactly when one share
     goes above € 60.000, by 3% of the excess (€ 1.692 more when two results of € 60.000 are put on
     one partner);
   * with both results above € 1.800 and a 50/50 split, the couple saves only when the two
     taxable amounts lie on different sides of € 60.000, by 3% of the smaller distance;
   * a partner with a result below € 1.800 passes the unused allowance: in the first bracket the
     couple saves 35,5% of (1.800 − that result), whatever the split.
2. The 90% letting cliff (5.15 lid 2 a with the MvT's 90%): 328 let days of 365 count as let, 327
   do not. One day less at the same rent switches the property from that rent to the 3,35%
   vastgoedbijtelling: the result jumps by `max 0 (3,35% · W − rent)`, universally; € 7.400 and
   € 2.627 of tax for a home of € 400.000 let for € 6.000.
3. Small cash (5.56 d): no asset up to the exempt amount, euro for euro above it, no cliff; partners
   have exactly twice the amount. In the yearly accrual the exemption only counts when the cash is
   below the amount at the start or end of the year.
4. Added rules: the loss of a deceased partner (5.67 lid 3), the verzamelinkomen (2.18 as amended)
   that counts box 3 income before losses, deemed disposals (5.31, 5.37 lid 1) and exercised
   options (5.29 lid 1).

Findings
* The partner comparison is for the tax of one year without carried losses. A partner with a
  negative result loses, as a couple, the loss a single would carry forward (the offset is part of
  `x + y − G`); over several years the comparison can turn. With personal carried losses the 50/50
  default can cost tax that two singles would not pay, because half of the joint income goes to the
  partner without losses (`met_verliezen_kan_helft_meer_kosten`).
* The start-year cash amounts are not the 2026 amounts: art. VI lid 2 takes the 5.10 d amounts of
  the day before the start and art. 10.1 then indexes them, so `contantGeldBedragenArtVI2026`
  (€ 672 / € 1.344) is the statute text in force in 2026, not the start-year law. The
  Belastingdienst already prints € 683 / € 1.366 for 2027 (Fiscale informatie 2027).
-/

namespace NlTax.Theorems.WerkelijkRendementExtra

open NlTax NlTax.WerkelijkRendement

/-! ## 0. Helpers -/

/-- Your box 3 tax under the adopted table is 35,5% of your positive taxable income plus another
3% of the part above € 60.000.
`belasting pAangenomen x = 35,5% · max 0 x + 3% · max 0 (x − 60.000)` (art. 2.13, BP 2027
art. LXIA; nil floor of the module). -/
theorem belasting_eq (x : Euro) :
    belasting pAangenomen x = pct 35.5 * max 0 x + pct 3 * max 0 (x - 60000) := by
  simp only [belasting, tabel, pAangenomen, tariefAangenomen, pct]
  simp only [max_def]
  split_ifs <;> linarith

/-- Taking the positive part first changes nothing above a non-negative bound.
`0 ≤ k → max 0 (max 0 u − k) = max 0 (u − k)`. -/
theorem max_zero_max_zero_sub {u k : Euro} (hk : 0 ≤ k) : max 0 (max 0 u - k) = max 0 (u - k) := by
  simp only [max_def]
  split_ifs <;> linarith

/-- A single person's tax of a year with result `r` and carried losses `c ≥ 0` is the table on
`r − 1.800 − c`.
`0 ≤ c → (jaar pAangenomen ⟨c⟩ r).1 = belasting pAangenomen (r − 1.800 − c)` (art. 5.2 lid 1, 5.1,
5.67 lid 1, 2.13). -/
theorem jaar_belasting {c : Euro} (hc : 0 ≤ c) (r : Euro) :
    (jaar pAangenomen ⟨c⟩ r).1 = belasting pAangenomen (r - 1800 - c) := by
  simp only [jaar, jaarInkomen, belasting, belastbaarInkomen, verrekendVerlies, inkomen,
    verminderdTotNihil, sub_zero]
  have h : pAangenomen.heffingsvrijResultaat = 1800 := rfl
  rw [h]
  congr 1
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- A single person without carried losses pays 35,5% of the result above € 1.800 plus 3% of the
result above € 61.800.
`(jaar pAangenomen ⟨0⟩ r).1 = 35,5% · max 0 (r − 1.800) + 3% · max 0 (r − 61.800)` (art. 5.2
lid 1, 5.40, 2.13). -/
theorem jaar_alleen (r : Euro) :
    (jaar pAangenomen ⟨0⟩ r).1 = pct 35.5 * max 0 (r - 1800) + pct 3 * max 0 (r - 61800) := by
  rw [jaar_belasting le_rfl, belasting_eq]
  congr 2 <;> ring_nf

/-! ## 1. Partners -/

/-- Partners share an allowance of € 3.600: a positive joint result is reduced by € 3.600 (not below
nil), a joint result of nil or less is not reduced at all.
`gezamenlijkInkomenVoorAftrek pAangenomen rB rP = if 0 < rB + rP then max 0 (rB + rP − 3.600)
else rB + rP` (art. 5.2 lid 3, 5.40: 2 × € 1.800). -/
theorem gezamenlijk_heffingsvrij_3600 (rB rP : Euro) :
    gezamenlijkInkomenVoorAftrek pAangenomen rB rP =
      if 0 < rB + rP then max 0 (rB + rP - 3600) else rB + rP := by
  simp only [gezamenlijkInkomenVoorAftrek, verminderdTotNihil]
  norm_num [pAangenomen]

/-- The joint income is split without loss or gain: the two shares add up to the joint income.
`inkomenPartner g a 0 + inkomenPartner g (1 − a) 0 = g` for every `g` and `a` (art. 5.2 lid 2,
2.17 lid 2). -/
theorem split_telt_op (g a : Euro) : inkomenPartner g a 0 + inkomenPartner g (1 - a) 0 = g := by
  simp only [inkomenPartner]
  ring

/-- Only the positive part of the joint income matters for tax, and it is the joint result above
€ 3.600.
`max 0 (gezamenlijkInkomenVoorAftrek pAangenomen rB rP) = max 0 (rB + rP − 3.600)` (art. 5.2
lid 3). -/
theorem max_zero_gezamenlijk (rB rP : Euro) :
    max 0 (gezamenlijkInkomenVoorAftrek pAangenomen rB rP) = max 0 (rB + rP - 3600) := by
  rw [gezamenlijk_heffingsvrij_3600]
  split_ifs with h
  · exact max_eq_right (le_max_left _ _)
  · rw [max_eq_left (not_lt.mp h), max_eq_left (by linarith [not_lt.mp h])]

/-- Each partner's tax is the table on his share of the joint income less his own carried losses.
For carried losses `cB, cP ≥ 0`: the taxpayer pays `belasting pAangenomen (a · g − cB)` and the
partner `belasting pAangenomen ((1 − a) · g − cP)`, with `g` the joint income of 5.2 lid 3 (art. 5.2
lid 2, 2.17 lid 2, 5.1, 5.67 lid 1, 2.13). -/
theorem jaarPartners_belasting {cB cP : Euro} (hB : 0 ≤ cB) (hP : 0 ≤ cP) (rB rP a : Euro) :
    (jaarPartners pAangenomen ⟨cB⟩ ⟨cP⟩ rB rP a).1.1 =
        belasting pAangenomen (a * gezamenlijkInkomenVoorAftrek pAangenomen rB rP - cB) ∧
      (jaarPartners pAangenomen ⟨cB⟩ ⟨cP⟩ rB rP a).2.1 =
        belasting pAangenomen ((1 - a) * gezamenlijkInkomenVoorAftrek pAangenomen rB rP - cP) := by
  simp only [jaarPartners, jaarInkomen, belasting, belastbaarInkomen, verrekendVerlies,
    inkomenPartner, sub_zero]
  constructor <;> congr 1 <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

/-- A partner's tax on a share `s ≥ 0` of the joint income, without carried losses: 35,5% of the
share of the positive joint income plus 3% of that share above € 60.000. -/
theorem belasting_aandeel {s : Euro} (hs : 0 ≤ s) (rB rP : Euro) :
    belasting pAangenomen (s * gezamenlijkInkomenVoorAftrek pAangenomen rB rP - 0) =
      pct 35.5 * (s * max 0 (rB + rP - 3600)) +
        pct 3 * max 0 (s * max 0 (rB + rP - 3600) - 60000) := by
  have hm : max 0 (s * gezamenlijkInkomenVoorAftrek pAangenomen rB rP) =
      s * max 0 (rB + rP - 3600) := by
    rw [← max_zero_gezamenlijk, mul_max_of_nonneg _ _ hs, mul_zero]
  rw [sub_zero, belasting_eq, hm, ← max_zero_max_zero_sub (by norm_num : (0 : Euro) ≤ 60000), hm]

/-- What two singles pay minus what the same two people pay as partners, in one year without
carried losses, is exactly 35,5% of the allowance and offsets that pooling uses plus 3% of the
difference between the singles' and the couple's income above € 60.000.
For every `rB`, `rP` and share `0 ≤ a ≤ 1`, with `x = max 0 (rB − 1.800)`, `y = max 0 (rP − 1.800)`
and `G = max 0 (rB + rP − 3.600)`:
`(jaar ⟨0⟩ rB).1 + (jaar ⟨0⟩ rP).1 − (couple's two taxes) =
35,5% · (x + y − G) + 3% · (max 0 (rB − 61.800) + max 0 (rP − 61.800) − max 0 (a·G − 60.000)
− max 0 ((1 − a)·G − 60.000))` (art. 5.2 lid 1-3, 2.17 lid 2, 5.40, 2.13). -/
theorem alleenstaanden_min_partners (rB rP : Euro) {a : Euro} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (jaar pAangenomen ⟨0⟩ rB).1 + (jaar pAangenomen ⟨0⟩ rP).1 -
        ((jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).1.1 +
          (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).2.1) =
      pct 35.5 * (max 0 (rB - 1800) + max 0 (rP - 1800) - max 0 (rB + rP - 3600)) +
        pct 3 * (max 0 (rB - 61800) + max 0 (rP - 61800) -
          max 0 (a * max 0 (rB + rP - 3600) - 60000) -
          max 0 ((1 - a) * max 0 (rB + rP - 3600) - 60000)) := by
  obtain ⟨hB, hP⟩ := jaarPartners_belasting le_rfl le_rfl rB rP a
  rw [hB, hP, belasting_aandeel ha0, belasting_aandeel (by linarith), jaar_alleen, jaar_alleen]
  ring

/-- Pooling never uses more than the two separate allowances: the couple's taxable amount is at
most the sum of the singles' taxable amounts.
`max 0 (rB + rP − 3.600) ≤ max 0 (rB − 1.800) + max 0 (rP − 1.800)` (art. 5.2 lid 1 and 3). -/
theorem gezamenlijk_le_som (rB rP : Euro) :
    max 0 (rB + rP - 3600) ≤ max 0 (rB - 1800) + max 0 (rP - 1800) :=
  max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
    (by linarith [le_max_right 0 (rB - 1800), le_max_right 0 (rP - 1800)])

/-- With the default 50/50 split, partners never pay more box 3 tax in a year than the same two
people would as singles.
For every `rB`, `rP`, without carried losses: couple's tax with `a = 1/2` ≤
`(jaar ⟨0⟩ rB).1 + (jaar ⟨0⟩ rP).1` (art. 5.2 lid 1-3, 2.17 lid 3, 2.13). With carried losses this can fail:
`met_verliezen_kan_helft_meer_kosten`. -/
theorem helft_nooit_meer (rB rP : Euro) :
    (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP standaardAandeel).1.1 +
        (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP standaardAandeel).2.1 ≤
      (jaar pAangenomen ⟨0⟩ rB).1 + (jaar pAangenomen ⟨0⟩ rP).1 := by
  have h := alleenstaanden_min_partners rB rP (a := standaardAandeel)
    (by norm_num [standaardAandeel]) (by norm_num [standaardAandeel])
  have hs := gezamenlijk_le_som rB rP
  have h2 : max 0 (standaardAandeel * max 0 (rB + rP - 3600) - 60000) +
      max 0 ((1 - standaardAandeel) * max 0 (rB + rP - 3600) - 60000) ≤
        max 0 (rB - 61800) + max 0 (rP - 61800) := by
    have hm : max 0 (standaardAandeel * max 0 (rB + rP - 3600) - 60000) ≤
        (max 0 (rB - 61800) + max 0 (rP - 61800)) / 2 := by
      apply max_le
      · linarith [le_max_left 0 (rB - 61800), le_max_left 0 (rP - 61800)]
      · simp only [standaardAandeel]
        rcases max_cases 0 (rB + rP - 3600) with ⟨hg, _⟩ | ⟨hg, _⟩ <;> rw [hg] <;>
          linarith [le_max_left 0 (rB - 61800), le_max_left 0 (rP - 61800),
            le_max_right 0 (rB - 61800), le_max_right 0 (rP - 61800)]
    have h12 : (1 : Euro) - standaardAandeel = standaardAandeel := by norm_num [standaardAandeel]
    rw [h12]
    linarith
  simp only [pct] at h
  linarith [h, hs, h2]

/-- A couple pays less box 3 tax in a year than two singles exactly when 35,5% of the allowance and
offsets it pools, plus 3% of the singles' income above € 60.000, exceeds 3% of what its split puts
above € 60.000.
For every `rB`, `rP`, `0 ≤ a ≤ 1`, no carried losses, with `x`, `y`, `G` as in
`alleenstaanden_min_partners` (art. 5.2 lid 1-3, 2.17 lid 2, 2.13). -/
theorem partners_minder_iff (rB rP : Euro) {a : Euro} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).1.1 +
          (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).2.1 <
        (jaar pAangenomen ⟨0⟩ rB).1 + (jaar pAangenomen ⟨0⟩ rP).1 ↔
      pct 3 * (max 0 (a * max 0 (rB + rP - 3600) - 60000) +
          max 0 ((1 - a) * max 0 (rB + rP - 3600) - 60000)) <
        pct 35.5 * (max 0 (rB - 1800) + max 0 (rP - 1800) - max 0 (rB + rP - 3600)) +
          pct 3 * (max 0 (rB - 61800) + max 0 (rP - 61800)) := by
  have h := alleenstaanden_min_partners rB rP ha0 ha1
  constructor <;> intro <;> linarith

/-- A couple pays more box 3 tax in a year than two singles exactly when 3% of what its split puts
above € 60.000 exceeds 35,5% of the allowance and offsets it pools plus 3% of the singles' income
above € 60.000.
For every `rB`, `rP`, `0 ≤ a ≤ 1`, no carried losses (art. 5.2 lid 1-3, 2.17 lid 2, 2.13). -/
theorem partners_meer_iff (rB rP : Euro) {a : Euro} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (jaar pAangenomen ⟨0⟩ rB).1 + (jaar pAangenomen ⟨0⟩ rP).1 <
        (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).1.1 +
          (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).2.1 ↔
      pct 35.5 * (max 0 (rB - 1800) + max 0 (rP - 1800) - max 0 (rB + rP - 3600)) +
          pct 3 * (max 0 (rB - 61800) + max 0 (rP - 61800)) <
        pct 3 * (max 0 (a * max 0 (rB + rP - 3600) - 60000) +
          max 0 ((1 - a) * max 0 (rB + rP - 3600) - 60000)) := by
  have h := alleenstaanden_min_partners rB rP ha0 ha1
  constructor <;> intro <;> linarith

/-- When both partners' results lie between € 1.800 and € 61.800, the couple pays more than two
singles by exactly 3% of what its split puts above € 60.000, so it pays more exactly when one share
goes above € 60.000.
For `1.800 ≤ rB, rP ≤ 61.800` and `0 ≤ a ≤ 1`, with `g = rB + rP − 3.600`: couple − singles
`= 3% · (max 0 (a·g − 60.000) + max 0 ((1 − a)·g − 60.000))`, and this is positive iff
`60.000 < a·g ∨ 60.000 < (1 − a)·g` (art. 5.2 lid 1-3, 2.17 lid 2, 2.13). -/
theorem partners_meer_iff_aandeel_boven_schijf {rB rP a : Euro} (hB : 1800 ≤ rB) (hB' : rB ≤ 61800)
    (hP : 1800 ≤ rP) (hP' : rP ≤ 61800) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ((jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).1.1 +
          (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).2.1) -
        ((jaar pAangenomen ⟨0⟩ rB).1 + (jaar pAangenomen ⟨0⟩ rP).1) =
      pct 3 * (max 0 (a * (rB + rP - 3600) - 60000) +
        max 0 ((1 - a) * (rB + rP - 3600) - 60000)) ∧
    ((jaar pAangenomen ⟨0⟩ rB).1 + (jaar pAangenomen ⟨0⟩ rP).1 <
        (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).1.1 +
          (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).2.1 ↔
      60000 < a * (rB + rP - 3600) ∨ 60000 < (1 - a) * (rB + rP - 3600)) := by
  have h := alleenstaanden_min_partners rB rP ha0 ha1
  rw [max_eq_right (by linarith : (0 : Euro) ≤ rB + rP - 3600),
    max_eq_right (by linarith : (0 : Euro) ≤ rB - 1800),
    max_eq_right (by linarith : (0 : Euro) ≤ rP - 1800),
    max_eq_left (by linarith : rB - 61800 ≤ 0), max_eq_left (by linarith : rP - 61800 ≤ 0)] at h
  have he : ((jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).1.1 +
          (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).2.1) -
        ((jaar pAangenomen ⟨0⟩ rB).1 + (jaar pAangenomen ⟨0⟩ rP).1) =
      pct 3 * (max 0 (a * (rB + rP - 3600) - 60000) +
        max 0 ((1 - a) * (rB + rP - 3600) - 60000)) := by
    linarith
  refine ⟨he, ?_⟩
  have h1 := le_max_left 0 (a * (rB + rP - 3600) - 60000)
  have h2 := le_max_left 0 ((1 - a) * (rB + rP - 3600) - 60000)
  constructor
  · intro hlt
    have hpos : 0 < max 0 (a * (rB + rP - 3600) - 60000) +
        max 0 ((1 - a) * (rB + rP - 3600) - 60000) := by
      simp only [pct] at he
      linarith
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    rw [max_eq_left (by linarith [hn.1]), max_eq_left (by linarith [hn.2])] at hpos
    linarith
  · intro hor
    have hpos : 0 < max 0 (a * (rB + rP - 3600) - 60000) +
        max 0 ((1 - a) * (rB + rP - 3600) - 60000) := by
      rcases hor with h3 | h3
      · linarith [le_max_right 0 (a * (rB + rP - 3600) - 60000)]
      · linarith [le_max_right 0 ((1 - a) * (rB + rP - 3600) - 60000)]
    simp only [pct] at he
    linarith

/-- With both results above € 1.800 and the 50/50 split, partners pay the same as two singles when
both taxable amounts are at most € 60.000 or both at least € 60.000.
For `1.800 ≤ rB, rP` with `rB − 1.800, rP − 1.800` on the same side of € 60.000: couple's tax =
singles' tax (art. 5.2 lid 1-3, 2.17 lid 3, 2.13). -/
theorem helft_zelfde_kant {rB rP : Euro} (hB : 1800 ≤ rB) (hP : 1800 ≤ rP)
    (hz : (rB ≤ 61800 ∧ rP ≤ 61800) ∨ (61800 ≤ rB ∧ 61800 ≤ rP)) :
    (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP standaardAandeel).1.1 +
        (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP standaardAandeel).2.1 =
      (jaar pAangenomen ⟨0⟩ rB).1 + (jaar pAangenomen ⟨0⟩ rP).1 := by
  have h := alleenstaanden_min_partners rB rP (a := standaardAandeel)
    (by norm_num [standaardAandeel]) (by norm_num [standaardAandeel])
  simp only [standaardAandeel] at h ⊢
  rw [max_eq_right (by linarith : (0 : Euro) ≤ rB + rP - 3600),
    max_eq_right (by linarith : (0 : Euro) ≤ rB - 1800),
    max_eq_right (by linarith : (0 : Euro) ≤ rP - 1800)] at h
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [max_eq_left (by linarith : rB - 61800 ≤ 0), max_eq_left (by linarith : rP - 61800 ≤ 0),
      max_eq_left (by linarith : 1 / 2 * (rB + rP - 3600) - 60000 ≤ 0),
      max_eq_left (by linarith : (1 - 1 / 2) * (rB + rP - 3600) - 60000 ≤ 0)] at h
    simp only [pct] at h
    linarith
  · rw [max_eq_right (by linarith : 0 ≤ rB - 61800), max_eq_right (by linarith : 0 ≤ rP - 61800),
      max_eq_right (by linarith : 0 ≤ 1 / 2 * (rB + rP - 3600) - 60000),
      max_eq_right (by linarith : 0 ≤ (1 - 1 / 2) * (rB + rP - 3600) - 60000)] at h
    simp only [pct] at h
    linarith

/-- With both results above € 1.800 and the 50/50 split, partners whose taxable amounts lie on
different sides of € 60.000 save exactly 3% of the smaller of the two distances to € 60.000.
For `1.800 ≤ rP ≤ 61.800 ≤ rB`: singles' tax − couple's tax
`= 3% · min (rB − 61.800) (61.800 − rP)` (art. 5.2 lid 1-3, 2.17 lid 3, 2.13). -/
theorem helft_andere_kant {rB rP : Euro} (hP : 1800 ≤ rP) (hP' : rP ≤ 61800) (hB : 61800 ≤ rB) :
    (jaar pAangenomen ⟨0⟩ rB).1 + (jaar pAangenomen ⟨0⟩ rP).1 -
        ((jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP standaardAandeel).1.1 +
          (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP standaardAandeel).2.1) =
      pct 3 * min (rB - 61800) (61800 - rP) := by
  rw [alleenstaanden_min_partners rB rP (by norm_num [standaardAandeel])
    (by norm_num [standaardAandeel])]
  simp only [standaardAandeel]
  rw [max_eq_right (by linarith : (0 : Euro) ≤ rB + rP - 3600),
    max_eq_right (by linarith : (0 : Euro) ≤ rB - 1800),
    max_eq_right (by linarith : (0 : Euro) ≤ rP - 1800),
    max_eq_right (by linarith : (0 : Euro) ≤ rB - 61800),
    max_eq_left (by linarith : rP - 61800 ≤ 0)]
  simp only [pct, max_def, min_def]
  split_ifs <;> linarith

/-- A partner whose result is below € 1.800 passes the unused part of his allowance to the couple:
with everything in the first bracket the couple pays exactly 35,5% of `1.800 − rP` less than two
singles, whatever the split.
For `rP ≤ 1.800`, `3.600 ≤ rB + rP`, `rB ≤ 61.800` and `0 ≤ a ≤ 1`: singles' tax − couple's tax
`= 35,5% · (1.800 − rP)` (art. 5.2 lid 1-3, 2.17 lid 2, 2.13). For a negative `rP` the saving
includes the offset of that loss, which the single would instead carry forward above € 500
(5.65). -/
theorem ongebruikte_vrijstelling_gaat_over {rB rP a : Euro} (hP : rP ≤ 1800)
    (hs : 3600 ≤ rB + rP) (hB : rB ≤ 61800) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (jaar pAangenomen ⟨0⟩ rB).1 + (jaar pAangenomen ⟨0⟩ rP).1 -
        ((jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).1.1 +
          (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).2.1) =
      pct 35.5 * (1800 - rP) := by
  rw [alleenstaanden_min_partners rB rP ha0 ha1]
  have hB1 : 1800 ≤ rB := by linarith
  rw [max_eq_right (by linarith : (0 : Euro) ≤ rB + rP - 3600),
    max_eq_right (by linarith : (0 : Euro) ≤ rB - 1800),
    max_eq_left (by linarith : rP - 1800 ≤ 0),
    max_eq_left (by linarith : rB - 61800 ≤ 0), max_eq_left (by linarith : rP - 61800 ≤ 0),
    max_eq_left (by nlinarith : a * (rB + rP - 3600) - 60000 ≤ 0),
    max_eq_left (by nlinarith : (1 - a) * (rB + rP - 3600) - 60000 ≤ 0)]
  ring

/-- Partners with a joint result of € 120.000 (taxable € 116.400) who put it all on one partner
pay € 43.014 (the row of the nota n.a.v. verslag 37 022); two singles with € 60.000 each pay
€ 41.322, € 1.692 less, and with the 50/50 default the couple pays exactly that too (art. 5.2
lid 2-3, 2.17 lid 2-3, 2.13). The split of the € 120.000 over two people is this theorem's, not
the nota's. -/
theorem nota_een_partner_betaalt_meer :
    (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ 60000 60000 1).1.1 +
        (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ 60000 60000 1).2.1 = 43014 ∧
      (jaar pAangenomen ⟨0⟩ 60000).1 + (jaar pAangenomen ⟨0⟩ 60000).1 = 41322 ∧
      (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ 60000 60000 standaardAandeel).1.1 +
        (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ 60000 60000 standaardAandeel).2.1 = 41322 := by
  decide +kernel

/-- When one partner has carried losses, the 50/50 default can cost tax that two singles would not
pay. The taxpayer carries € 10.000 of losses and has a result of € 11.800, the partner nil: as
singles they pay nothing, as partners with the default split the partner pays € 1.455,50 on half of
the joint € 8.200, and with everything put on the taxpayer they again pay nothing (art. 5.2
lid 2-3, 2.17 lid 2-3, 5.67 lid 1, 2.13). -/
theorem met_verliezen_kan_helft_meer_kosten :
    (jaar pAangenomen ⟨10000⟩ 11800).1 + (jaar pAangenomen ⟨0⟩ 0).1 = 0 ∧
      (jaarPartners pAangenomen ⟨10000⟩ ⟨0⟩ 11800 0 standaardAandeel).1.1 +
        (jaarPartners pAangenomen ⟨10000⟩ ⟨0⟩ 11800 0 standaardAandeel).2.1 = 1455.5 ∧
      (jaarPartners pAangenomen ⟨10000⟩ ⟨0⟩ 11800 0 1).1.1 +
        (jaarPartners pAangenomen ⟨10000⟩ ⟨0⟩ 11800 0 1).2.1 = 0 := by
  decide +kernel

/-! ## 2. The 90% letting cliff (art. 5.15 lid 2 a) -/

/-- In a year of 365 days a property owned all year counts as let (nearly) all the period from
328 let days on, and not with 327.
`nagenoegGeheelVerhuurd n 365 365 = true ↔ 328 ≤ n` (art. 5.15 lid 2 a; 90% rounded down as in the
MvT par. 3.7.1, a model choice). -/
theorem verhuurd_365_iff (n : ℕ) : nagenoegGeheelVerhuurd n 365 365 = true ↔ 328 ≤ n := by
  simp [nagenoegGeheelVerhuurd]

/-- In a leap year the line is 329 let days.
`nagenoegGeheelVerhuurd n 366 366 = true ↔ 329 ≤ n` (art. 5.15 lid 2 a; MvT par. 3.7.1). -/
theorem verhuurd_366_iff (n : ℕ) : nagenoegGeheelVerhuurd n 366 366 = true ↔ 329 ≤ n := by
  simp [nagenoegGeheelVerhuurd]

/-- For a property held only part of the year (or under construction part of it), the line is at
least 90% of the days held, without rounding.
`periode ≠ dagenInJaar → (nagenoegGeheelVerhuurd n periode dagenInJaar = true ↔ 9 · periode ≤
10 · n)` (art. 5.15 lid 2 a; MvT note on 5.15, a model choice). -/
theorem verhuurd_deeljaar_iff (n periode dagenInJaar : ℕ) (h : periode ≠ dagenInJaar) :
    nagenoegGeheelVerhuurd n periode dagenInJaar = true ↔ 9 * periode ≤ 10 * n := by
  simp [nagenoegGeheelVerhuurd, h]

/-- Losing the "let (nearly) all the period" status raises the result of a property by exactly the
part of the vastgoedbijtelling above the rent, for any property and any parameters.
`resultaatOnroerendeZaak p {o with verhuurdNagenoegGeheel := false} =
resultaatOnroerendeZaak p {o with verhuurdNagenoegGeheel := true} +
max 0 (vastgoedbijtelling p o − o.reguliereVoordelen)` (art. 5.15 lid 1-2, 5.19). -/
theorem verhuurklif (p : Parameters) (o : OnroerendeZaak) :
    resultaatOnroerendeZaak p { o with verhuurdNagenoegGeheel := false } =
      resultaatOnroerendeZaak p { o with verhuurdNagenoegGeheel := true } +
        max 0 (vastgoedbijtelling p o - o.reguliereVoordelen) := by
  have hv : ∀ b : Bool,
      vastgoedbijtelling p { o with verhuurdNagenoegGeheel := b } = vastgoedbijtelling p o :=
    fun _ => rfl
  simp only [resultaatOnroerendeZaak, reguliereVoordelenDanWelVastgoedbijtelling, hv,
    Bool.false_eq_true, false_or, true_or, ↓reduceIte]
  by_cases h : vastgoedbijtelling p o < o.reguliereVoordelen
  · simp only [h, ↓reduceIte]
    rw [max_eq_left (by linarith)]
    ring
  · simp only [h, ↓reduceIte]
    rw [max_eq_right (by linarith)]
    ring

/-- One let day less (327 instead of 328 of 365, property owned all year) at the same yearly rent
switches the property from its rent to the 3,35% forfait and raises its result by exactly the forfait
above the rent.
For any parameters `p` and property `o` with `dagenInJaar = dagenInBezitNietInAanbouw = 365`:
result with 327 let days = result with 328 let days `+ max 0 (3,35% · waarde − rent)` (with
`p.vastgoedbijtellingPercentage` for 3,35%; art. 5.15 lid 1-2, 5.19 lid 1; 90% from the MvT). -/
theorem een_dag_minder_verhuurd (p : Parameters) (o : OnroerendeZaak) (hj : o.dagenInJaar = 365)
    (hb : o.dagenInBezitNietInAanbouw = 365) :
    resultaatOnroerendeZaak p
        { o with verhuurdNagenoegGeheel := nagenoegGeheelVerhuurd 327 365 365 } =
      resultaatOnroerendeZaak p
          { o with verhuurdNagenoegGeheel := nagenoegGeheelVerhuurd 328 365 365 } +
        max 0 (p.vastgoedbijtellingPercentage * o.waarde - o.reguliereVoordelen) := by
  have h327 : nagenoegGeheelVerhuurd 327 365 365 = false := by decide
  have h328 : nagenoegGeheelVerhuurd 328 365 365 = true := by decide
  have hvb : vastgoedbijtelling p o = p.vastgoedbijtellingPercentage * o.waarde := by
    simp [vastgoedbijtelling, hj, hb]
  rw [h327, h328, verhuurklif, hvb]

/-- For a single person whose only box 3 item is such a property, with the rent and the forfait
both between € 1.800 and € 61.800, one let day less at the same yearly rent raises the year's tax by
exactly 35,5% of the forfait above the rent.
For `1.800 ≤ R < 3,35% · W ≤ 61.800`, owned all year, no sale, no costs, no carried losses: tax with
327 let days = tax with 328 let days `+ 35,5% · (3,35% · W − R)` (art. 5.15 lid 1-2, 5.19 lid 1,
5.3, 5.2 lid 1, 2.13). -/
theorem een_dag_minder_belasting {W R : Euro} (hR : 1800 ≤ R) (hRW : R < pct 3.35 * W)
    (hW : pct 3.35 * W ≤ 61800) :
    (jaar pAangenomen ⟨0⟩ (resultaat 0 (resultaatOnroerendeZaak pAangenomen
        { waarde := W, dagenInJaar := 365, dagenInBezitNietInAanbouw := 365,
          reguliereVoordelen := R, verhuurdNagenoegGeheel := nagenoegGeheelVerhuurd 327 365 365,
          vervreemdingsvoordeel := 0 }) 0 0)).1 =
      (jaar pAangenomen ⟨0⟩ (resultaat 0 (resultaatOnroerendeZaak pAangenomen
          { waarde := W, dagenInJaar := 365, dagenInBezitNietInAanbouw := 365,
            reguliereVoordelen := R, verhuurdNagenoegGeheel := nagenoegGeheelVerhuurd 328 365 365,
            vervreemdingsvoordeel := 0 }) 0 0)).1 +
        pct 35.5 * (pct 3.35 * W - R) := by
  have h327 : nagenoegGeheelVerhuurd 327 365 365 = false := by decide
  have h328 : nagenoegGeheelVerhuurd 328 365 365 = true := by decide
  have hvb : vastgoedbijtelling pAangenomen
      { waarde := W, dagenInJaar := 365, dagenInBezitNietInAanbouw := 365,
        reguliereVoordelen := R, verhuurdNagenoegGeheel := false,
        vervreemdingsvoordeel := 0 } = pct 3.35 * W := by
    simp [vastgoedbijtelling, pAangenomen]
  have hn : ¬ (pct 3.35 * W < R) := not_lt.mpr hRW.le
  rw [h327, h328]
  simp only [resultaat, resultaatOnroerendeZaak, reguliereVoordelenDanWelVastgoedbijtelling, hvb,
    Bool.false_eq_true, false_or, true_or, hn, ↓reduceIte, zero_add, add_zero, sub_zero]
  rw [jaar_alleen, jaar_alleen, max_eq_right (by linarith : (0 : Euro) ≤ pct 3.35 * W - 1800),
    max_eq_left (by linarith : pct 3.35 * W - 61800 ≤ 0),
    max_eq_right (by linarith : (0 : Euro) ≤ R - 1800), max_eq_left (by linarith : R - 61800 ≤ 0)]
  simp only [pct]
  ring

/-- Research-notes case (section 6.1): a home with WOZ value € 400.000 let for € 6.000 a year has a
result of € 6.000 with 328 let days and € 13.400 (3,35% × 400.000) with 327; for a single person
with nothing else in box 3 the tax goes from € 1.491 to € 4.118, € 2.627 more (art. 5.15 lid 1-2,
5.19 lid 1, 5.2 lid 1, 2.13). -/
theorem klif_woning_400000 :
    resultaatOnroerendeZaak pAangenomen
        { waarde := 400000, dagenInJaar := 365, dagenInBezitNietInAanbouw := 365,
          reguliereVoordelen := 6000, verhuurdNagenoegGeheel := nagenoegGeheelVerhuurd 328 365 365,
          vervreemdingsvoordeel := 0 } = 6000 ∧
      resultaatOnroerendeZaak pAangenomen
        { waarde := 400000, dagenInJaar := 365, dagenInBezitNietInAanbouw := 365,
          reguliereVoordelen := 6000, verhuurdNagenoegGeheel := nagenoegGeheelVerhuurd 327 365 365,
          vervreemdingsvoordeel := 0 } = 13400 ∧
      (jaar pAangenomen ⟨0⟩ 6000).1 = 1491 ∧ (jaar pAangenomen ⟨0⟩ 13400).1 = 4118 ∧
      (4118 : Euro) - 1491 = 2627 := by
  decide +kernel

/-! ## 3. Small cash holdings (art. 5.56 d) -/

/-- Money, chip money and vouchers up to the exempt amount are no asset at all.
`bedrag ≤ contantGeldDrempel v partner → contantGeldBezitting v partner bedrag = 0` (art. 5.56
aanhef and onderdeel d). -/
theorem contantGeld_tot_drempel (v : ContantGeldBedragen) (partner : Bool) {bedrag : Euro}
    (h : bedrag ≤ contantGeldDrempel v partner) : contantGeldBezitting v partner bedrag = 0 := by
  simp only [contantGeldBezitting, voorZoverMeerDan]
  exact max_eq_left (by linarith)

/-- Above the exempt amount only the excess is an asset.
`contantGeldDrempel v partner ≤ bedrag → contantGeldBezitting v partner bedrag = bedrag −
contantGeldDrempel v partner` (art. 5.56 aanhef and onderdeel d). -/
theorem contantGeld_boven_drempel (v : ContantGeldBedragen) (partner : Bool) {bedrag : Euro}
    (h : contantGeldDrempel v partner ≤ bedrag) :
    contantGeldBezitting v partner bedrag = bedrag - contantGeldDrempel v partner := by
  simp only [contantGeldBezitting, voorZoverMeerDan]
  exact max_eq_right (by linarith)

/-- The cash exemption has no cliff: one euro more cash never adds more than one euro of assets,
and more cash never means fewer assets.
`|contantGeldBezitting x − contantGeldBezitting y| ≤ |x − y|` and monotone (art. 5.56 d). Unlike
the death-cover insurance of 2026 law (Wet IB 2001 art. 5.10 a), this amount is a franchise. -/
theorem contantGeld_geen_klif (v : ContantGeldBedragen) (partner : Bool) (x y : Euro) :
    |contantGeldBezitting v partner x - contantGeldBezitting v partner y| ≤ |x - y| ∧
      (x ≤ y → contantGeldBezitting v partner x ≤ contantGeldBezitting v partner y) := by
  simp only [contantGeldBezitting, voorZoverMeerDan]
  constructor
  · rw [abs_le]
    constructor <;> simp only [max_def] <;> split_ifs <;>
      linarith [neg_abs_le (x - y), le_abs_self (x - y)]
  · intro hxy
    exact max_le_max le_rfl (by linarith)

/-- Partners the whole year get exactly twice the single amount, in the bill (€ 661 / € 1.322) and
with the 2026 amounts of the current art. 5.10 d (€ 672 / € 1.344), which stand in for the later ones
that art. VI lid 2 will put in (art. 5.56 d, art. VI lid 2 a; Wet IB 2001 art. 5.10 d as in force on
1 January 2026). -/
theorem contantGeld_drempels :
    contantGeldDrempel contantGeldBedragenWetsvoorstel false = 661 ∧
      contantGeldDrempel contantGeldBedragenWetsvoorstel true = 2 * 661 ∧
      contantGeldDrempel contantGeldBedragenArtVI2026 false = 672 ∧
      contantGeldDrempel contantGeldBedragenArtVI2026 true = 2 * 672 := by
  decide +kernel

/-- With the 2026 amounts: € 672 of cash is no asset, € 673 adds exactly € 1; a couple's € 1.344
is no asset and € 1.345 adds exactly € 1 (art. 5.56 d with art. VI lid 2 a). -/
theorem contantGeld_drempel_2026 :
    contantGeldBezitting contantGeldBedragenArtVI2026 false 672 = 0 ∧
      contantGeldBezitting contantGeldBedragenArtVI2026 false 673 = 1 ∧
      contantGeldBezitting contantGeldBedragenArtVI2026 true 1344 = 0 ∧
      contantGeldBezitting contantGeldBedragenArtVI2026 true 1345 = 1 := by
  decide +kernel

/-- In the yearly accrual, cash counts only through the change in its non-exempt part.
`vermogensaanwas (b.metContantGeld v partner cb ce) = vermogensaanwas b +
(contantGeldBezitting ce − contantGeldBezitting cb)` (art. 5.56 d, 5.8 lid 1). -/
theorem contantGeld_aanwas (b : BezittingenEnSchulden) (v : ContantGeldBedragen) (partner : Bool)
    (cb ce : Euro) :
    vermogensaanwas (b.metContantGeld v partner cb ce) =
      vermogensaanwas b +
        (contantGeldBezitting v partner ce - contantGeldBezitting v partner cb) := by
  simp only [vermogensaanwas, BezittingenEnSchulden.metContantGeld]
  ring

/-- If the cash is at least the exempt amount at both the start and the end of the year, the
exemption has no effect on the accrual: the whole change in cash counts, as if there were no
exemption. If it is at most the amount at both moments, the cash does not count at all.
(art. 5.56 d, 5.8 lid 1.) -/
theorem contantGeld_alleen_bij_overschrijding (b : BezittingenEnSchulden) (v : ContantGeldBedragen)
    (partner : Bool) (cb ce : Euro) :
    (contantGeldDrempel v partner ≤ cb → contantGeldDrempel v partner ≤ ce →
        vermogensaanwas (b.metContantGeld v partner cb ce) = vermogensaanwas b + (ce - cb)) ∧
      (cb ≤ contantGeldDrempel v partner → ce ≤ contantGeldDrempel v partner →
        vermogensaanwas (b.metContantGeld v partner cb ce) = vermogensaanwas b) := by
  constructor
  · intro hb he
    rw [contantGeld_aanwas, contantGeld_boven_drempel v partner hb,
      contantGeld_boven_drempel v partner he]
    ring
  · intro hb he
    rw [contantGeld_aanwas, contantGeld_tot_drempel v partner hb,
      contantGeld_tot_drempel v partner he]
    ring

/-! ## 4. The other added rules -/

/-- When the partner who carried the loss dies and both were resident, the survivor takes over the
whole remaining loss that came from the partner split; nothing is lost.
For states `sO` (survivor) and `sD` (deceased, after the year of death) and
`sD.teVerrekenenVerliezen ≤ u` (all of it from the split): the survivor's carried losses become
`sO + sD` (art. 5.67 lid 3). -/
theorem verlies_gaat_over (sO sD : Jaarstaat) {u : Euro} (hu : sD.teVerrekenenVerliezen ≤ u) :
    (sO.naOverlijdenPartner sD u true).teVerrekenenVerliezen =
      sO.teVerrekenenVerliezen + sD.teVerrekenenVerliezen := by
  simp [Jaarstaat.naOverlijdenPartner, verliesOvergangBijOverlijden, min_eq_right hu]

/-- If not both partners were resident (or qualifying non-resident) taxpayers when the partnership
ended by death, the survivor gets nothing and the deceased's loss is lost.
`sO.naOverlijdenPartner sD u false = sO` (art. 5.67 lid 3, «mits»). -/
theorem verlies_vervalt (sO sD : Jaarstaat) (u : Euro) : sO.naOverlijdenPartner sD u false = sO := by
  simp [Jaarstaat.naOverlijdenPartner, verliesOvergangBijOverlijden]

/-- A joint loss of € 21.000 put entirely on the partner who dies in the next year (with a nil
result) passes as € 20.500 of loss to the survivor; split 50/50 each partner keeps € 10.000, so the
default split loses € 500 more to the per-person threshold (art. 5.2 lid 2-3, 5.65, 5.67 lid 1
and 3). -/
theorem verlies_overlijden_voorbeeld :
    let j1 := jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ (-10500) (-10500) 1
    let doodsjaar := jaar pAangenomen j1.1.2 0
    let half := jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ (-10500) (-10500) standaardAandeel
    (j1.2.2.naOverlijdenPartner doodsjaar.2 20500 true).teVerrekenenVerliezen = 20500 ∧
      half.1.2.teVerrekenenVerliezen = 10000 ∧ half.2.2.teVerrekenenVerliezen = 10000 := by
  decide +kernel

/-- A gain that carried losses absorb pays no box 3 tax but still counts in full in the
verzamelinkomen, which uses income before loss set-off.
For `1.800 ≤ r` and carried losses `c ≥ r − 1.800`: the year's tax is nil and the verzamelinkomen
is `w + (r − 1.800)` for box 1 income `w` and nothing else (art. 2.18 as amended by 36 748 A
art. I onderdeel H, 5.1, 5.2 lid 1, 5.67 lid 1, 2.13). -/
theorem verzamelinkomen_voor_verliezen {r c : Euro} (hr : 1800 ≤ r) (hc : r - 1800 ≤ c) (w : Euro) :
    (jaar pAangenomen ⟨c⟩ r).1 = 0 ∧
      verzamelinkomen w 0 (inkomen pAangenomen r 0) 0 = w + (r - 1800) := by
  constructor
  · rw [jaar_belasting (by linarith), belasting_eq, max_eq_left (by linarith),
      max_eq_left (by linarith)]
    simp
  · have hr0 : (0 : Euro) < r := by linarith
    simp only [verzamelinkomen, inkomen, verminderdTotNihil, hr0, ↓reduceIte, sub_zero, add_zero]
    have h : pAangenomen.heffingsvrijResultaat = 1800 := rfl
    rw [h, max_eq_right (by linarith)]

/-- A property that leaves the assets (or the taxpayer dies) adds its gain at market value to the
year's result, exactly as a sale at that value without selling costs would.
`resultaatOnroerendeZaak p (o.metFictieveVervreemding w vp) = resultaatOnroerendeZaak p o +
(w − vp)` for every `p`, `o`, `w`, `vp` (art. 5.31, 5.37 lid 1, 5.15 lid 1 b, 5.21). -/
theorem fictieve_vervreemding_resultaat (p : Parameters) (o : OnroerendeZaak) (w vp : Euro) :
    resultaatOnroerendeZaak p (o.metFictieveVervreemding w vp) =
      resultaatOnroerendeZaak p o + (w - vp) := by
  have h : reguliereVoordelenDanWelVastgoedbijtelling p (o.metFictieveVervreemding w vp) =
      reguliereVoordelenDanWelVastgoedbijtelling p o := rfl
  simp only [resultaatOnroerendeZaak, h]
  simp only [OnroerendeZaak.metFictieveVervreemding, fictiefVervreemdingsvoordeel,
    vervreemdingsvoordeel, overdrachtsprijs]
  ring

/-- On death a holding of financial instruments gives the same gain as selling all its units at
market value: the holding's value less its total acquisition price.
For a holding `q` with `q.aantal ≠ 0` and market value `w`: the deemed-disposal gain of 5.37 lid 1
equals the gain of `q.vervreemd q.aantal w` (art. 5.37 lid 1, 5.21, 5.26). -/
theorem overlijden_gelijk_aan_verkoop (q : Positie) (hq : q.aantal ≠ 0) (w : Euro) :
    (vervreemdingsvoordelenBijOverlijden [] [(q, w)]).2 = (q.vervreemd q.aantal w).1 := by
  simp only [vervreemdingsvoordelenBijOverlijden, fictiefVervreemdingsvoordeel, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, Positie.vervreemd,
    Positie.gemiddeldeVerkrijgingsprijs, vervreemdingsvoordeel, overdrachtsprijs, sub_zero]
  field_simp

/-- Buying units by exercising a call option bought for `c` at strike `K` and later selling them all
for `op` gives a gain of `op − (K + c)`: the option's price counts as part of the units' cost.
For `n ≠ 0`, starting from no holding (art. 5.29 lid 1, 5.21, 5.26). -/
theorem koopoptie_uitoefenen_dan_verkopen {n : ℚ} (hn : n ≠ 0) (K c op : Euro) :
    ((Positie.verkrijgDoorUitoefening ⟨0, 0⟩ n K c).vervreemd n op).1 = op - (K + c) := by
  simp only [Positie.verkrijgDoorUitoefening, Positie.verkrijg, Positie.vervreemd,
    Positie.gemiddeldeVerkrijgingsprijs, vervreemdingsvoordeel, zero_add]
  field_simp

end NlTax.Theorems.WerkelijkRendementExtra
