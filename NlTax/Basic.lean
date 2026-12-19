import Mathlib.Tactic
import Mathlib.Data.Rat.Floor
import NlTax.Meta.Artikel

/-!
# Amounts, percentages and the phrases the statute repeats

Amounts are exact rationals in euros. The statute computes with percentages of at most three
decimals, so every intermediate amount is a rational and nothing is approximated. Rounding happens
only where a provision orders it, through the functions below.
-/

namespace NlTax

/-- An amount in euros. -/
@[modelkeuze "bedragen zijn exacte rationale getallen in euro's"]
abbrev Euro := ℚ

/-- A percentage written as in the statute: `pct 37.56` is 37,56%. -/
@[modelkeuze "notatie voor percentages"]
def pct (p : ℚ) : ℚ := p / 100

/-- "voor zover dat meer bedraagt dan `grens`": the part of `x` above `grens`, never negative. -/
@[modelkeuze "de wetsformule 'voor zover meer dan'"]
def voorZoverMeerDan (x grens : Euro) : Euro := max 0 (x - grens)

/-- "verminderd, doch niet verder dan tot nihil, met": subtraction that stops at zero. -/
@[modelkeuze "de wetsformule 'doch niet verder dan tot nihil'"]
def verminderdTotNihil (x af : Euro) : Euro := max 0 (x - af)

end NlTax

namespace NlTax

/-! ## Belastingdienst practice rounding (not law)

The law has no rounding rule for income, tax, premiums or credits in an assessment. The
Belastingdienst rounds whole euros in the taxpayer's favour on its forms. Tests that reproduce a
rounded official figure use these; theorems are about the exact amounts. -/

/-- Down to whole euros. -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def heleEuroOmlaag (x : Euro) : ℤ := ⌊x⌋

/-- Up to whole euros. -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def heleEuroOmhoog (x : Euro) : ℤ := ⌈x⌉

/-- To the nearest whole euro, halves up. -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def heleEuroRekenkundig (x : Euro) : ℤ := ⌊x + 1 / 2⌋

end NlTax
