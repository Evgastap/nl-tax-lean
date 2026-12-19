import NlTax.Inkomstenbelasting

/-!
Prints the 2026 marginal rate of the whole assessment (income tax + premiums − credits) for two
taxpayers, as CSV, for the walkthrough chart: an employee under AOW age with wage `x`, and a
pensioner over AOW age with pension `x`. Each rate is `due (x + 1) − due x`, exact, at grid points
chosen not to straddle a breakpoint.
-/

open NlTax Inkomstenbelasting

def werknemer (x : ℚ) : Aangifte := { overigInkomenWerkEnWoning := x, arbeidsinkomen := x }
def gepensioneerde (x : ℚ) : Aangifte :=
  { overigInkomenWerkEnWoning := x, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }

def marginaal (a : ℚ → Aangifte) (x : ℚ) : ℚ :=
  verschuldigd jaar2026 (a (x + 1)) - verschuldigd jaar2026 (a x)

def toFloat (q : ℚ) : Float := (Float.ofInt q.num) / (Float.ofNat q.den)

#eval do
  IO.println "inkomen,werknemer,gepensioneerde"
  for i in List.range 1601 do
    let x : ℚ := 100 * i + 37
    IO.println s!"{x.num},{toFloat (marginaal werknemer x)},{toFloat (marginaal gepensioneerde x)}"
