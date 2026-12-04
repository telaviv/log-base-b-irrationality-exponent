import Mathlib

/-!
# Internal interface between the three proof parts

* `MuBLog/Arith` proves the common-base arithmetic lower bound (the paper).
* `MuBLog/Param` assembles Theorem A in the eventual form `PowerDenominatorLowerBound`.
* `MuBLog/Cor` derives Theorems B–D from `PowerDenominatorLowerBound` (the paper).
-/

open Filter

namespace MuBLog

/-- All sufficiently late powers of the base `b` avoid every exponent `ν > 1` for `x`
(the conclusion of Theorem A, in Yu's eventual form). -/
def PowerDenominatorLowerBound (x : ℝ) (b : ℕ) : Prop :=
  ∀ ν : ℝ, 1 < ν → ∀ᶠ e : ℕ in atTop, ∀ p : ℤ,
    ((b ^ e : ℕ) : ℝ) ^ (-ν) < |x - (p : ℝ) / (b ^ e : ℕ)|

end MuBLog
