import RationalLogArithmeticAssembly

/-!
# Interface: the common-base arithmetic lower bound (the paper)

`ArithStatement` is the r-twisted version of Yu's `selectedMinor_normalized_lower`, for the
denominator-cleared rational-log minor `centeredSelectedMinor` of the base library
(r52367950-max/rational-log-irrationality). The denominators are powers `q i = b ^ n i` of one
base `b`, and the label cap `K (⌊H/w₀⌋ + 1) N_A(H) ≤ η M` (the paper) is assumed.
The conclusion is the paper's arithmetic lower bound:
`log|Δ_H| / (MH) ≥ −(1 − A(1 − η)) − E_ar`, with
`E_ar = Λ F m / v₀ + Λ Σᵢ 1/wᵢ + 1/w_* + (K − 1) log r₂ / w₀`.
(The extra `Λ Σᵢ 1/wᵢ` relative to the paper comes from the base library's denominator
`lcm(1, …, Tᵢ)` in place of `lcm(1, …, Tᵢ − 1)`; it tends to 0 with `w_*`.)

`MuBLog.Arith.arith` proves it; `MuBLog.Param` uses it.
-/

open OAI.PiExponent

namespace MuBLog

def ArithStatement : Prop :=
  ∀ {m K : ℕ} {w0 v0 θ F H wmin A η : ℝ}
    (rA rB : ℤ) (p : Fin m → ℤ) (b : ℕ) (_hb : 2 ≤ b) (n q : Fin m → ℕ)
    (_hqn : ∀ i, q i = b ^ n i) (_hq : ∀ i, 2 ≤ q i) (_hB : 0 < rB) (_hw0 : 0 < w0)
    (_hK : 0 < K) (_hv0 : 0 < v0) (_hθ : 0 < θ) (_hH : 0 < H)
    (_hF : 0 ≤ F) (_hA : 0 ≤ A) (_hmin : 0 < wmin)
    (_hwm : ∀ i, wmin ≤ MatrixArithmetic.logWeights q i)
    (_hcount : ((K * (⌊H / w0⌋₊ + 1) *
        (realWeightedSimplex (MatrixArithmetic.logWeights q) (A * H)).card : ℕ) : ℝ) ≤
      η * (Fintype.card (InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights q) H) : ℝ))
    (selection : InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights q) H →
      InterpolationMatrix.Column w0 (MatrixArithmetic.logWeights q) H)
    (_hdet : (IrrationalityReview.RationalLogArithmeticAssembly.centeredSelectedMinor
      K w0 v0 θ F H rA rB p q selection).det ≠ 0),
    -1 + (1 - η) * A - (Arithmetic.lcmConstant * F * m / v0 +
        Arithmetic.lcmConstant * ∑ i, 1 / MatrixArithmetic.logWeights q i + 1 / wmin +
        ((K - 1 : ℕ) : ℝ) * Real.log (rB : ℝ) / w0) ≤
      Real.log ‖(IrrationalityReview.RationalLogArithmeticAssembly.centeredSelectedMinor
          K w0 v0 θ F H rA rB p q selection).det‖ /
        ((Fintype.card (InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights q) H) : ℝ) * H)

end MuBLog
