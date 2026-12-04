import Mathlib

/-!
# Frozen statements (frozen 2026-12-04; revised once after the fidelity referee, see README)

The statements of Theorems A–D of the accompanying paper (preprint, 2026), written against plain
Mathlib definitions only (`Real.log`, `Irrational`, `Real.convergent`, `Nat.primeFactors`,
floors and real powers). Nothing in this file depends on the upstream libraries.

Notation follows the paper: `b` is the base, `r` and `s` are positive rationals, and
`x = u · log s + v`.
-/

open Filter

namespace MuBLog

/-- The base-`b` irrationality exponent of the paper (Yu's definition):
`μ_b(x) = sup {ν : |x − p/bⁿ| ≤ b^(−nν) for some p ∈ ℤ, for infinitely many n}`. -/
noncomputable def baseExponent (b : ℕ) (x : ℝ) : ℝ :=
  sSup {ν : ℝ | ∃ᶠ n : ℕ in atTop, ∃ p : ℤ,
    |x - (p : ℝ) / (b : ℝ) ^ n| ≤ (b : ℝ) ^ (-(ν * n))}

/-- The `k`-th digit (`k ≥ 1`) of `x` in base `b`, i.e. `d_k` in
`x = d₀ + Σ_{k ≥ 1} d_k b^(−k)` with `d₀ = ⌊x⌋` and `d_k ∈ {0, …, b − 1}`
(see `MuBLog.digit_bounds` and `MuBLog.hasSum_digits` in `MuBLog/Cor/Main.lean`). -/
noncomputable def digit (b : ℕ) (x : ℝ) (k : ℕ) : ℤ :=
  ⌊(b : ℝ) ^ k * x⌋ - (b : ℤ) * ⌊(b : ℝ) ^ (k - 1) * x⌋

/-- The greatest prime factor of `q` (`0` for `q ∈ {0, 1}`). -/
def greatestPrimeFactor (q : ℕ) : ℕ := q.primeFactors.sup id

/-- **Theorem A** (finiteness form). For every rational `r > 0` with `r ≠ 1`, every integer base
`b ≥ 2` and every real `ν > 1`, only finitely many `(n, p) ∈ ℕ × ℤ` satisfy
`|log r − p/bⁿ| ≤ b^(−nν)`. -/
def StatementA : Prop :=
  ∀ r : ℚ, 0 < r → r ≠ 1 → ∀ b : ℕ, 2 ≤ b → ∀ ν : ℝ, 1 < ν →
    {np : ℕ × ℤ | |Real.log (r : ℝ) - (np.2 : ℝ) / (b : ℝ) ^ np.1| ≤
      (b : ℝ) ^ (-(ν * np.1))}.Finite

/-- **Theorem A** (exponent form): `μ_b(log r) = 1`. -/
def StatementA_exponent : Prop :=
  ∀ r : ℚ, 0 < r → r ≠ 1 → ∀ b : ℕ, 2 ≤ b → baseExponent b (Real.log (r : ℝ)) = 1

/-- **Theorem B** (Ridout-type bound). Let `x = u · log s + v` with `s ∈ ℚ_{>0} ∖ {1}`,
`u ∈ ℚ ∖ {0}`, `v ∈ ℚ`. For every finite set `S` (of primes) and every `ε > 0`, the bound
`|x − p/q| > q^(−1−ε)` holds for all `p ∈ ℤ` and all sufficiently large `q` whose prime factors
all lie in `S`. -/
def StatementB : Prop :=
  ∀ s : ℚ, 0 < s → s ≠ 1 → ∀ u : ℚ, u ≠ 0 → ∀ v : ℚ,
    ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → q.primeFactors ⊆ S → ∀ p : ℤ,
        (q : ℝ) ^ (-(1 + ε)) < |((u : ℝ) * Real.log (s : ℝ) + v) - (p : ℝ) / q|

/-- Theorem B, consequence: `x ∉ ℚ`. -/
def StatementB_irrational : Prop :=
  ∀ s : ℚ, 0 < s → s ≠ 1 → ∀ u : ℚ, u ≠ 0 → ∀ v : ℚ,
    Irrational ((u : ℝ) * Real.log (s : ℝ) + v)

/-- Theorem B, consequence: `μ_b(x) = 1` for every base `b ≥ 2`. -/
def StatementB_exponent : Prop :=
  ∀ s : ℚ, 0 < s → s ≠ 1 → ∀ u : ℚ, u ≠ 0 → ∀ v : ℚ, ∀ b : ℕ, 2 ≤ b →
    baseExponent b ((u : ℝ) * Real.log (s : ℝ) + v) = 1

/-- Every nonzero `ℚ`-linear combination `Σ c_k log r_k` of
logarithms of positive rationals equals `u · log s` with `s ∈ ℚ_{>0} ∖ {1}` and `u ∈ ℚ ∖ {0}`. So every
statement below about `u · log s + v` applies to `Σ c_k log r_k + v`. -/
def StatementB_linear_reduction : Prop :=
  ∀ (k : ℕ) (c : Fin k → ℚ) (r : Fin k → ℚ), (∀ i, 0 < r i) →
    (∑ i, (c i : ℝ) * Real.log (r i : ℝ)) ≠ 0 →
    ∃ s u : ℚ, 0 < s ∧ s ≠ 1 ∧ u ≠ 0 ∧
      (∑ i, (c i : ℝ) * Real.log (r i : ℝ)) = (u : ℝ) * Real.log (s : ℝ)

/-- Theorem B for every nonzero `ℚ`-linear combination `Σ c_k log r_k` of logarithms of positive
rationals, plus any rational shift `v` (the paper). -/
def StatementB_linear : Prop :=
  ∀ (k : ℕ) (c : Fin k → ℚ) (r : Fin k → ℚ), (∀ i, 0 < r i) →
    (∑ i, (c i : ℝ) * Real.log (r i : ℝ)) ≠ 0 → ∀ v : ℚ,
    ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → q.primeFactors ⊆ S → ∀ p : ℤ,
        (q : ℝ) ^ (-(1 + ε)) <
          |((∑ i, (c i : ℝ) * Real.log (r i : ℝ)) + v) - (p : ℝ) / q|

/-- **Corollary C.** If `q_k → ∞` and `|x − p_k/q_k| ≤ q_k^(−1−δ)` (eventually) for a fixed
`δ > 0`, then the greatest prime factor of `q_k` tends to infinity. -/
def StatementC : Prop :=
  ∀ s : ℚ, 0 < s → s ≠ 1 → ∀ u : ℚ, u ≠ 0 → ∀ v : ℚ,
    ∀ δ : ℝ, 0 < δ → ∀ p : ℕ → ℤ, ∀ q : ℕ → ℕ, Tendsto q atTop atTop →
      (∀ᶠ k in atTop,
        |((u : ℝ) * Real.log (s : ℝ) + v) - (p k : ℝ) / q k| ≤ (q k : ℝ) ^ (-(1 + δ))) →
      Tendsto (fun k => greatestPrimeFactor (q k)) atTop atTop

/-- Corollary C for the continued-fraction convergents of `x`. -/
def StatementC_convergents : Prop :=
  ∀ s : ℚ, 0 < s → s ≠ 1 → ∀ u : ℚ, u ≠ 0 → ∀ v : ℚ,
    Tendsto (fun k => greatestPrimeFactor
      (Real.convergent ((u : ℝ) * Real.log (s : ℝ) + v) k).den) atTop atTop

/-- **Corollary D(a).** For every `ε > 0` and all large `n`, the digits
`d_{n+1}, …, d_{⌊(1+ε)n⌋}` of `x` in base `b` are not all equal. -/
def StatementD_runs : Prop :=
  ∀ s : ℚ, 0 < s → s ≠ 1 → ∀ u : ℚ, u ≠ 0 → ∀ v : ℚ, ∀ b : ℕ, 2 ≤ b →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ¬ ∀ k : ℕ, n + 1 ≤ k → k ≤ ⌊(1 + ε) * n⌋₊ →
        digit b ((u : ℝ) * Real.log (s : ℝ) + v) k =
          digit b ((u : ℝ) * Real.log (s : ℝ) + v) (n + 1)

/-- **Corollary D(b).** `C_b(N) / log N → ∞`, where `C_b(N) = #{1 ≤ k ≤ N : d_k ≠ d_{k+1}}`. -/
def StatementD_changes : Prop :=
  ∀ s : ℚ, 0 < s → s ≠ 1 → ∀ u : ℚ, u ≠ 0 → ∀ v : ℚ, ∀ b : ℕ, 2 ≤ b →
    Tendsto (fun N : ℕ =>
      ((((Finset.Icc 1 N).filter fun k =>
          digit b ((u : ℝ) * Real.log (s : ℝ) + v) k ≠
            digit b ((u : ℝ) * Real.log (s : ℝ) + v) (k + 1)).card : ℕ) : ℝ) /
        Real.log N) atTop atTop

/-- **Corollary D**, last item: for every digit `d`, `#{1 ≤ k ≤ N : d_k ≠ d} / log N → ∞`. -/
def StatementD_other : Prop :=
  ∀ s : ℚ, 0 < s → s ≠ 1 → ∀ u : ℚ, u ≠ 0 → ∀ v : ℚ, ∀ b : ℕ, 2 ≤ b → ∀ d : ℤ,
    Tendsto (fun N : ℕ =>
      ((((Finset.Icc 1 N).filter fun k =>
          digit b ((u : ℝ) * Real.log (s : ℝ) + v) k ≠ d).card : ℕ) : ℝ) /
        Real.log N) atTop atTop

/-- Corollary D in base 2: for `log s` (e.g. `log 2`, `log 3`, `log (3/2)`), the number of `0`s, and
the number of `1`s, among the first `N` binary digits each exceed every constant multiple of
`log N`. -/
def StatementD_binary : Prop :=
  ∀ s : ℚ, 0 < s → s ≠ 1 → ∀ d : ℤ, d = 0 ∨ d = 1 →
    Tendsto (fun N : ℕ =>
      ((((Finset.Icc 1 N).filter fun k => digit 2 (Real.log (s : ℝ)) k = d).card : ℕ) : ℝ) /
        Real.log N) atTop atTop

end MuBLog
