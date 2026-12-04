# The base-b irrationality exponent of log r is one (Lean 4)

A Lean 4 + Mathlib proof, accompanying the paper *The base-b irrationality exponent of log r is one* (accompanying
paper, preprint, 2026), of the following results.

* **Theorem A.** For every rational r > 0 with r ≠ 1, every integer base b ≥ 2 and every real ν > 1, only finitely many
  (n, p) ∈ ℕ × ℤ satisfy |log r − p/bⁿ| ≤ b^(−nν). Hence μ_b(log r) = 1.
* **Theorem B** (Ridout type). Let x = u·log s + v with s ∈ ℚ_{>0}∖{1}, u ∈ ℚ∖{0}, v ∈ ℚ. For every finite set S of primes
  and every ε > 0, |x − p/q| > q^(−1−ε) for all p ∈ ℤ and all sufficiently large q whose prime factors lie in S. Hence
  x ∉ ℚ and μ_b(x) = 1 for every b ≥ 2. This covers every nonzero ℚ-linear combination Σ c_k log r_k of logarithms of
  positive rationals, plus any rational shift.
* **Corollary C.** If q_k → ∞ and |x − p_k/q_k| ≤ q_k^(−1−δ) for a fixed δ > 0, then the greatest prime factor of q_k
  tends to infinity; in particular for the continued-fraction convergents of x.
* **Corollary D.** In base b, the digits d_{n+1}, …, d_{⌊(1+ε)n⌋} of x are not all equal for large n; the number of
  digit changes up to N divided by log N tends to infinity; for every digit d, #{k ≤ N : d_k ≠ d}/log N → ∞. In base 2,
  the counts of 0s and of 1s among the first N binary digits of log s (log 2, log 3, log(3/2), …) each exceed every
  constant multiple of log N.

All theorems are checked with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). No file uses
`sorry`, `admit`, `axiom` or `native_decide`.

**Theorem A is unconditional in Lean.** The paper relies on the moving-centre interpolation theorem of Liu–Jiang–Zhang.
Here that input is the theorem
`OAI.PiExponent.DistinctMultiplicative.Degree.Weighted.eventual_interpolation_of_separated_weights`, which is
*proved* inside the vendored library `vendor/rational_log/` (standard axioms). It is not a hypothesis.

## Main theorems

The statements are in `MuBLog/Statements.lean`. They use only Mathlib definitions (`Real.log`, `Irrational`,
`Real.convergent`, `Nat.primeFactors`, floors, real powers) and three short local definitions in the same file:

```lean
noncomputable def MuBLog.baseExponent (b : ℕ) (x : ℝ) : ℝ :=
  sSup {ν : ℝ | ∃ᶠ n : ℕ in atTop, ∃ p : ℤ, |x - (p : ℝ) / (b : ℝ) ^ n| ≤ (b : ℝ) ^ (-(ν * n))}
noncomputable def MuBLog.digit (b : ℕ) (x : ℝ) (k : ℕ) : ℤ :=      -- d_k, for k ≥ 1
  ⌊(b : ℝ) ^ k * x⌋ - (b : ℤ) * ⌊(b : ℝ) ^ (k - 1) * x⌋
def MuBLog.greatestPrimeFactor (q : ℕ) : ℕ := q.primeFactors.sup id
```

`digit` is certified by `MuBLog.digit_bounds` (0 ≤ d_k < b for k ≥ 1) and `MuBLog.hasSum_digits`
(Σ_{k≥1} d_k b^(−k) = x − ⌊x⌋).

The proofs are in `MuBLog/Final.lean`; `MuBLog.main` is the conjunction of all of them.

| Result | Statement | Theorem |
|---|---|---|
| A, finiteness | `MuBLog.StatementA` | `MuBLog.theoremA` |
| A, μ_b(log r) = 1 | `MuBLog.StatementA_exponent` | `MuBLog.theoremA_exponent` |
| B | `MuBLog.StatementB` | `MuBLog.theoremB` |
| B, x ∉ ℚ | `MuBLog.StatementB_irrational` | `MuBLog.theoremB_irrational` |
| B, μ_b(x) = 1 | `MuBLog.StatementB_exponent` | `MuBLog.theoremB_exponent` |
| B for Σ c_k log r_k + v | `MuBLog.StatementB_linear` | `MuBLog.theoremB_linear` |
| Σ c_k log r_k = u·log s | `MuBLog.StatementB_linear_reduction` | `MuBLog.theoremB_linear_reduction` |
| C | `MuBLog.StatementC` | `MuBLog.corollaryC` |
| C, convergents | `MuBLog.StatementC_convergents` | `MuBLog.corollaryC_convergents` |
| D, digit runs | `MuBLog.StatementD_runs` | `MuBLog.corollaryD_runs` |
| D, digit changes | `MuBLog.StatementD_changes` | `MuBLog.corollaryD_changes` |
| D, other digits | `MuBLog.StatementD_other` | `MuBLog.corollaryD_other` |
| D, base 2 | `MuBLog.StatementD_binary` | `MuBLog.corollaryD_binary` |

For example:

```lean
def MuBLog.StatementA : Prop :=
  ∀ r : ℚ, 0 < r → r ≠ 1 → ∀ b : ℕ, 2 ≤ b → ∀ ν : ℝ, 1 < ν →
    {np : ℕ × ℤ | |Real.log (r : ℝ) - (np.2 : ℝ) / (b : ℝ) ^ np.1| ≤
      (b : ℝ) ^ (-(ν * np.1))}.Finite

def MuBLog.StatementB : Prop :=
  ∀ s : ℚ, 0 < s → s ≠ 1 → ∀ u : ℚ, u ≠ 0 → ∀ v : ℚ,
    ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → q.primeFactors ⊆ S → ∀ p : ℤ,
        (q : ℝ) ^ (-(1 + ε)) < |((u : ℝ) * Real.log (s : ℝ) + v) - (p : ℝ) / q|
```

`Axioms.lean` prints the axioms of every final theorem.

## Layout

```
MuBLog/Statements.lean      the statements (plain Mathlib)
MuBLog/Interface.lean       PowerDenominatorLowerBound x b: Theorem A in Yu's eventual form
MuBLog/ArithInterface.lean  ArithStatement: the common-base arithmetic lower bound for the cleared log minor
MuBLog/Yu/                  Yu's ring-divisibility lemma (row_decomposition_dvd_det), Taylor-coefficient integrality
MuBLog/Arith/               r-twisted row decomposition, b^κ ∣ det, arithmetic lower bound  → MuBLog.Arith.arith
MuBLog/Param/               parameters, interpolation, analytic bound, contradiction
                            → MuBLog.Param.log_power_bound_of_arith
MuBLog/Cor/                 finiteness/exponent forms of A; B (covering lemma, affine transfer); C; D
                            → MuBLog.Cor.all_of_powerBound
MuBLog/Final.lean           assembly
vendor/rational_log/        r52367950-max/rational-log-irrationality, unmodified (Lake path dependency)
```

About 2700 lines of new Lean on top of the vendored library.

## How the proof is built

The proof follows Yu's argument for μ_b(π) = 1 (Y.-K. Yu, Hexagon 2612.00356), with the Liu–Jiang–Zhang moving-centre
interpolation (arXiv 2610.10192) in place of the constant-centre interpolation of OpenAI's proof that μ(π) = 2.

From the vendored library (a Lean proof that μ(log r) = 2 for every rational r) we use:

* the interpolation theorem `eventual_interpolation_of_separated_weights` with centres r^j and j·p_i/q_i, and the bridge
  `RationalLogMatrixBridge.rationalBase_nonzero_centeredSelectedMinor` to a nonzero minor;
* the analytic upper bound `RationalLogAsymptotic.actual_minor_analytic_bound`, which needs only ν ≥ 0;
* its parameter construction and denominator-clearing lemmas, and the OpenAI OAI017 library underneath.

Its μ = 2 arithmetic bound is **not** used. It is replaced by Yu's common-base divisibility lemma, applied to the
r-twisted row decomposition (`MuBLog/Arith`). The label vectors carry the extra factor r₁^(jh) r₂^((K−1−j)h), which
depends only on the row block j and the column.

## Differences from the paper

* **Parameters.** As in Yu's Lean code, the parameters are the vendored library's μ = 2 parameters at the exponent
  ν + 1. The μ = 2 gap at ν + 1, (ν+1)(A(1−η) − θ) − (1 − θ), equals Yu's gap ν(A(1−η) − θ) − (1 − A(1−η)). The label
  cap K(1 + ⌊H/w₀⌋)N_A(H) ≤ ηM is derived from "collision rate > 1", not from the separate condition
  2(m+1)KA^m < η/2.
* **Denominator.** The clearing denominator is Π lcm(1, …, T_i)^⌊H/w_i⌋ (the vendored library's), not
  lcm(1, …, T_i − 1). This adds Λ Σ_i 1/w_i to the arithmetic error; the term tends to 0 with min w_i.
* **Analytic constants.** The radius and error constants are the vendored library's, for example radius
  4(|log r| + 1) + 1 and log(2K) in place of log K. Only their limits matter.
* **Theorem A** is first proved in Yu's eventual form (`MuBLog.PowerDenominatorLowerBound`), then converted to the
  finiteness and exponent forms (`MuBLog/Cor/Transfer.lean`).
* **Theorem B** is proved for x = u·log s + v by an affine transfer (`smoothBound_affine`).

## Notes on the formal statements

An independent fidelity referee compared the statements with the paper (`FIDELITY_REFEREE.md`: PASS, two minor
remarks, both applied before release; the revised wording was not re-refereed).

* `digit b x k` is meaningful only for k ≥ 1 (d₀ = ⌊x⌋); the digit counts in D run over k ∈ [1, N].
* `baseExponent` is a Mathlib `sSup`. For the numbers here the set is nonempty and bounded, so `= 1` is the true
  supremum.
* `greatestPrimeFactor` is 0 for q ∈ {0, 1}.
* In B the set S may be any finite set of naturals (non-primes are harmless), and C assumes the approximation only
  eventually. Both are slight strengthenings.

## Versions and build

* Lean `leanprover/lean4:v4.34.1`; Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` (the vendored library's).
* Vendored: r52367950-max/rational-log-irrationality `f8f03e21a68eada5e94390d1ea0692dba9a83b2b`
  (`lean-oai017/portable_project`). Ported from YinkaiYu/pi-base-b-irrationality-exponent
  `e6b9f208e1f7d6c7d5499b630c069548b51b3bdd` (Lean 4.36.0).

```
lake exe cache get
LEAN_NUM_THREADS=4 lake build              # about 9800 jobs; the vendored library takes ~1.5 h on first build
LEAN_NUM_THREADS=4 lake env lean Axioms.lean
```

## Licence and provenance

Apache-2.0 (`LICENSE`), as for both sources; see `NOTICE`. The vendored library, Yu's code and the OpenAI library are
AI-generated and not reviewed by humans; every theorem used from them is re-checked by the Lean kernel in this build.
See `TRUST.md`.
