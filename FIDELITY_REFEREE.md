# Fidelity referee report: frozen statements vs the paper's statements

Date: 2026-12-04. Referee: independent fidelity check (read-only; no proof review).

> **Applied after this report.** Both MINOR items and point 7 were fixed before release: `StatementB_linear` now
> includes the rational shift `v`, the reduction Σ cᵢ log rᵢ = u·log s is stated as `StatementB_linear_reduction`,
> and `StatementD_binary_log2` was replaced by `StatementD_binary`, which covers `log s` for every rational
> `s > 0`, `s ≠ 1`. The revised statements were not re-refereed. Line numbers below refer to the pre-revision file.

Compared:
* `MuBLog/Statements.lean` (frozen statements, definitions `baseExponent`, `digit`, `greatestPrimeFactor`);
* the digit certificates `MuBLog.digit_bounds` and `MuBLog.hasSum_digits` (`MuBLog/Cor/Main.lean`);
* with the statements of the accompanying paper (preprint, 2026): Theorems A, B, Corollaries C, D, the reduction of
  linear combinations of logarithms, and the definition of μ_b.

Lean sanity checks run in a scratch file (imports the built `MuBLog.Statements`; all examples
elaborate without error):
* `Real.sSup_def`: `sSup s = if s.Nonempty ∧ BddAbove s then (sup) else 0`.
* `(0:ℝ) ^ x = 0` for `x ≠ 0` (`Real.zero_rpow`); `Nat.primeFactors 0 = ∅`.
* `greatestPrimeFactor 0 = 0`, `greatestPrimeFactor 1 = 0`, `greatestPrimeFactor 12 = 3`.
* `digit 10 (-1/4) k = 7, 5, 0` for `k = 1, 2, 3` (−1/4 = −1 + 0.75), and `digit 10 (-1/4) 0 = 9` (k = 0 is not
  d₀, but no statement uses k = 0).
* `Real.convergent` is Mathlib's `| ξ, 0 => ⌊ξ⌋ | ξ, n+1 => ⌊ξ⌋ + (convergent (fract ξ)⁻¹ n)⁻¹`, and
  `Real.convs_eq_convergent : (GenContFract.of ξ).convs n = ξ.convergent n`.
* `#print` of `StatementA`, `baseExponent`, `StatementD_runs` with coercions shown: casts are as intended
  (`↑b ^ np.1` is a natural power, `↑b ^ (-(ν * ↑np.1))` is `Real.rpow`).

I did not run `Axioms.lean` (`MuBLog/Final.olean` is not built, and building was out of scope). A grep finds no
`sorry`/`admit`/`axiom` declarations in `MuBLog/` or `vendor/`.

---

## Definitions

### `baseExponent` — PASS
`sSup {ν : ℝ | ∃ᶠ n in atTop, ∃ p : ℤ, |x − p/bⁿ| ≤ b^(−(ν·n))}` is the paper's
μ_b(x) = sup{ν : |x − p/bⁿ| ≤ b^{−nν} for some p, for infinitely many n} ("infinitely many n" = `∃ᶠ n in atTop`).
* For b ≥ 2 the base is positive, so `rpow` is the usual power; `n` is cast ℕ → ℝ.
* The set is downward closed (b^{−νn} is decreasing in ν for n ≥ 0) and contains every ν ≤ 1 (rounding gives error
  ≤ ½ b^{−n}), so it is nonempty.
* Non-degeneracy of `= 1`: Mathlib's `sSup` returns 0 for empty or unbounded sets, so `baseExponent b x = 1` forces the
  set to be nonempty, bounded above, with supremum exactly 1. The statement is therefore not vacuous and not satisfiable
  by the junk value. (Remark: for x a b-adic rational the true μ_b is ∞ but `baseExponent` returns 0; irrelevant here,
  since every x in the statements is irrational. The README could mention the convention.)

### `digit` — PASS
`digit b x k = ⌊bᵏx⌋ − b⌊b^{k−1}x⌋` (ℕ subtraction in the exponent; only k ≥ 1 is used anywhere).
* Since bᵏ⌊x⌋ ∈ ℤ, `digit b x k = ⌊bᵏ{x}⌋ − b⌊b^{k−1}{x}⌋`: the greedy base-b digits of the fractional part, i.e. the
  d_k of x = d₀ + Σ_{k≥1} d_k b^{−k} with d₀ = ⌊x⌋. Correct for negative x (checked on −1/4 above).
* Certificates: `digit_bounds` gives 0 ≤ d_k < b for k ≥ 1; `hasSum_digits` gives
  HasSum (k ↦ d_{k+1} b^{−(k+1)}) (x − ⌊x⌋) (zpow with exponent `-((k:ℤ)+1)`, correct). For irrational x the expansion
  with digits in {0,…,b−1} is unique, so `digit` is exactly the paper's d_k. (For b-adic rationals it picks the terminating
  expansion; irrelevant.)
* Every statement uses k ≥ 1 only: D(a) uses k ∈ [n+1, ⌊(1+ε)n⌋], D(b)/others use `Finset.Icc 1 N` and k+1.

### `greatestPrimeFactor` — PASS
`q.primeFactors.sup id`: the largest prime factor for q ≥ 2, 0 for q ∈ {0, 1}. In C the q_k tend to ∞ and the
convergent denominators also tend to ∞, so the junk values only matter at finitely many k.

---

## Statements

### Theorem A, finiteness form (`StatementA`) — PASS
∀ r ∈ ℚ, 0 < r, r ≠ 1, ∀ b ∈ ℕ, b ≥ 2, ∀ ν ∈ ℝ, ν > 1: {(n,p) ∈ ℕ × ℤ : |log r − p/bⁿ| ≤ b^{−νn}}.Finite.
Exactly the paper's inequality with the same quantifiers; no coprimality hypotheses (as the paper stresses).

### Theorem A, exponent form (`StatementA_exponent`) — PASS
μ_b(log r) = 1 for r ∈ ℚ_{>0}∖{1}, b ≥ 2. Non-degenerate by the `sSup` discussion above.

### Theorem B (`StatementB`) — PASS
∀ s ∈ ℚ_{>0}∖{1}, u ∈ ℚ∖{0}, v ∈ ℚ, ∀ S : Finset ℕ, ∀ ε > 0, ∃ Q, ∀ q ≥ Q with `q.primeFactors ⊆ S`, ∀ p ∈ ℤ:
q^{−(1+ε)} < |u log s + v − p/q|.
* S is any finite set of naturals rather than of primes: equivalent (only the primes in S matter).
* q = 0: `Nat.primeFactors 0 = ∅ ⊆ S`, but Q is existential, so the prover may (and must) take Q ≥ 1 if needed; this
  only makes the statement harder, never vacuous. (In fact at q = 0 both sides read `0 < |x|`, true anyway.)
* p is not required coprime to q: stronger, matching the paper ("for all p ∈ ℤ").

### Theorem B, x ∉ ℚ (`StatementB_irrational`) — PASS

### Theorem B, μ_b(x) = 1 (`StatementB_exponent`) — PASS

### Theorem B for linear combinations (`StatementB_linear`) — MINOR
∀ k, c, r : Fin k → ℚ with r i > 0 and Σ cᵢ log rᵢ ≠ 0 (as a real number), the Ridout bound holds for Σ cᵢ log rᵢ.
* The hypothesis "nonzero" is correctly read as the *value* being nonzero (coefficient-wise nonzero would make the
  statement false, e.g. log 2 + log ½). Matches the paper's reduction of linear combinations.
* Deviation: the paper says Theorem B covers every nonzero Σ c_k log r_k "plus any rational shift". The formal statement
  has no shift v. Mathematically the shifted case equals u·log s + v and is covered by `StatementB`, but only after the
  Cor. 12 rewriting, which is internal to the proof of `statementB_linear` and not exposed. The consequences x ∉ ℚ and
  μ_b(x) = 1 (and C, D) for linear combinations are likewise not stated separately.
* Suggested fix (strictly stronger, same proof plus `smoothBound_affine`):

  ```lean
  def StatementB_linear : Prop :=
    ∀ (k : ℕ) (c : Fin k → ℚ) (r : Fin k → ℚ), (∀ i, 0 < r i) →
      (∑ i, (c i : ℝ) * Real.log (r i : ℝ)) ≠ 0 → ∀ v : ℚ,
      ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε →
        ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → q.primeFactors ⊆ S → ∀ p : ℤ,
          (q : ℝ) ^ (-(1 + ε)) <
            |((∑ i, (c i : ℝ) * Real.log (r i : ℝ)) + v) - (p : ℝ) / q|
  ```

  or, better, expose the reduction itself as a theorem (not a frozen statement):
  `∀ k c r, (∀ i, 0 < r i) → Σ ≠ 0 → ∃ s u : ℚ, 0 < s ∧ s ≠ 1 ∧ u ≠ 0 ∧ Σ = u * Real.log s`,
  which transfers every s,u,v-statement (B, B_irrational, B_exponent, C, D) to shifted linear combinations at once.
  If the file stays frozen, the README should say this.

### Corollary C (`StatementC`) — PASS
∀ s,u,v as in B, δ > 0, p : ℕ → ℤ, q : ℕ → ℕ with q → ∞ and *eventually* |x − p_k/q_k| ≤ q_k^{−(1+δ)}:
P(q_k) → ∞.
* "Eventually" in the hypothesis is weaker than the paper's "for all k": the formal theorem is stronger. Fine.
* p_k/q_k need not be in lowest terms: stronger (and true, since B allows any p). Fine.

### Corollary C for convergents (`StatementC_convergents`) — PASS
P((`Real.convergent x k`).den) → ∞. `Real.convergent` agrees with the regular continued-fraction convergents
(`Real.convs_eq_convergent`), and `.den` is the reduced denominator, which for convergents equals the continuant
q_k (`MuBLog/Cor/Convergents.lean` proves this for irrational x). the paper's "δ = 1" is an internal remark, not
part of the statement.

### Corollary D(a) (`StatementD_runs`) — PASS
∀ ε > 0, eventually in n: ¬(∀ k, n+1 ≤ k ≤ ⌊(1+ε)n⌋₊ → d_k = d_{n+1}).
* "All equal" is expressed as "all equal to d_{n+1}": equivalent.
* Small n: when ⌊(1+ε)n⌋ ≤ n+1 the run has ≤ 1 digit and the negated statement is false (or the range is empty and
  `¬∀` is false); this is harmless because the claim is `∀ᶠ n in atTop`, and εn ≥ 2 eventually. Not vacuous.
* `Nat.floor` of the nonnegative real (1+ε)n is the intended ⌊(1+ε)n⌋.

### Corollary D(b) (`StatementD_changes`) — PASS
#{k ∈ [1, N] : d_k ≠ d_{k+1}} / log N → ∞ (as N : ℕ → ∞).
* the paper writes #{k ≤ N}; the formal count starts at k = 1 (d₀ = ⌊x⌋ is not a digit). Differs by at most 1; harmless.
* log N = 0 for N ≤ 1 (division by 0 gives 0 in Lean), irrelevant to a limit at ∞.

### Corollary D, other digits (`StatementD_other`) — PASS
∀ d : ℤ, #{k ∈ [1, N] : d_k ≠ d} / log N → ∞. Quantifying over all integers d (not only 0..b−1) is stronger; for d
outside the digit range the count is N, so it stays true.

### Corollary D, binary (`StatementD_binary_log2`) — MINOR
For d ∈ {0, 1}: #{k ∈ [1, N] : d_k(log 2, base 2) = d} / log N → ∞. Correct for log 2.
* the paper also names "log 3, log(3/2), …". These are not stated explicitly, but follow from `StatementD_other` with
  b = 2 plus `digit_bounds` (in base 2, d_k = 0 ⇔ d_k ≠ 1). Cosmetic.
* Optional fix: generalize to `∀ s : ℚ, 0 < s → s ≠ 1 → ∀ d : ℤ, d = 0 ∨ d = 1 → Tendsto (… digit 2 (Real.log s) k = d …)`.

---

## Completeness against the paper
Present: A (both forms), B (bound, x ∉ ℚ, μ_b = 1, linear combinations), C (general and convergents), D (a), (b), the
"every digit d" consequence, and the binary log 2 instance. "No coprimality between p and b, or b and r₁r₂" is honoured
(no such hypotheses). The identity μ_b = 1 + limsup(−log‖bⁿx‖)/(n log b) in the notation paragraph is a definition
remark, not a claim, and is rightly omitted.

Missing / weaker (all minor): the rational shift for linear combinations, and the irrationality / μ_b / C / D
consequences for linear combinations as separate statements; explicit binary statements for log 3, log(3/2), ….

No statement is trivially true, vacuous, or weaker than its informal counterpart in a substantive way. Several are
slightly stronger (eventual hypothesis in C, unreduced p/q, any finite S ⊆ ℕ, any d ∈ ℤ).

## Points the README should mention
1. `digit b x k` is meaningful for k ≥ 1 only (`digit b x 0 = (1−b)⌊x⌋`, not d₀); d₀ = ⌊x⌋ is implicit via
   `hasSum_digits`. For b-adic rationals it gives the terminating expansion.
2. `baseExponent` uses Mathlib's `sSup` (0 for empty/unbounded sets), so it returns 0 rather than ∞ for b-adic
   rationals; `= 1` is non-degenerate.
3. `greatestPrimeFactor q = 0` for q ∈ {0, 1}.
4. Counts in D use k ∈ [1, N] (the paper's "k ≤ N"); `Real.log N = 0` for N ≤ 1.
5. `StatementB_linear` has no rational shift; the shifted case and the ∉ ℚ / μ_b / C / D consequences for linear
   combinations follow via Σ cᵢ log rᵢ = u·log s (LJZ Cor. 12), proved inside `statementB_linear` but not stated.
6. Only log 2 is stated explicitly in base 2; other logs follow from `StatementD_other` + `digit_bounds`.
7. Typo in a frozen docstring: `Statements.lean` line 26 says `digit_bounds`/`hasSum_digits` are in
   `MuBLog/Final.lean`; they are in `MuBLog/Cor/Main.lean`.
8. The paper labels A–D conditional on the moving-centre interpolation theorem of Liu–Jiang–Zhang. The README should say which interpolation theorem the Lean
   proof actually uses (the vendored `vendor/rational_log`, `OAI017ReviewDelivery`) and report the `#print axioms`
   output of `Axioms.lean` (not run by this referee: `MuBLog/Final.olean` was not built).

## Grades
| Item | Grade |
|---|---|
| `baseExponent` | PASS |
| `digit` (+ `digit_bounds`, `hasSum_digits`) | PASS |
| `greatestPrimeFactor` | PASS |
| `StatementA` | PASS |
| `StatementA_exponent` | PASS |
| `StatementB` | PASS |
| `StatementB_irrational` | PASS |
| `StatementB_exponent` | PASS |
| `StatementB_linear` | MINOR (no rational shift) |
| `StatementC` | PASS |
| `StatementC_convergents` | PASS |
| `StatementD_runs` | PASS |
| `StatementD_changes` | PASS |
| `StatementD_other` | PASS |
| `StatementD_binary_log2` | MINOR (only log 2 explicit) |

**Overall verdict: PASS (with 2 MINOR remarks).** The frozen statements faithfully express Theorems A, B, Corollaries C,
D of the paper. No FAIL items. The only gaps are the missing rational shift in the linear-combination form and the
binary instance limited to log 2, both recoverable from the other statements and worth a README sentence.
