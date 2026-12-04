-- Adapted from YinkaiYu/pi-base-b-irrationality-exponent (Apache-2.0), file ResearchRestrictedParameters.lean; modified.
-- Parts adapted from r52367950-max/rational-log-irrationality (Apache-2.0), file RationalLogParameters.lean; modified.
import RationalLogParameters

/-!
# Parameters for the base-`b` exponent of `log r` (Yu's Lemma 4.1)

Yu's trick: OAI's parameters at exponent `ν + 1` (for which OAI's existence theorem applies,
since `ν + 1 > 2`) satisfy Yu's gap
`ν (A(1−η) − θ) − (1 − A(1−η)) = (ν+1)(A(1−η) − θ) − (1 − θ) > 0`.

We therefore take the base library's height-aware `FixedParameters (ν + 1)` for
`R0 = baseRadius r`, `logDen = denominatorHeight r` and select the denominators among
powers `b ^ e` that approximate `log r` to exponent `ν` (not `ν + 1`).

To reuse the base library's interpolation geometry verbatim, the selection is packaged as a
`SelectedParameters 0 (ν + 1) …` whose numerators are all `0` (the geometry depends only on
the denominators); the actual numerators and the exponent-`ν` approximations are separate
fields of `MuData`.
-/

set_option autoImplicit false

namespace MuBLog.Param

open OAI.PiExponent RationalLogReview Filter

/-- Successive selection from a cofinal family of good pairs. -/
theorem exists_successive_good (Good : ℤ × ℕ → Prop)
    (hgood : ∀ X : ℝ, ∃ a : ℤ × ℕ, Good a ∧ 2 ≤ a.2 ∧ X < Real.log a.2)
    (T : List ℝ → ℝ) :
    ∃ p : ℕ → ℤ, ∃ q : ℕ → ℕ, ∀ n,
      Good (p n, q n) ∧ 2 ≤ q n ∧ 1 ≤ Nat.ceil (Real.log (q n)) ∧
      T (((List.range n).reverse).map
        (fun i => ((Nat.ceil (Real.log (q i))) : ℝ))) <
          ((Nat.ceil (Real.log (q n))) : ℝ) := by
  classical
  let wt : ℤ × ℕ → ℝ := fun a => (Nat.ceil (Real.log a.2) : ℝ)
  let Good' : ℤ × ℕ → Prop := fun a =>
    Good a ∧ 2 ≤ a.2 ∧ 1 ≤ Nat.ceil (Real.log a.2)
  have hex (L : List (ℤ × ℕ)) :
      ∃ a : ℤ × ℕ, Good' a ∧ T (L.map wt) < wt a := by
    obtain ⟨a, ha, hq, hlog⟩ := hgood (max 1 (T (L.map wt)))
    have hceil : Real.log a.2 ≤ (Nat.ceil (Real.log a.2) : ℝ) := Nat.le_ceil _
    have hone : 1 < (Nat.ceil (Real.log a.2) : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hlog hceil)
    have hnat : 1 ≤ Nat.ceil (Real.log a.2) := by exact_mod_cast le_of_lt hone
    exact ⟨a, ⟨ha, hq, hnat⟩,
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hlog hceil)⟩
  let next : List (ℤ × ℕ) → ℤ × ℕ := fun L => (hex L).choose
  have hnext (L : List (ℤ × ℕ)) : Good' (next L) ∧ T (L.map wt) < wt (next L) :=
    (hex L).choose_spec
  let hist : ℕ → List (ℤ × ℕ) := Nat.rec [] (fun _ L => next L :: L)
  let a : ℕ → ℤ × ℕ := fun n => next (hist n)
  have hhist (n : ℕ) : hist n = (List.range n).reverse.map a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change a n :: hist n = (List.range (n + 1)).reverse.map a
      rw [ih]
      simp [List.range_succ, List.reverse_append]
  refine ⟨fun n => (a n).1, fun n => (a n).2, fun n => ?_⟩
  have hgood' : Good' (a n) := (hnext (hist n)).1
  refine ⟨hgood'.1, hgood'.2.1, hgood'.2.2, ?_⟩
  have hbound := (hnext (hist n)).2
  have hmap : (hist n).map wt = (List.range n).reverse.map (wt ∘ a) := by
    rw [hhist, List.map_map]
  rw [hmap] at hbound
  exact hbound

theorem exists_normalized_good (Good : ℤ × ℕ → Prop)
    (hgood : ∀ X : ℝ, ∃ a : ℤ × ℕ, Good a ∧ 2 ≤ a.2 ∧ X < Real.log a.2) (X D : ℝ) :
    ∃ p : ℕ → ℤ, ∃ q : ℕ → ℕ, ∃ w : ℕ → ℝ,
      w 0 = 1 ∧
      (∀ n, w (n + 1) = (Nat.ceil (Real.log (q n)) : ℝ)) ∧
      (∀ n, Good (p n, q n) ∧ 2 ≤ q n ∧ X < w (n + 1)) ∧
      (∀ i, 1 ≤ w i) ∧
      (∀ i, 0 < i → D * (∏ j ∈ Finset.range i, w j) < w i) := by
  obtain ⟨p, q, h⟩ := exists_successive_good Good hgood (fun L => max X (D * L.prod))
  refine ⟨p, q, normalizedLogWeights q, rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro n
    refine ⟨(h n).1, (h n).2.1, ?_⟩
    exact lt_of_le_of_lt (le_max_left _ _) (h n).2.2.2
  · intro i
    cases i with
    | zero => simp
    | succ n =>
      change (1 : ℝ) ≤ (Nat.ceil (Real.log (q n)) : ℝ)
      exact_mod_cast (h n).2.2.1
  · intro i hi
    cases i with
    | zero => omega
    | succ n =>
      have hprod := lt_of_le_of_lt (le_max_right _ _) (h n).2.2.2
      rw [reverse_logWeights_prod] at hprod
      exact hprod

/-- Base-`b` approximations of `log r` at exponent `ν` with large denominators. -/
def BadPowers (r : ℚ) (b : ℕ) (nu : ℝ) : Prop :=
  ∀ Q : ℕ, ∃ p : ℤ, ∃ q : ℕ, Q ≤ q ∧
    |Real.log (r : ℝ) - (p : ℝ) / q| ≤ (q : ℝ) ^ (-nu) ∧ ∃ e : ℕ, q = b ^ e

/-- The parameter data (the paper) for `log r`, base `b`, exponent `ν > 1`. -/
structure MuData (r : ℚ) (b : ℕ) (nu Lambda c : ℝ) where
  /-- Fixed parameters at exponent `ν + 1` and the selected denominators. The numerators
  `sel.p` are dummies (`0`, approximating `0`); only `sel.q` and the weights are used. -/
  sel : Parameters.SelectedParameters (0 : ℝ) (nu + 1) Lambda c
    (Parameters.baseRadius r) (Parameters.denominatorHeight r)
  /-- The actual numerators. -/
  p : ℕ → ℤ
  approximations : ∀ n, |Real.log (r : ℝ) - (p n : ℝ) / sel.q n| ≤ (sel.q n : ℝ) ^ (-nu)
  q_power : ∀ n, ∃ e : ℕ, sel.q n = b ^ e

theorem exists_muData (r : ℚ) (b : ℕ) (nu Lambda c : ℝ)
    (hnu : 1 < nu) (hLambda : 0 < Lambda) (hc : 0 < c) (hbad : BadPowers r b nu) :
    Nonempty (MuData r b nu Lambda c) := by
  classical
  obtain ⟨d⟩ := Parameters.exists_rational_log_fixed_parameters r (nu + 1) Lambda c
    (by linarith) hLambda hc
  have hR0 := (Parameters.baseRadius_bounds r).1
  have hS : 0 ≤ Parameters.weightErrorCoefficient (nu + 1) d.base.theta
      (Parameters.baseRadius r) d.K :=
    Parameters.weightErrorCoefficient_nonneg (nu + 1) d.base.theta _ d.K (by linarith)
      d.base.theta_pos hR0 d.K_pos
  obtain ⟨X, hX, hXmargin⟩ := exists_uniform_weight_error_margin d.m Lambda
    (Parameters.weightErrorCoefficient (nu + 1) d.base.theta (Parameters.baseRadius r) d.K)
    (d.epsilon / 3) hLambda hS (div_pos d.epsilon_pos (by norm_num))
  let Good : ℤ × ℕ → Prop := fun a =>
    |Real.log (r : ℝ) - (a.1 : ℝ) / a.2| ≤ (a.2 : ℝ) ^ (-nu) ∧ ∃ e : ℕ, a.2 = b ^ e
  have hgood : ∀ X : ℝ, ∃ a : ℤ × ℕ, Good a ∧ 2 ≤ a.2 ∧ X < Real.log a.2 := by
    intro X
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp X)
    obtain ⟨p, q, hq, happrox, hpower⟩ := hbad (max 2 N)
    have hq2 : 2 ≤ q := le_trans (le_max_left _ _) hq
    have hNq : N ≤ q := le_trans (le_max_right _ _) hq
    have hexp : Real.exp X < (q : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hNq)
    have hlog : X < Real.log q := by
      simpa using Real.log_lt_log (Real.exp_pos X) hexp
    exact ⟨(p, q), ⟨happrox, hpower⟩, hq2, hlog⟩
  obtain ⟨p, q, w, hw0, hwlog, happ, hw1, hgrowth⟩ := exists_normalized_good Good hgood X
    (OAI.PiExponentApprox.weightSeparationFactor d.m
      (interpolationSeparationConstant d.m d.sigma) d.w0 d.v0 d.base.theta)
  obtain ⟨wstar, hwstarX, hwstarLower, hwstarAttained⟩ :=
    exists_minimum_weight d.m d.m_pos (fun i : Fin d.m => w (i.val + 1)) X
      (fun i => (happ i.val).2.2)
  have hwstar : 0 < wstar := lt_of_lt_of_le zero_lt_one (le_trans hX hwstarX.le)
  let sel : Parameters.SelectedParameters (0 : ℝ) (nu + 1) Lambda c
      (Parameters.baseRadius r) (Parameters.denominatorHeight r) := {
    toFixedParameters := d, p := fun _ => 0, q := q, w := w, wstar := wstar,
    w_zero := hw0, w_log := hwlog,
    approximations := fun n => ⟨(happ n).2.1, by
      simp only [Int.cast_zero, zero_div, sub_zero, abs_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _⟩,
    w_one_le := hw1, weight_growth := fun i hi _ => hgrowth i hi,
    wstar_pos := hwstar, wstar_lower := hwstarLower, wstar_attained := hwstarAttained,
    weight_margin := hXmargin wstar (fun i : Fin d.m => w (i.val + 1))
      hwstarX hwstarLower }
  exact ⟨{
    sel := sel
    p := p
    approximations := fun n => (happ n).1.1
    q_power := fun n => (happ n).1.2 }⟩

/-- Infinitely many base-`b` approximations give the hypothesis of `exists_muData`. -/
theorem badPowers_of_cofinal {r : ℚ} {b : ℕ} (hb : 2 ≤ b) {nu : ℝ}
    (h : ∀ N : ℕ, ∃ e : ℕ, ∃ p : ℤ, N ≤ e ∧
        |Real.log (r : ℝ) - (p : ℝ) / (b ^ e : ℕ)| ≤ ((b ^ e : ℕ) : ℝ) ^ (-nu)) :
    BadPowers r b nu := by
  intro Q
  obtain ⟨e, p, he, ha⟩ := h Q
  exact ⟨p, b ^ e, he.trans (Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < b))), ha, e, rfl⟩

end MuBLog.Param
