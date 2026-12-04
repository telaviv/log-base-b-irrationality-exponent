-- Adapted from YinkaiYu/pi-base-b-irrationality-exponent (Apache-2.0), file Main.lean; modified.
import Mathlib
import MuBLog.Statements
import MuBLog.Interface
import MuBLog.Cor.Digits
import MuBLog.Cor.Smooth
import MuBLog.Cor.Convergents
import MuBLog.Cor.Transfer

/-!
# Theorems A–D from the eventual power bound (the paper)

`MuBLog.Cor.all_of_powerBound`: if `log r` satisfies `MuBLog.PowerDenominatorLowerBound` in every
base `b ≥ 2` for every rational `r > 0`, `r ≠ 1`, then all frozen statements of
`MuBLog/Statements.lean` hold. Also the sanity lemmas `MuBLog.digit_bounds` and
`MuBLog.hasSum_digits` for the digit definition `MuBLog.digit`.
-/

open Filter

namespace MuBLog

/-- The digits `d_k` (`k ≥ 1`) lie in `{0, …, b − 1}`. -/
theorem digit_bounds (x : ℝ) {b : ℕ} (hb : 2 ≤ b) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ digit b x k ∧ digit b x k < b :=
  Cor.digit_bounds_aux x hb hk

/-- `x − ⌊x⌋ = Σ_{k ≥ 1} d_k b^(−k)`. -/
theorem hasSum_digits (x : ℝ) {b : ℕ} (hb : 2 ≤ b) :
    HasSum (fun k : ℕ => (digit b x (k + 1) : ℝ) * (b : ℝ) ^ (-((k : ℤ) + 1))) (x - ⌊x⌋) := by
  have e : ∀ k : ℕ, (b : ℝ) ^ (-((k : ℤ) + 1)) = ((b : ℝ) ^ (k + 1))⁻¹ := by
    intro k
    rw [zpow_neg, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  simpa only [e] using Cor.hasSum_digits_inv x hb

end MuBLog

namespace MuBLog.Cor

section

variable (hA : ∀ r : ℚ, 0 < r → r ≠ 1 → ∀ b : ℕ, 2 ≤ b →
  MuBLog.PowerDenominatorLowerBound (Real.log (r : ℝ)) b)
include hA

/-- Theorem B for `x = u · log s + v` (the paper). -/
theorem smoothBound_x (s : ℚ) (hs : 0 < s) (hs1 : s ≠ 1) (u : ℚ) (hu : u ≠ 0) (v : ℚ) :
    SmoothBound ((u : ℝ) * Real.log (s : ℝ) + v) :=
  smoothBound_affine (smoothBound_of_powerBound fun b hb => hA s hs hs1 b hb) u hu v

end

/-- Every nonzero `Σ cᵢ log rᵢ` is `(1/D) · log s`. -/
theorem statementB_linear_reduction : MuBLog.StatementB_linear_reduction := by
  intro k c r hr hne
  set D : ℕ := ∏ i, (c i).den with hDdef
  have hD : 0 < D := Finset.prod_pos (fun i _ => (c i).pos)
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hdvd : ∀ i, (c i).den ∣ D := fun i =>
    Finset.dvd_prod_of_mem (fun i => (c i).den) (Finset.mem_univ i)
  set n : Fin k → ℤ := fun i => (c i).num * ((D / (c i).den : ℕ) : ℤ) with hndef
  have hn : ∀ i, ((n i : ℤ) : ℝ) = (D : ℝ) * (c i : ℝ) := by
    intro i
    have hden : ((c i).den : ℝ) ≠ 0 := by exact_mod_cast (c i).pos.ne'
    have hcast : ((D / (c i).den : ℕ) : ℝ) = (D : ℝ) / (c i).den :=
      Nat.cast_div (hdvd i) hden
    simp only [hndef]
    rw [Int.cast_mul, Int.cast_natCast, hcast, Rat.cast_def]
    field_simp
  set s : ℚ := ∏ i, (r i) ^ (n i) with hsdef
  have hs : 0 < s := Finset.prod_pos fun i _ => zpow_pos (hr i) _
  have hlog : Real.log (s : ℝ) = (D : ℝ) * ∑ i, (c i : ℝ) * Real.log (r i : ℝ) := by
    rw [Finset.mul_sum, hsdef]
    push_cast
    rw [Real.log_prod (fun i _ => (zpow_pos (by exact_mod_cast hr i) _).ne')]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_zpow, hn]
    ring
  have hs1 : s ≠ 1 := by
    intro h1
    apply hne
    have h0 : (D : ℝ) * ∑ i, (c i : ℝ) * Real.log (r i : ℝ) = 0 := by
      rw [← hlog, h1]
      simp
    exact (mul_eq_zero.mp h0).resolve_left hDR.ne'
  refine ⟨s, 1 / D, hs, hs1, one_div_ne_zero (by exact_mod_cast hD.ne'), ?_⟩
  rw [hlog]
  push_cast
  rw [← mul_assoc, one_div_mul_cancel hDR.ne', one_mul]

theorem statementB_linear
    (hA : ∀ r : ℚ, 0 < r → r ≠ 1 → ∀ b : ℕ, 2 ≤ b →
      MuBLog.PowerDenominatorLowerBound (Real.log (r : ℝ)) b) :
    MuBLog.StatementB_linear := by
  intro k c r hr hne v S ε hε
  obtain ⟨s, u, hs, hs1, hu, hx⟩ := statementB_linear_reduction k c r hr hne
  rw [hx]
  exact smoothBound_x hA s hs hs1 u hu v S ε hε

/-- Yu's `ScaledBound` (denominators `(b − 1) bⁿ`) from a smooth bound. -/
theorem scaledBound_of_smoothBound {x : ℝ} (hx : SmoothBound x) {b : ℕ} (hb : 2 ≤ b) :
    ScaledBound x b := by
  intro v hv
  simpa [Nat.cast_sub (show 1 ≤ b by omega)] using
    scaled_lower_bound (fun b' hb' => powerBound_of_smoothBound hx hb') hb (c := b - 1)
      (by omega) hv

theorem runs_of_smoothBound {x : ℝ} (hx : SmoothBound x) {b : ℕ} (hb : 2 ≤ b) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ¬ ∀ k : ℕ, n + 1 ≤ k → k ≤ ⌊(1 + ε) * n⌋₊ →
      MuBLog.digit b x k = MuBLog.digit b x (n + 1) := by
  filter_upwards [no_constant_digit_block hb (scaledBound_of_smoothBound hx hb) hε] with n hn H
  apply hn
  intro j hj
  rw [fractionalDigit_eq_digit, fractionalDigit_eq_digit]
  exact H (n + j + 1) (by omega) (by omega)

theorem changes_of_smoothBound {x : ℝ} (hx : SmoothBound x) {b : ℕ} (hb : 2 ≤ b) :
    Tendsto (fun N : ℕ =>
      ((((Finset.Icc 1 N).filter fun k =>
          MuBLog.digit b x k ≠ MuBLog.digit b x (k + 1)).card : ℕ) : ℝ) / Real.log N)
      atTop atTop := by
  simpa only [changeCount_eq] using change_density hb (scaledBound_of_smoothBound hx hb)

theorem other_of_smoothBound {x : ℝ} (hx : SmoothBound x) {b : ℕ} (hb : 2 ≤ b) (d : ℤ) :
    Tendsto (fun N : ℕ =>
      ((((Finset.Icc 1 N).filter fun k => MuBLog.digit b x k ≠ d).card : ℕ) : ℝ) / Real.log N)
      atTop atTop := by
  simpa only [otherDigitCount_eq] using other_digit_density hb (scaledBound_of_smoothBound hx hb) d

/-- Theorems A–D (all frozen statements) from Theorem A in Yu's eventual form. -/
theorem all_of_powerBound
    (hA : ∀ r : ℚ, 0 < r → r ≠ 1 → ∀ b : ℕ, 2 ≤ b →
      MuBLog.PowerDenominatorLowerBound (Real.log (r : ℝ)) b) :
    MuBLog.StatementA ∧ MuBLog.StatementA_exponent ∧ MuBLog.StatementB ∧
    MuBLog.StatementB_irrational ∧ MuBLog.StatementB_exponent ∧ MuBLog.StatementB_linear ∧
    MuBLog.StatementC ∧ MuBLog.StatementC_convergents ∧ MuBLog.StatementD_runs ∧
    MuBLog.StatementD_changes ∧ MuBLog.StatementD_other ∧ MuBLog.StatementD_binary ∧
    MuBLog.StatementB_linear_reduction := by
  refine ⟨?_, ?_, ?_, ?_, ?_, statementB_linear hA, ?_, ?_, ?_, ?_, ?_, ?_,
    statementB_linear_reduction⟩
  · intro r hr hr1 b hb ν hν
    exact finite_of_powerBound hb (hA r hr hr1 b hb) hν
  · intro r hr hr1 b hb
    exact baseExponent_eq_one hb (hA r hr hr1 b hb)
  · intro s hs hs1 u hu v
    exact smoothBound_x hA s hs hs1 u hu v
  · intro s hs hs1 u hu v
    exact irrational_of_smoothBound (smoothBound_x hA s hs hs1 u hu v)
  · intro s hs hs1 u hu v b hb
    exact baseExponent_eq_one hb (powerBound_of_smoothBound (smoothBound_x hA s hs hs1 u hu v) hb)
  · intro s hs hs1 u hu v δ hδ p q hq ha
    exact greatestPrimeFactor_tendsto (smoothBound_x hA s hs hs1 u hu v) hq hδ ha
  · intro s hs hs1 u hu v
    exact convergent_greatestPrimeFactor_tendsto (smoothBound_x hA s hs hs1 u hu v)
  · intro s hs hs1 u hu v b hb ε hε
    exact runs_of_smoothBound (smoothBound_x hA s hs hs1 u hu v) hb hε
  · intro s hs hs1 u hu v b hb
    exact changes_of_smoothBound (smoothBound_x hA s hs hs1 u hu v) hb
  · intro s hs hs1 u hu v b hb d
    exact other_of_smoothBound (smoothBound_x hA s hs hs1 u hu v) hb d
  · intro s hs hs1 d hd
    have hx : SmoothBound (Real.log (s : ℝ)) := by
      simpa using smoothBound_x hA s hs hs1 1 one_ne_zero 0
    refine Tendsto.congr (fun N => ?_) (other_of_smoothBound hx (le_refl 2) (1 - d))
    have hset : ((Finset.Icc 1 N).filter fun k => MuBLog.digit 2 (Real.log (s : ℝ)) k ≠ 1 - d) =
        (Finset.Icc 1 N).filter fun k => MuBLog.digit 2 (Real.log (s : ℝ)) k = d := by
      apply Finset.filter_congr
      intro k hk
      have hb := MuBLog.digit_bounds (Real.log (s : ℝ)) (le_refl 2) (Finset.mem_Icc.mp hk).1
      push_cast at hb
      omega
    rw [hset]

end MuBLog.Cor
