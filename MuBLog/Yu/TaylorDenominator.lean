-- Adapted from YinkaiYu/pi-base-b-irrationality-exponent (Apache-2.0), file ResearchTaylorDenominator.lean; modified.
import OAI.NumberTheory.PiExponent.Approximation.Arithmetic

/-!
Integrality of the cleared Taylor polynomials of `log(1+t)` over the ordinary integers.
Modified from Yu: the denominator is `lcm(1, …, T)` (the base library's `MatrixArithmetic.denominator`)
instead of `lcm(1, …, T − 1)`; the logarithmic size estimate is taken from the base library.
-/

open scoped BigOperators
open OAI.PiExponent

namespace MuBLog.Yu.TaylorDenominator

/-- Truncation modulo `t^T` only retains denominators at positive indices `< T ≤ T`. -/
theorem cleared_log_integral (T : ℕ) :
    Polynomial.C (Nat.lcmUpto T : ℂ) * PowerSeries.trunc T (PowerSeries.log ℂ) ∈
      (Polynomial.mapRingHom (Int.castRingHom ℂ)).range := by
  apply (Polynomial.mem_map_range _).mpr
  intro k
  rw [Polynomial.coeff_C_mul, PowerSeries.coeff_trunc]
  split_ifs with hk
  · by_cases hzero : k = 0
    · simp [hzero]
    obtain ⟨u, hu⟩ := Arithmetic.dvd_lcmUpto_of_pos_le (Nat.pos_of_ne_zero hzero)
      (show k ≤ T by omega)
    refine ⟨((-1 : ℤ) ^ (k + 1)) * (u : ℤ), ?_⟩
    rw [PowerSeries.coeff_log, ite_eq_right hzero, hu]
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hzero
    push_cast
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
    simp only [map_div₀, map_pow, map_neg, map_one, map_natCast]
    field_simp
  · simp

/-- The common Taylor denominator clears the coefficients over the ordinary integers. -/
theorem product_coeff_integral {m : ℕ} (T e d : Fin m → ℕ)
    (hd : ∀ i, d i ≤ e i) (k : ℕ) :
    (∏ i, (Nat.lcmUpto (T i) : ℂ) ^ e i) *
      (∏ i, PowerSeries.trunc (T i) (PowerSeries.log ℂ) ^ d i).coeff k ∈
      (Int.castRingHom ℂ).range := by
  let φ := Int.castRingHom ℂ
  let S := (Polynomial.mapRingHom φ).range
  let L (i : Fin m) := Nat.lcmUpto (T i)
  let f (i : Fin m) := PowerSeries.trunc (T i) (PowerSeries.log ℂ)
  have hi (i : Fin m) : Polynomial.C ((L i : ℂ) ^ e i) * f i ^ d i ∈ S := by
    have hL : Polynomial.C (L i : ℂ) ∈ S := ⟨Polynomial.C (L i : ℤ), by simp [φ]⟩
    have h := S.mul_mem (S.pow_mem hL (e i - d i)) (S.pow_mem (cleared_log_integral (T i)) (d i))
    change Polynomial.C ((L i : ℂ) ^ e i) * f i ^ d i ∈ S
    rw [show e i = (e i - d i) + d i from (Nat.sub_add_cancel (hd i)).symm, pow_add]
    simpa only [map_mul, map_pow, mul_pow, mul_assoc, L, f] using h
  have hprod := S.prod_mem (fun i (_ : i ∈ Finset.univ) => hi i)
  rw [Finset.prod_mul_distrib, ← map_prod] at hprod
  exact (by simpa only [Polynomial.coeff_C_mul] using
    (Polynomial.mem_map_range φ).mp hprod k)

end MuBLog.Yu.TaylorDenominator
