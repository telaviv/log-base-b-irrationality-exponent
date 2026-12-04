-- Adapted from YinkaiYu/pi-base-b-irrationality-exponent (Apache-2.0), file Main.lean; modified.
import Mathlib
import MuBLog.Statements
import MuBLog.Interface
import MuBLog.Cor.Smooth
import MuBLog.Cor.Convergents

/-!
# Theorem B and its consequences for a general real `x`

* `SmoothBound x` is the conclusion of Theorem B for a fixed `x`.
* `smoothBound_of_powerBound`: eventual power bounds in every base give `SmoothBound x`
  (Yu's covering argument, `generated_lower_bound`).
* `smoothBound_affine`: `SmoothBound x → SmoothBound (u * x + v)` for rational `u ≠ 0`, `v`
  (the paper).
* consequences: irrationality, power bounds, `baseExponent = 1`, finiteness (Theorem A form),
  greatest prime factors (Corollary C), convergents.
-/

open Filter

namespace MuBLog.Cor

/-- The conclusion of Theorem B for a fixed real `x`. -/
def SmoothBound (x : ℝ) : Prop :=
  ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → q.primeFactors ⊆ S → ∀ p : ℤ,
      (q : ℝ) ^ (-(1 + ε)) < |x - (p : ℝ) / q|

/-! ## From power bounds to smooth bounds (Yu, `Main.prime_support_bound`) -/

theorem prime_support_bound {x : ℝ} (powerBound : ∀ b ≥ 2, MuBLog.PowerDenominatorLowerBound x b)
    (S : Finset ℕ) (hS : ∀ r ∈ S, Nat.Prime r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, q.primeFactors ⊆ S → ∀ p : ℤ,
      (q : ℝ) ^ (-(1 + ε)) < |x - (p : ℝ) / q| := by
  filter_upwards [generated_lower_bound powerBound (fun r hr => (hS r hr).two_le)
    (show (1 : ℝ) < 1 + ε by linarith), eventually_gt_atTop (0 : ℕ)] with q hq hpos
  intro hsub
  apply hq
  refine ⟨q.factorization, (Nat.prod_primeFactors_pow_factorization hpos.ne').trans ?_⟩
  apply Finset.prod_subset hsub
  intro r _ hn
  have hz : q.factorization r = 0 := by
    by_contra hf
    exact hn (by simpa [Nat.support_factorization] using (Finsupp.mem_support_iff.mpr hf))
  simp [hz]

theorem smoothBound_of_powerBound {x : ℝ}
    (powerBound : ∀ b ≥ 2, MuBLog.PowerDenominatorLowerBound x b) : SmoothBound x := by
  intro S ε hε
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp (prime_support_bound powerBound (S.filter Nat.Prime)
    (fun r hr => (Finset.mem_filter.mp hr).2) ε hε)
  refine ⟨Q, fun q hq hsub p => hQ q hq ?_ p⟩
  intro r hr
  exact Finset.mem_filter.mpr ⟨hsub hr, Nat.prime_of_mem_primeFactors hr⟩

/-! ## Transfer along rational affine maps (the paper) -/

theorem smoothBound_transfer {x y : ℝ} (hx : SmoothBound x) (M : ℕ) (hM : 0 < M) (K : ℝ)
    (hK : 0 < K)
    (h : ∀ q : ℕ, 0 < q → ∀ p : ℤ, ∃ p' : ℤ,
      |x - (p' : ℝ) / ((M * q : ℕ) : ℝ)| ≤ K * |y - (p : ℝ) / q|) :
    SmoothBound y := by
  intro S ε hε
  obtain ⟨Q₀, hQ₀⟩ := hx (S ∪ M.primeFactors) (ε / 2) (half_pos hε)
  set C : ℝ := K⁻¹ * (M : ℝ) ^ (-(1 + ε / 2)) with hCdef
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hC : 0 < C := by positivity
  have hev : ∀ᶠ q : ℕ in atTop, C⁻¹ ≤ (q : ℝ) ^ (ε / 2) :=
    ((tendsto_rpow_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨Q₁, hQ₁⟩ := eventually_atTop.mp hev
  refine ⟨max (max Q₀ Q₁) 1, fun q hq hsub p => ?_⟩
  have hq0 : 0 < q := by omega
  have hq1 : Q₁ ≤ q := by omega
  have hqQ : Q₀ ≤ q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  obtain ⟨p', hp'⟩ := h q hq0 p
  have hMq : Q₀ ≤ M * q := le_trans hqQ (Nat.le_mul_of_pos_left q hM)
  have hfac : (M * q).primeFactors ⊆ S ∪ M.primeFactors := by
    rw [Nat.primeFactors_mul hM.ne' hq0.ne']
    intro r hr
    rcases Finset.mem_union.mp hr with h1 | h1
    · exact Finset.mem_union_right _ h1
    · exact Finset.mem_union_left _ (hsub h1)
  have hlow := hQ₀ (M * q) hMq hfac p'
  have e1 : ((M * q : ℕ) : ℝ) ^ (-(1 + ε / 2)) =
      (M : ℝ) ^ (-(1 + ε / 2)) * (q : ℝ) ^ (-(1 + ε / 2)) := by
    push_cast
    exact Real.mul_rpow hMR.le hqR.le
  have e2 : (q : ℝ) ^ (-(1 + ε)) = (q : ℝ) ^ (-(1 + ε / 2)) * ((q : ℝ) ^ (ε / 2))⁻¹ := by
    rw [← Real.rpow_neg hqR.le, ← Real.rpow_add hqR]
    ring_nf
  have hinv : ((q : ℝ) ^ (ε / 2))⁻¹ ≤ C := by
    rw [inv_le_comm₀ (by positivity) hC]
    exact hQ₁ q hq1
  calc (q : ℝ) ^ (-(1 + ε)) = (q : ℝ) ^ (-(1 + ε / 2)) * ((q : ℝ) ^ (ε / 2))⁻¹ := e2
    _ ≤ (q : ℝ) ^ (-(1 + ε / 2)) * C := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = K⁻¹ * ((M * q : ℕ) : ℝ) ^ (-(1 + ε / 2)) := by rw [e1, hCdef]; ring
    _ < K⁻¹ * (K * |y - (p : ℝ) / q|) :=
        mul_lt_mul_of_pos_left (hlow.trans_le hp') (inv_pos.mpr hK)
    _ = |y - (p : ℝ) / q| := by field_simp

theorem smoothBound_neg {x : ℝ} (hx : SmoothBound x) : SmoothBound (-x) := by
  refine smoothBound_transfer hx 1 one_pos 1 one_pos fun q hq p => ⟨-p, le_of_eq ?_⟩
  rw [one_mul, ← abs_neg]
  push_cast
  ring_nf

theorem smoothBound_add_rat {x : ℝ} (hx : SmoothBound x) (c : ℚ) : SmoothBound (x + c) := by
  refine smoothBound_transfer hx c.den c.pos 1 one_pos fun q hq p =>
    ⟨p * c.den - c.num * q, le_of_eq ?_⟩
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdR : (c.den : ℝ) ≠ 0 := by exact_mod_cast c.pos.ne'
  rw [one_mul]
  congr 1
  push_cast
  rw [Rat.cast_def]
  field_simp
  ring

theorem smoothBound_mul_rat {x : ℝ} (hx : SmoothBound x) (a : ℚ) (ha : 0 < a) :
    SmoothBound (a * x) := by
  have hnum : 0 < a.num := Rat.num_pos.mpr ha
  have hM : 0 < a.num.toNat := by omega
  have hA : ((a.num.toNat : ℕ) : ℝ) = (a.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum.le
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  refine smoothBound_transfer hx a.num.toNat hM (a : ℝ)⁻¹ (inv_pos.mpr haR) fun q hq p =>
    ⟨p * a.den, le_of_eq ?_⟩
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdR : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.pos.ne'
  have hnR : (a.num : ℝ) ≠ 0 := by exact_mod_cast hnum.ne'
  rw [← abs_of_pos (inv_pos.mpr haR), ← abs_mul]
  congr 1
  push_cast
  rw [hA, Rat.cast_def]
  field_simp

theorem smoothBound_affine {x : ℝ} (hx : SmoothBound x) (u : ℚ) (hu : u ≠ 0) (v : ℚ) :
    SmoothBound ((u : ℝ) * x + v) := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · have h := smoothBound_add_rat (smoothBound_mul_rat (smoothBound_neg hx) (-u) (by linarith)) v
    have e : (u : ℝ) * x + v = ((-u : ℚ) : ℝ) * -x + v := by push_cast; ring
    rw [e]
    exact h
  · exact smoothBound_add_rat (smoothBound_mul_rat hx u hpos) v

/-! ## Consequences of `SmoothBound` -/

theorem irrational_of_smoothBound {x : ℝ} (hx : SmoothBound x) : Irrational x := by
  rintro ⟨r, hr⟩
  obtain ⟨Q, hQ⟩ := hx (r.den * 2).primeFactors 1 one_pos
  have hden := r.pos
  have hQle : Q ≤ r.den * 2 ^ Q :=
    (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_left _ hden)
  have hsub : (r.den * 2 ^ Q).primeFactors ⊆ (r.den * 2).primeFactors := by
    rw [Nat.primeFactors_mul hden.ne' (by positivity), Nat.primeFactors_mul hden.ne' (by norm_num)]
    apply Finset.union_subset_union subset_rfl
    rcases Nat.eq_zero_or_pos Q with h0 | h0
    · simp [h0]
    · rw [Nat.primeFactors_pow _ h0.ne']
  have hlt := hQ (r.den * 2 ^ Q) hQle hsub (r.num * 2 ^ Q)
  have hzero : |x - ((r.num * 2 ^ Q : ℤ) : ℝ) / ((r.den * 2 ^ Q : ℕ) : ℝ)| = 0 := by
    have hdR : (r.den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
    rw [← hr, Rat.cast_def, abs_eq_zero, sub_eq_zero]
    push_cast
    field_simp
  rw [hzero] at hlt
  exact absurd hlt (not_lt.mpr (Real.rpow_nonneg (by positivity) _))

theorem powerBound_of_smoothBound {x : ℝ} (hx : SmoothBound x) {b : ℕ} (hb : 2 ≤ b) :
    MuBLog.PowerDenominatorLowerBound x b := by
  intro ν hν
  obtain ⟨Q, hQ⟩ := hx b.primeFactors (ν - 1) (by linarith)
  filter_upwards [eventually_ge_atTop Q] with e he p
  have hsub : (b ^ e).primeFactors ⊆ b.primeFactors := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · simp [h0]
    · rw [Nat.primeFactors_pow _ h0.ne']
  have h := hQ (b ^ e) (he.trans (Nat.lt_pow_self (by omega)).le) hsub p
  rwa [show 1 + (ν - 1) = ν by ring] at h

/-- `((b ^ n : ℕ) : ℝ) ^ (-ν) = (b : ℝ) ^ (-(ν * n))`: the interface scale is the statement scale. -/
theorem natPow_rpow_neg (b n : ℕ) (ν : ℝ) :
    ((b ^ n : ℕ) : ℝ) ^ (-ν) = (b : ℝ) ^ (-(ν * n)) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg b)]
  ring_nf

/-- Yu, `ResearchRestrictedExponent.eq_one_of_eventual_bound`, for `MuBLog.baseExponent`. -/
theorem baseExponent_eq_one {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (h : MuBLog.PowerDenominatorLowerBound x b) : MuBLog.baseExponent b x = 1 := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  set A := {ν : ℝ | ∃ᶠ n : ℕ in atTop, ∃ p : ℤ,
    |x - (p : ℝ) / (b : ℝ) ^ n| ≤ (b : ℝ) ^ (-(ν * n))} with hA
  have hupper : ∀ ν ∈ A, ν ≤ 1 := by
    intro ν hν
    by_contra! hlt
    have combined := hν.and_eventually (h ν hlt)
    obtain ⟨n, ⟨p, hp⟩, hstrict⟩ := combined.exists
    have hs := hstrict p
    rw [natPow_rpow_neg, Nat.cast_pow] at hs
    exact (not_lt_of_ge hp) hs
  have hone : (1 : ℝ) ∈ A := by
    apply Filter.Frequently.of_forall
    intro n
    have hq : (0 : ℝ) < (b : ℝ) ^ n := by positivity
    refine ⟨⌊x * (b : ℝ) ^ n⌋, ?_⟩
    have hlo : ((⌊x * (b : ℝ) ^ n⌋ : ℤ) : ℝ) ≤ x * (b : ℝ) ^ n := Int.floor_le _
    have hhi : x * (b : ℝ) ^ n < ((⌊x * (b : ℝ) ^ n⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have hnonneg := sub_nonneg.mpr ((div_le_iff₀ hq).2 hlo)
    rw [abs_of_nonneg hnonneg, one_mul, Real.rpow_neg hbR.le, Real.rpow_natCast, ← one_div,
      sub_le_iff_le_add', ← add_div, le_div_iff₀ hq]
    linarith
  exact le_antisymm (csSup_le ⟨1, hone⟩ hupper) (le_csSup ⟨1, fun ν hν => hupper ν hν⟩ hone)

/-- Theorem A, finiteness form, from the eventual power bound. -/
theorem finite_of_powerBound {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (h : MuBLog.PowerDenominatorLowerBound x b) {ν : ℝ} (hν : 1 < ν) :
    {np : ℕ × ℤ | |x - (np.2 : ℝ) / (b : ℝ) ^ np.1| ≤ (b : ℝ) ^ (-(ν * np.1))}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h ν hν)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  set M : ℤ := ⌈(|x| + 1) * (b : ℝ) ^ N⌉
  refine ((Set.finite_Iio N).prod (Set.finite_Icc (-M) M)).subset ?_
  rintro ⟨n, p⟩ hnp
  replace hnp : |x - (p : ℝ) / (b : ℝ) ^ n| ≤ (b : ℝ) ^ (-(ν * n)) := hnp
  have hn : n < N := by
    by_contra! hle
    have hs := hN n hle p
    rw [natPow_rpow_neg, Nat.cast_pow] at hs
    exact (not_lt_of_ge hnp) hs
  have hpow : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  have hle1 : (b : ℝ) ^ (-(ν * n)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hb1 (by
      have : (0 : ℝ) ≤ ν * n := by positivity
      linarith)
  have hdiv : |(p : ℝ) / (b : ℝ) ^ n| ≤ |x| + 1 := by
    have := abs_sub_abs_le_abs_sub ((p : ℝ) / (b : ℝ) ^ n) x
    rw [abs_sub_comm] at this
    linarith
  rw [abs_div, abs_of_pos hpow, div_le_iff₀ hpow] at hdiv
  have hbn : (b : ℝ) ^ n ≤ (b : ℝ) ^ N := pow_le_pow_right₀ hb1 hn.le
  have hpM : |(p : ℝ)| ≤ (M : ℝ) :=
    hdiv.trans ((mul_le_mul_of_nonneg_left hbn (by positivity)).trans (Int.le_ceil _))
  have hpM' : |p| ≤ M := by exact_mod_cast hpM
  refine ⟨hn, ?_, ?_⟩ <;> [linarith [neg_abs_le p]; linarith [le_abs_self p]]

/-- Corollary C (Yu, `Main.greatest_prime_tendsto`). -/
theorem greatestPrimeFactor_tendsto {x : ℝ} (hx : SmoothBound x) {p : ℕ → ℤ} {q : ℕ → ℕ}
    (hq : Tendsto q atTop atTop) {δ : ℝ} (hδ : 0 < δ)
    (happrox : ∀ᶠ k in atTop, |x - (p k : ℝ) / q k| ≤ (q k : ℝ) ^ (-(1 + δ))) :
    Tendsto (fun k => MuBLog.greatestPrimeFactor (q k)) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  obtain ⟨Q, hQ⟩ := hx (Finset.range B) δ hδ
  filter_upwards [hq.eventually_ge_atTop Q, happrox] with k hk ha
  by_contra hlt
  push Not at hlt
  have hsub : (q k).primeFactors ⊆ Finset.range B := by
    intro r hr
    have := Finset.le_sup (f := id) hr
    exact Finset.mem_range.mpr (lt_of_le_of_lt this hlt)
  exact (not_lt_of_ge ha) (hQ (q k) hk hsub (p k))

theorem convergent_greatestPrimeFactor_tendsto {x : ℝ} (hx : SmoothBound x) :
    Tendsto (fun k => MuBLog.greatestPrimeFactor (x.convergent k).den) atTop atTop := by
  have hirr := irrational_of_smoothBound hx
  apply greatestPrimeFactor_tendsto hx (p := fun k => (x.convergent k).num)
    (Convergents.den_tendsto hirr) (δ := 1) one_pos
  exact Eventually.of_forall fun n => by
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using Convergents.error_le hirr n

end MuBLog.Cor
