-- Adapted from YinkaiYu/pi-base-b-irrationality-exponent (Apache-2.0), file ResearchDigitChanges.lean; modified.
import Mathlib
import MuBLog.Statements

/-!
# Digit runs and digit changes (generic in `x`)

Yu's 0-indexed `fractionalDigit x b k` is our 1-indexed `MuBLog.digit b x (k + 1)`
(`fractionalDigit_eq_digit`).
-/

namespace MuBLog.Cor
open Filter

/-- Digit in position k+1, expressed through two successive base-b truncations. -/
noncomputable def fractionalDigit (x : ℝ) (b k : ℕ) : ℤ :=
  ⌊(b : ℝ)^(k+1) * x⌋ - (b : ℤ) * ⌊(b : ℝ)^k * x⌋

private theorem run_identity {x : ℝ} {b n : ℕ} {d : ℤ} (l : ℕ)
    (hr : ∀ j < l, fractionalDigit x b (n+j) = d) :
    ((b : ℤ)-1)*⌊(b : ℝ)^(n+l)*x⌋ + d =
      (b : ℤ)^l * (((b : ℤ)-1)*⌊(b : ℝ)^n*x⌋ + d) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h := hr l (Nat.lt_succ_self l)
    unfold fractionalDigit at h
    have hi := ih (fun j hj => hr j (Nat.lt_succ_of_lt hj))
    rw [pow_succ', Nat.add_succ]
    linear_combination ((b : ℤ)-1)*h + (b : ℤ)*hi

theorem fractionalDigit_bounds (x : ℝ) {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    0 ≤ fractionalDigit x b n ∧ fractionalDigit x b n < b := by
  unfold fractionalDigit
  have h1 := Int.floor_le ((b : ℝ)^n*x)
  have h2 := Int.lt_floor_add_one ((b : ℝ)^n*x)
  have hb' : (0:ℝ) < b := by positivity
  constructor
  · apply Int.sub_nonneg_of_le
    apply Int.le_floor.mpr
    push_cast
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hb'.le
  · apply sub_lt_iff_lt_add.mpr
    apply Int.floor_lt.mpr
    push_cast
    rw [pow_succ', mul_assoc]
    nlinarith [mul_lt_mul_of_pos_left h2 hb']

/-- This floor-difference formula gives Mathlib's digits of the fractional part. -/
theorem fractionalDigit_eq_digits (x : ℝ) {b : ℕ} [NeZero b] (hb : 2 ≤ b) (k : ℕ) :
    fractionalDigit x b k = ((Real.digits (Int.fract x) b k).val : ℤ) := by
  let y := Int.fract x
  have hf (i : ℕ) : ⌊(b:ℝ)^i*x⌋ = ⌊(b:ℝ)^i*y⌋ + (b:ℤ)^i*⌊x⌋ := by
    have he : (b:ℝ)^i*x = (b:ℝ)^i*y + (((b:ℤ)^i*⌊x⌋ : ℤ):ℝ) := by
      push_cast
      rw [← mul_add, Int.fract_add_floor]
    rw [he, Int.floor_add_intCast]
  have hxy : fractionalDigit x b k = fractionalDigit y b k := by
    unfold fractionalDigit
    rw [hf, hf, pow_succ' (b:ℤ)]
    ring
  rw [hxy]
  have hmod : ⌊(b:ℝ)^(k+1)*y⌋ % (b:ℤ) = fractionalDigit y b k := by
    have hd := fractionalDigit_bounds y hb k
    conv_rhs => rw [← Int.emod_eq_of_lt hd.1 hd.2]
    simp [fractionalDigit, Int.sub_emod]
  rw [← hmod, Real.digits, Fin.val_ofNat, Int.natCast_mod,
    Int.natCast_floor_eq_floor (mul_nonneg (Int.fract_nonneg x) (by positivity)), mul_comm]

/-- Repeating a digit forever after position n approximates any matching run. -/
theorem run_approximation {x : ℝ} {b : ℕ} (hb : 2 ≤ b) {n l : ℕ} (hl : 0 < l)
    {d : ℤ} (hr : ∀ j < l, fractionalDigit x b (n+j) = d) :
    ∃ p : ℤ, |x - (p : ℝ) / (((b : ℝ)-1)*(b : ℝ)^n)| ≤ 1/(b : ℝ)^(n+l) := by
  let p := ((b : ℤ)-1)*⌊(b : ℝ)^n*x⌋ + d
  refine ⟨p, ?_⟩
  have hid : ((b : ℝ)-1)*(⌊(b : ℝ)^(n+l)*x⌋ : ℝ) + d = (b : ℝ)^l*p := by
    dsimp [p]
    exact_mod_cast run_identity l hr
  have hd := fractionalDigit_bounds x hb n
  have hd0 : fractionalDigit x b n = d := by simpa using hr 0 hl
  rw [hd0] at hd
  have hd' : (0:ℝ) ≤ d := by exact_mod_cast hd.1
  have hd'' : (d:ℝ) ≤ (b:ℝ)-1 := by exact_mod_cast (show d ≤ (b:ℤ)-1 by omega)
  have hb' : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have h1 := Int.floor_le ((b:ℝ)^(n+l)*x)
  have h2 := Int.lt_floor_add_one ((b:ℝ)^(n+l)*x)
  have hp : (p:ℝ) / (((b:ℝ)-1)*(b:ℝ)^n) * (b:ℝ)^(n+l) =
      (⌊(b:ℝ)^(n+l)*x⌋ : ℝ) + d / ((b:ℝ)-1) := by
    have hb1 : (b:ℝ) - 1 ≠ 0 := by linarith
    have hbn : (b:ℝ) ^ n ≠ 0 := by positivity
    generalize (⌊(b:ℝ)^(n+l)*x⌋ : ℝ) = F at hid ⊢
    rw [pow_add]
    field_simp
    linear_combination -hid
  have hfrac := div_le_one_of_le₀ hd'' (by positivity : 0 ≤ (b:ℝ)-1)
  rw [le_div_iff₀ (by positivity), ← abs_of_pos (show 0 < (b:ℝ)^(n+l) by positivity),
    ← abs_mul, sub_mul, hp, abs_le]
  constructor <;> linarith [div_nonneg hd' (sub_pos.mpr hb').le]

/-- Bound on denominators (b-1)b^n, in the scale b^n. -/
def ScaledBound (x : ℝ) (b : ℕ) : Prop :=
  ∀ v : ℝ, 1 < v → ∀ᶠ n : ℕ in atTop, ∀ p : ℤ,
    (b : ℝ)^(-v * n) < |x - (p : ℝ)/(((b : ℝ)-1)*(b : ℝ)^n)|

private theorem run_end_bound {x : ℝ} {b : ℕ} (hb : 2 ≤ b) (hx : ScaledBound x b)
    {v : ℝ} (hv : 1 < v) :
    ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, 0 < l →
      (∀ j < l, fractionalDigit x b (n+j) = fractionalDigit x b n) →
      ((n+l : ℕ) : ℝ) < v*n := by
  filter_upwards [hx v hv] with n hn
  intro l hl hrun
  obtain ⟨p, hp⟩ := run_approximation hb hl hrun
  have hh := (hn p).trans_le hp
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity : (0:ℝ) ≤ b)] at hh
  have hb' : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have := (Real.rpow_lt_rpow_left_iff hb').mp hh
  linarith

theorem no_constant_digit_block {x : ℝ} {b : ℕ} (hb : 2 ≤ b) (hx : ScaledBound x b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ¬ ∀ j < ⌊(1+ε)*n⌋₊ - n,
      fractionalDigit x b (n+j) = fractionalDigit x b n := by
  filter_upwards [run_end_bound hb hx (show 1 < 1+ε/2 by linarith),
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop (2/ε : ℝ))] with n hn hsize
  intro heq
  have hprod := (div_lt_iff₀ hε).mp hsize
  have hfloor := Nat.lt_floor_add_one ((1+ε)*(n:ℝ))
  have hlt : n < ⌊(1+ε)*(n:ℝ)⌋₊ := by exact_mod_cast (show (n:ℝ) < (⌊(1+ε)*(n:ℝ)⌋₊ : ℝ) by nlinarith)
  have hh := hn _ (Nat.sub_pos_of_lt hlt) heq
  rw [Nat.add_sub_of_le hlt.le] at hh
  nlinarith

/-- Number of adjacent unequal pairs starting among the first N fractional digits. -/
noncomputable def changeCount (x : ℝ) (b N : ℕ) : ℕ :=
  ((Finset.range N).filter fun k => fractionalDigit x b k ≠ fractionalDigit x b (k+1)).card

private theorem changeCount_succ (x : ℝ) (b n : ℕ) :
    changeCount x b (n+1) = changeCount x b n +
      if fractionalDigit x b n ≠ fractionalDigit x b (n+1) then 1 else 0 := by
  by_cases h : fractionalDigit x b n = fractionalDigit x b (n+1) <;>
    simp [changeCount, Finset.range_add_one, Finset.filter_insert, h]

private theorem log_count_bound {x : ℝ} {b : ℕ} (hb : 2 ≤ b) (hx : ScaledBound x b)
    {a : ℝ} (ha : 0 < a) :
    ∃ D : ℝ, ∀ᶠ n : ℕ in atTop, Real.log n ≤ D + a * changeCount x b n := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (run_end_bound hb hx (Real.one_lt_exp_iff.mpr ha))
  let t := T + 1
  have step {j N : ℕ} (hj : t ≤ j) (hle : j ≤ N)
      (hr : ∀ k, j ≤ k → k ≤ N → fractionalDigit x b k = fractionalDigit x b j) :
      Real.log (N+1 : ℕ) ≤ Real.log (j:ℝ) + a := by
    have h := hT j (by dsimp [t] at hj; omega) (N+1-j) (by omega)
      (fun k hk => hr _ (by omega) (by omega))
    rw [Nat.add_sub_of_le (by omega : j ≤ N+1)] at h
    have hjp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by dsimp [t] at hj; omega)
    apply le_trans (Real.log_le_log (by positivity) h.le)
    rw [Real.log_mul (Real.exp_pos _).ne' hjp.ne', Real.log_exp, add_comm]
  have inv (N : ℕ) (hN : t ≤ N) : ∃ j, t ≤ j ∧ j ≤ N ∧
      (∀ k, j ≤ k → k ≤ N → fractionalDigit x b k = fractionalDigit x b j) ∧
      Real.log (j:ℝ) ≤ Real.log (t:ℝ) + a * changeCount x b N := by
    induction N, hN using Nat.le_induction with
    | base => exact ⟨t, le_rfl, le_rfl, fun k h1 h2 => by rw [le_antisymm h2 h1],
        by exact le_add_of_nonneg_right (by positivity)⟩
    | succ N hN ih =>
      obtain ⟨j, htj, hjN, hr, hc⟩ := ih
      rw [changeCount_succ]
      by_cases hd : fractionalDigit x b N = fractionalDigit x b (N+1)
      · simp only [hd, ne_self_iff_false, ite_false, add_zero]
        refine ⟨j, htj, by omega, ?_, hc⟩
        intro k hk hk'
        by_cases hkN : k ≤ N
        · exact hr k hk hkN
        · obtain rfl : k = N+1 := by omega
          exact hd.symm.trans (hr _ hjN le_rfl)
      · simp only [ite_eq_left hd, Nat.cast_add, Nat.cast_one]
        refine ⟨N+1, by omega, le_rfl, fun k h1 h2 => by rw [le_antisymm h2 h1], ?_⟩
        have := step htj hjN hr
        linarith
  refine ⟨Real.log (t:ℝ) + a, ?_⟩
  filter_upwards [eventually_ge_atTop t] with N hN
  obtain ⟨j, htj, hjN, hr, hc⟩ := inv N hN
  have hs := step htj hjN hr
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by dsimp [t] at hN; omega)
  have hm := Real.log_le_log hp (show (N:ℝ) ≤ ((N+1:ℕ):ℝ) by simp)
  linarith

noncomputable def otherDigitCount (x : ℝ) (b : ℕ) (d : ℤ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun k => fractionalDigit x b k ≠ d).card

private theorem changes_le_other (x : ℝ) (b : ℕ) (d : ℤ) (n : ℕ) :
    changeCount x b n ≤ 2 * otherDigitCount x b d n +
      if fractionalDigit x b n = d then 0 else 1 := by
  induction n with
  | zero => simp [changeCount, otherDigitCount]
  | succ n ih =>
    rw [changeCount_succ]
    unfold otherDigitCount at *
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs at * <;> simp_all <;> omega

private theorem density_of_log_bound {f : ℕ → ℕ}
    (h : ∀ a : ℝ, 0 < a → ∃ D : ℝ, ∀ᶠ n : ℕ in atTop,
      Real.log n ≤ D + a * f n) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log n) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  let K := max B 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  obtain ⟨D, hD⟩ := h (1/(2*K)) (by positivity)
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hD, hlog.eventually_gt_atTop (max (2*D) 0)] with n hn hbig
  change max (2*D) 0 < Real.log n at hbig
  have hpos := (le_max_right _ _).trans_lt hbig
  have h2 := (le_max_left _ _).trans_lt hbig
  apply (le_max_left B 1).trans
  apply (le_div_iff₀ hpos).mpr
  have hhalf : Real.log n / 2 ≤ (f n : ℝ)/(2*K) := by
    rw [div_eq_inv_mul]
    linarith [show (1/(2*K)) * f n = (f n : ℝ)/(2*K) by ring]
  have := (le_div_iff₀ (show 0 < 2*K by positivity)).mp hhalf
  linarith

theorem change_density {x : ℝ} {b : ℕ} (hb : 2 ≤ b) (hx : ScaledBound x b) :
    Tendsto (fun n : ℕ => (changeCount x b n : ℝ)/Real.log n) atTop atTop :=
  density_of_log_bound (fun _ ha => log_count_bound hb hx ha)

theorem other_digit_density {x : ℝ} {b : ℕ} (hb : 2 ≤ b) (hx : ScaledBound x b) (d : ℤ) :
    Tendsto (fun n : ℕ => (otherDigitCount x b d n : ℝ)/Real.log n) atTop atTop := by
  apply density_of_log_bound
  intro a ha
  obtain ⟨D, hD⟩ := log_count_bound hb hx (half_pos ha)
  refine ⟨D+a/2, ?_⟩
  filter_upwards [hD] with n hn
  have h := changes_le_other x b d n
  have h' : changeCount x b n ≤ 2 * otherDigitCount x b d n + 1 := by split_ifs at h <;> omega
  have hc : (changeCount x b n : ℝ) ≤ 2 * (otherDigitCount x b d n : ℝ) + 1 := by exact_mod_cast h'
  nlinarith [mul_le_mul_of_nonneg_left hc (half_pos ha).le]

/-! ## Bridge to the 1-indexed `MuBLog.digit` (not in Yu) -/

theorem fractionalDigit_eq_digit (x : ℝ) (b k : ℕ) :
    fractionalDigit x b k = MuBLog.digit b x (k + 1) := by
  simp [fractionalDigit, MuBLog.digit]

theorem digit_bounds_aux (x : ℝ) {b : ℕ} (hb : 2 ≤ b) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ MuBLog.digit b x k ∧ MuBLog.digit b x k < b := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [← fractionalDigit_eq_digit]
  exact fractionalDigit_bounds x hb j

theorem hasSum_digits_inv (x : ℝ) {b : ℕ} (hb : 2 ≤ b) :
    HasSum (fun k : ℕ => (MuBLog.digit b x (k + 1) : ℝ) * ((b : ℝ) ^ (k + 1))⁻¹) (x - ⌊x⌋) := by
  have : NeZero b := ⟨by omega⟩
  have h := Real.hasSum_ofDigitsTerm_digits (Int.fract x) (b := b) (by omega)
    ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  convert h using 1
  swap
  · rfl
  funext k
  rw [Real.ofDigitsTerm, ← fractionalDigit_eq_digit, fractionalDigit_eq_digits x hb k]
  simp

/-- Counting over `1 ≤ k ≤ N` is counting over `k < N` after the shift `k ↦ k + 1`. -/
theorem card_Icc_filter (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    ((Finset.Icc 1 N).filter P).card = ((Finset.range N).filter fun k => P (k + 1)).card := by
  have h : (Finset.Icc 1 N).filter P =
      ((Finset.range N).filter fun k => P (k + 1)).map (addRightEmbedding 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
      addRightEmbedding_apply]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      exact ⟨k - 1, ⟨by omega, by rwa [Nat.sub_add_cancel h1]⟩, by omega⟩
    · rintro ⟨a, ⟨ha, hp⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, hp⟩
  rw [h, Finset.card_map]

theorem changeCount_eq (x : ℝ) (b N : ℕ) :
    changeCount x b N = ((Finset.Icc 1 N).filter fun k =>
      MuBLog.digit b x k ≠ MuBLog.digit b x (k + 1)).card := by
  rw [card_Icc_filter]
  simp only [changeCount, fractionalDigit_eq_digit]

theorem otherDigitCount_eq (x : ℝ) (b : ℕ) (d : ℤ) (N : ℕ) :
    otherDigitCount x b d N = ((Finset.Icc 1 N).filter fun k => MuBLog.digit b x k ≠ d).card := by
  rw [card_Icc_filter]
  simp only [otherDigitCount, fractionalDigit_eq_digit]

end MuBLog.Cor
