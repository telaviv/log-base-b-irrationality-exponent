-- Adapted from YinkaiYu/pi-base-b-irrationality-exponent (Apache-2.0), file ResearchClearedRows.lean; modified.
import RationalLogArithmeticAssembly
import MuBLog.Yu.TaylorDenominator

/-!
# The r-twisted row decomposition (the paper)

Modifications from Yu's π version:
* the additive centres are the real rationals `j * p i / q i` (π had `2 i j p i / q i`), so all
  vectors are ordinary integers;
* the multiplicative centre `(rA / rB)^j` of the base library's `centeredSelectedMinor` is cleared by the
  column factor `rB^((K-1) h)`; the resulting factor `rA^(j h) rB^((K-1-j) h)` depends only on `j` and the
  column, so it is placed in the label vectors (`rFactor`);
* the Taylor denominator is the base library's `lcm(1, …, T)`.
-/

open scoped BigOperators
open OAI.PiExponent

namespace MuBLog.Arith

open InterpolationMatrix

/-- Absorb the row and column powers into the centers and increments. -/
theorem scale_entry {m : ℕ} (q r : Fin m → ℂ)
    (G : Fin m → Polynomial ℂ) (hq : ∀ i, q i ≠ 0)
    (j s h : ℕ) (β α : Fin m → ℕ) :
    ((∏ i, q i ^ α i) / (∏ i, q i ^ β i)) * entry r G j s β h α =
      entry (fun i => q i * r i) (fun i => Polynomial.C (q i) * G i) j s β h α := by
  classical
  by_cases hβα : ∀ i, β i ≤ α i
  · have hratio : (∏ i, q i ^ α i) / (∏ i, q i ^ β i) =
        ∏ i, q i ^ (α i - β i) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro i _
      simpa only [div_eq_mul_inv] using (pow_sub₀ (q i) (hq i) (hβα i)).symm
    have hm := scalar_product_mul_coeff q (fun i => α i - β i)
      ((1 + Polynomial.X) ^ h)
      (fun i => Polynomial.C ((j : ℂ) * r i) + G i) s
    have hp (i : Fin m) : Polynomial.C (q i) *
        (Polynomial.C ((j : ℂ) * r i) + G i) =
        Polynomial.C ((j : ℂ) * (q i * r i)) + Polynomial.C (q i) * G i := by
      rw [mul_add, ← map_mul]
      congr 2
      ring
    simp_rw [hp] at hm
    rw [hratio, entry_eq_binomial_product, entry_eq_binomial_product,
      mul_left_comm, hm]
  · rw [entry_eq_zero_of_not_le _ _ _ _ _ _ _ hβα,
      entry_eq_zero_of_not_le _ _ _ _ _ _ _ hβα, mul_zero]

/-- A common label set for the shifted monomials of every selected column. -/
theorem support_shift_subset {m : ℕ} (z : Fin m → ℂ) (α : Fin m → ℕ)
    (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ S) :
    (RowTranslation.shift (fun i => Polynomial.C (z i))
      (MvPolynomial.monomial (exponentVector α) (1 : Polynomial ℂ))).support ⊆ S := by
  classical
  intro a ha
  apply hS
  intro i
  by_contra! h
  apply MvPolynomial.mem_support_iff.mp ha
  change RowTranslation.shiftCoefficient _ a (exponentVector α) = _
  rw [RowTranslation.shiftCoefficient_eq]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [Nat.choose_eq_zero_of_lt h]

/-- Coordinate of a fixed row vector, independent of the output derivative. -/
noncomputable def centerFactor {m : ℕ} (z : Fin m → ℂ)
    (a : Fin m →₀ ℕ) (α : Fin m → ℕ) : ℂ :=
  ∏ i, ((α i).choose (a i) : ℂ) * z i ^ (α i - a i)

/-- The multivariate shift splits into a center and the variable part. -/
theorem shift_split {m : ℕ} (z : Fin m → ℂ) (q : Fin m → ℂ)
    (G : Fin m → Polynomial ℂ) (β α : Fin m → ℕ)
    (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ S) :
    RowTranslation.shiftCoefficient
      (fun i => Polynomial.C (z i) + Polynomial.C (q i) * G i)
      (exponentVector β) (exponentVector α) =
    ∑ a ∈ S, Polynomial.C (centerFactor z a α *
          (∏ i, ((a i).choose (β i) : ℂ)) * ∏ i, q i ^ (a i - β i)) *
        ∏ i, G i ^ (a i - β i) := by
  classical
  let p := RowTranslation.shift (fun i => Polynomial.C (z i))
    (MvPolynomial.monomial (exponentVector α) (1 : Polynomial ℂ))
  have hcc (a : Fin m →₀ ℕ) : p.coeff a = Polynomial.C (centerFactor z a α) := by
    change RowTranslation.shiftCoefficient _ a (exponentVector α) = _
    rw [RowTranslation.shiftCoefficient_eq]
    simp [centerFactor]
  have hsplit : RowTranslation.shiftCoefficient
        (fun i => Polynomial.C (z i) + Polynomial.C (q i) * G i)
        (exponentVector β) (exponentVector α) =
      (RowTranslation.shift (fun i => Polynomial.C (q i) * G i) p).coeff
        (exponentVector β) := by
    simp only [p, RowTranslation.shift_add, RowTranslation.shiftCoefficient, add_comm]
  rw [hsplit, RowTranslation.coeff_shift_over _ _ _ S (support_shift_subset z α S hS)]
  apply Finset.sum_congr rfl
  intro a _
  rw [hcc, RowTranslation.shiftCoefficient_eq]
  simp only [exponentVector_apply, mul_pow, Finset.prod_mul_distrib, map_mul, map_prod,
    map_pow, map_natCast]
  ring

/-- Expansion of an actual interpolation entry into row scalars and common vectors. -/
theorem entry_expansion {m : ℕ} (r q : Fin m → ℂ)
    (G : Fin m → Polynomial ℂ) (j s h : ℕ) (β α : Fin m → ℕ)
    (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ S) :
    entry r (fun i => Polynomial.C (q i) * G i) j s β h α =
      ∑ a ∈ S, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal s,
        ((∏ i, ((a i).choose (β i) : ℂ)) * (∏ i, q i ^ (a i - β i)) *
          (∏ i, G i ^ (a i - β i)).coeff kl.2) *
        ((h.choose kl.1 : ℂ) * centerFactor (fun i => (j : ℂ) * r i) a α) := by
  classical
  have hm : (monomialImage r (fun i => Polynomial.C (q i) * G i) j h α).coeff
      (exponentVector β) = (1 + Polynomial.X) ^ h *
        RowTranslation.shiftCoefficient
          (fun i => Polynomial.C ((j : ℂ) * r i) + Polynomial.C (q i) * G i)
          (exponentVector β) (exponentVector α) := by
    rw [monomialImage, MvPolynomial.coeff_C_mul, RowTranslation.shiftCoefficient,
      RowTranslation.shift_monomial_one]
    simp only [exponentVector_apply, add_comm]
  rw [entry, hm, shift_split _ q G β α S hS, Finset.mul_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro a _
  rw [Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro kl _
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_one_add_X_pow]
  ring

/-- Ordinary integer coefficients remain after extracting the common-base powers. -/
theorem row_scalar_integral {m : ℕ} (T e β : Fin m → ℕ) (a : Fin m →₀ ℕ)
    (hdeg : ∀ i, a i - β i ≤ e i) (k : ℕ) :
    (∏ i, (Nat.lcmUpto (T i) : ℂ) ^ e i) *
      (∏ i, ((a i).choose (β i) : ℂ)) *
      (∏ i, truncatedLog (T i) ^ (a i - β i)).coeff k ∈ (Int.castRingHom ℂ).range := by
  have h := MuBLog.Yu.TaylorDenominator.product_coeff_integral T e (fun i => a i - β i) hdeg k
  have hc : (∏ i, ((a i).choose (β i) : ℂ)) ∈ (Int.castRingHom ℂ).range := by
    exact ⟨(∏ i, ((a i).choose (β i) : ℤ)), by simp⟩
  convert (Int.castRingHom ℂ).range.mul_mem h hc using 1
  unfold truncatedLog
  ring

/-- Sum over one fixed horizontal label set shared by every determinant row.
The second coordinate of the antidiagonal is recovered from the first. -/
theorem fixed_labels (s L : ℕ) (f : ℕ → ℕ → ℂ)
    (hz : ∀ l k, L < l → f l k = 0) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, f p.1 p.2) =
      ∑ l ∈ Finset.range (L + 1), if l ≤ s then f l (s - l) else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
  by_cases h : s ≤ L
  · calc
      _ = ∑ l ∈ Finset.range (s + 1), if l ≤ s then f l (s - l) else 0 := by
        apply Finset.sum_congr rfl
        intro l hl
        simp only [Finset.mem_range] at hl
        simp [show l ≤ s by omega]
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro l _ hl
        simp only [Finset.mem_range] at hl
        simp [show ¬ l ≤ s by omega]
  · calc
      _ = ∑ l ∈ Finset.range (L + 1), f l (s - l) := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro l _ hl
        simp only [Finset.mem_range] at hl
        exact hz _ _ (by omega)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro l hl
        simp only [Finset.mem_range] at hl
        simp [show l ≤ s by omega]

/-- Integer exponent charged to a vector label. -/
def cost {m : ℕ} (n : Fin m → ℕ) (a : Fin m → ℕ) : ℕ := ∑ i, n i * a i

theorem extract_base {m : ℕ} (b : ℕ) (n β : Fin m → ℕ) (a : Fin m →₀ ℕ) :
    (∏ i, ((a i).choose (β i) : ℂ)) *
        (∏ i, ((b : ℂ) ^ n i) ^ (a i - β i)) =
      (∏ i, ((a i).choose (β i) : ℂ)) * (b : ℂ) ^ (cost n a - cost n β) := by
  classical
  by_cases hb : ∀ i, β i ≤ a i
  · congr 1
    simp only [← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    have h : (∑ i, n i * (a i - β i)) + cost n β = cost n a := by
      unfold cost
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Nat.mul_add, Nat.sub_add_cancel (hb i)]
    omega
  · push Not at hb
    obtain ⟨i, hi⟩ := hb
    have hz : (∏ i, ((a i).choose (β i) : ℂ)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [Nat.choose_eq_zero_of_lt hi]
    simp [hz]

/-- The horizontal vector depends on `j`, `a`, `l` and the column only (real centres `z`). -/
noncomputable def vectorCoordinate {m : ℕ} (z : Fin m → ℂ)
    (j : ℕ) (a : Fin m →₀ ℕ) (l h : ℕ) (α : Fin m → ℕ) : ℂ :=
  (h.choose l : ℂ) * centerFactor (fun i => (j : ℂ) * z i) a α

/-- The scalar depends on the row and the label and is independent of the column. -/
noncomputable def clearedScalar {m : ℕ} (T e β : Fin m → ℕ) (s : ℕ)
    (a : Fin m →₀ ℕ) (l : ℕ) : ℂ :=
  if l ≤ s then
    (∏ i, (Nat.lcmUpto (T i) : ℂ) ^ e i) * (∏ i, ((a i).choose (β i) : ℂ)) *
      (∏ i, truncatedLog (T i) ^ (a i - β i)).coeff (s - l)
  else 0

theorem clearedScalar_integer {m : ℕ} (T e β : Fin m → ℕ) (s : ℕ)
    (a : Fin m →₀ ℕ) (l : ℕ) (hdeg : ∀ i, a i - β i ≤ e i) :
    clearedScalar T e β s a l ∈ (Int.castRingHom ℂ).range := by
  unfold clearedScalar
  split
  · exact row_scalar_integral _ _ _ _ hdeg _
  · exact (Int.castRingHom ℂ).range.zero_mem

theorem vectorCoordinate_integer {m : ℕ} (p : Fin m → ℤ)
    (j : ℕ) (a : Fin m →₀ ℕ) (l h : ℕ) (α : Fin m → ℕ) :
    vectorCoordinate (fun i => (p i : ℂ)) j a l h α ∈ (Int.castRingHom ℂ).range := by
  classical
  unfold vectorCoordinate centerFactor
  refine ⟨(h.choose l : ℤ) * ∏ i, ((α i).choose (a i) : ℤ) * ((j : ℤ) * p i) ^ (α i - a i), ?_⟩
  simp

/-- An exact expansion of the cleared entries with real rational centres `z i / q i`, when all
denominators are powers of `b`. Both `S` and `L` may be chosen uniformly for a selected minor. -/
theorem cleared_entry_expansion {m : ℕ} (b : ℕ) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, q i ≠ 0) (z : Fin m → ℂ)
    (T e β α : Fin m → ℕ) (j s h L : ℕ) (hh : h ≤ L)
    (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ S) :
    (∏ i, (Nat.lcmUpto (T i) : ℂ) ^ e i) *
      ((∏ i, (q i : ℂ) ^ α i) / (∏ i, (q i : ℂ) ^ β i)) *
      entry (fun i => z i / (q i : ℂ)) (fun i => truncatedLog (T i)) j s β h α =
    ∑ a ∈ S, ∑ l ∈ Finset.range (L + 1),
      ((b : ℂ) ^ (cost n a - cost n β) * clearedScalar T e β s a l) *
        vectorCoordinate z j a l h α := by
  classical
  have hqC (i : Fin m) : (q i : ℂ) ≠ 0 := by exact_mod_cast hq i
  have hqb (i : Fin m) : (q i : ℂ) = (b : ℂ) ^ n i := by rw [hqn i, Nat.cast_pow]
  rw [mul_assoc, scale_entry _ _ _ hqC]
  have hcenter (i : Fin m) : (q i : ℂ) * (z i / (q i : ℂ)) = z i := by
    field_simp [hqC i]
  simp_rw [hcenter]
  rw [entry_expansion _ _ _ _ _ _ _ _ S hS, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [fixed_labels s L (fun l k =>
    ((∏ i, ((a i).choose (β i) : ℂ)) * (∏ i, (q i : ℂ) ^ (a i - β i)) *
      (∏ i, truncatedLog (T i) ^ (a i - β i)).coeff k) *
        ((h.choose l : ℂ) * centerFactor (fun i => (j : ℂ) * z i) a α))]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    unfold clearedScalar vectorCoordinate
    split
    · simp only [hqb]
      rw [extract_base]
      ring
    · simp
  · intro l k hl
    simp [Nat.choose_eq_zero_of_lt (show h < l by omega)]

/-- The full label simplex used simultaneously for every selected column. -/
noncomputable def labels {m : ℕ} (w : Fin m → ℝ) (H : ℝ) : Finset (Fin m →₀ ℕ) :=
  (realWeightedSimplex w H).map Finsupp.equivFunOnFinite.symm.toEmbedding

theorem labels_card {m : ℕ} (w : Fin m → ℝ) (H : ℝ) :
    (labels w H).card = (realWeightedSimplex w H).card := Finset.card_map _

theorem mem_labels {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (H : ℝ) (a : Fin m →₀ ℕ) :
    a ∈ labels w H ↔ ∑ i, w i * (a i : ℝ) ≤ H := by
  classical
  rw [labels, Finset.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (mem_realWeightedSimplex hw).mp hv
  · intro h
    exact ⟨Finsupp.equivFunOnFinite a, (mem_realWeightedSimplex hw).mpr h,
      Finsupp.equivFunOnFinite.symm_apply_apply a⟩

theorem labels_column {m : ℕ} {w0 H : ℝ} {w : Fin m → ℝ}
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i) (c : Column w0 w H)
    (a : Fin m →₀ ℕ) (ha : ∀ i, a i ≤ c.1 i.succ) : a ∈ labels w H := by
  apply (mem_labels w hw H a).mpr
  have hs : (∑ i, w i * (a i : ℝ)) ≤ ∑ i, w i * (c.1 i.succ : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ha i) (hw i).le
  have hh := column_weight_le hw0 hw c
  have h0 : 0 ≤ w0 * (c.1 0 : ℝ) := mul_nonneg hw0.le (Nat.cast_nonneg _)
  linarith

theorem label_degree {m : ℕ} {H : ℝ} {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {a : Fin m →₀ ℕ} (ha : a ∈ labels w H) (i : Fin m) :
    a i ≤ ⌊H / w i⌋₊ := by
  apply Nat.le_floor
  apply (le_div_iff₀ (hw i)).mpr
  rw [mul_comm]
  exact (Finset.single_le_sum (f := fun j => w j * (a j : ℝ))
    (fun j _ => mul_nonneg (hw j).le (Nat.cast_nonneg _)) (Finset.mem_univ i)).trans
      ((mem_labels w hw H a).mp ha)

theorem column_horizontal_degree {m : ℕ} {w0 H : ℝ} {w : Fin m → ℝ}
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i) (c : Column w0 w H) :
    c.1 0 ≤ ⌊H / w0⌋₊ := by
  apply Nat.le_floor
  apply (le_div_iff₀ hw0).mpr
  have hs : (0 : ℝ) ≤ ∑ i, w i * (c.1 i.succ : ℝ) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _))
  have hh := column_weight_le hw0 hw c
  linarith

open MatrixArithmetic

/-- The r-factor `rA^(j h) rB^((K-1-j) h)` of the paper; it depends on `j` and the column only. -/
noncomputable def rFactor (rA rB : ℤ) (K j h : ℕ) : ℂ :=
  (rA : ℂ) ^ (j * h) * (rB : ℂ) ^ ((K - 1 - j) * h)

theorem rFactor_integer (rA rB : ℤ) (K j h : ℕ) :
    rFactor rA rB K j h ∈ (Int.castRingHom ℂ).range :=
  ⟨rA ^ (j * h) * rB ^ ((K - 1 - j) * h), by simp [rFactor]⟩

/-- The scaled matrix of the paper: row `ρ` times `D_H / Π q_i^{β_i}`, column `σ` times
`rB^((K-1)h) Π q_i^{α_i}` (the base library's `baseColumnScale`). -/
noncomputable def clearedMatrix {m K : ℕ} {w0 v0 θ F H : ℝ}
    (rA rB : ℤ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H) :
    Matrix (Row K v0 θ (logWeights q) H) (Row K v0 θ (logWeights q) H) ℂ :=
  fun ρ σ =>
    ((denominator q (truncationOrders q F v0) H * rowScale q (fun i => ρ.2.1 i.succ) : ℝ) : ℂ) *
      (((IrrationalityReview.OAIFormalLogAdapter.baseColumnScale rB K ((selection σ).1 0) q
          (fun i => (selection σ).1 i.succ) : ℝ) : ℂ) *
        IrrationalityReview.RationalLogArithmeticAssembly.centeredSelectedMinor
          K w0 v0 θ F H rA rB p q selection ρ σ)

theorem clearedMatrix_apply {m K : ℕ} {w0 v0 θ F H : ℝ}
    (rA rB : ℤ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (ρ σ : Row K v0 θ (logWeights q) H) :
    clearedMatrix (F := F) rA rB p q selection ρ σ =
      (∏ i, (Nat.lcmUpto (truncationOrders q F v0 i) : ℂ) ^ ⌊H / logWeights q i⌋₊) *
        ((∏ i, (q i : ℂ) ^ (selection σ).1 i.succ) / (∏ i, (q i : ℂ) ^ ρ.2.1 i.succ)) *
        ((rB : ℂ) ^ ((K - 1) * (selection σ).1 0) *
          IrrationalityReview.OAIFormalLogAdapter.centeredEntry (((rA : ℂ) / (rB : ℂ)) ^ ρ.1.val)
            (fun k => (p k : ℂ) / (q k : ℂ))
            (fun k => truncatedLog (truncationOrders q F v0 k)) ρ.1.val (ρ.2.1 0)
            (fun i => ρ.2.1 i.succ) ((selection σ).1 0) (fun i => (selection σ).1 i.succ)) := by
  simp only [clearedMatrix, IrrationalityReview.RationalLogArithmeticAssembly.centeredSelectedMinor,
    IrrationalityReview.OAIFormalLogAdapter.centeredRationalMatrix,
    IrrationalityReview.OAIFormalLogAdapter.baseColumnScale, denominator, rowScale, columnScale,
    Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_inv, Complex.ofReal_intCast]
  ring

/-- The entry factorization (3.2) for the actual selected minor and its paper-defined scales. -/
theorem selectedMinor_expansion {m K : ℕ} {w0 v0 θ F H : ℝ}
    (rA rB : ℤ) (hB : 0 < rB) (p : Fin m → ℤ) (b : ℕ) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (ρ σ : Row K v0 θ (logWeights q) H) :
    clearedMatrix (F := F) rA rB p q selection ρ σ =
    ∑ a ∈ labels (logWeights q) H, ∑ l ∈ Finset.range (⌊H / w0⌋₊ + 1),
      ((b : ℂ) ^ (cost n a - cost n (fun i => ρ.2.1 i.succ)) *
        clearedScalar (truncationOrders q F v0) (fun i => ⌊H / logWeights q i⌋₊)
          (fun i => ρ.2.1 i.succ) (ρ.2.1 0) a l) *
        (rFactor rA rB K ρ.1.val ((selection σ).1 0) *
          vectorCoordinate (fun i => (p i : ℂ)) ρ.1.val a l ((selection σ).1 0)
            (fun i => (selection σ).1 i.succ)) := by
  have hw : ∀ i, 0 < logWeights q i := fun i => ceil_log_weight_pos (hq i)
  have hq0 : ∀ i, q i ≠ 0 := fun i => by have := hq i; omega
  have he := cleared_entry_expansion b n q hqn hq0 (fun i => (p i : ℂ))
    (truncationOrders q F v0) (fun i => ⌊H / logWeights q i⌋₊) (fun i => ρ.2.1 i.succ)
    (fun i => (selection σ).1 i.succ) ρ.1.val (ρ.2.1 0) ((selection σ).1 0)
    ⌊H / w0⌋₊ (column_horizontal_degree hw0 hw (selection σ))
    (labels (logWeights q) H) (labels_column hw0 hw (selection σ))
  rw [clearedMatrix_apply, IrrationalityReview.OAIFormalLogAdapter.rational_base_column_scale
    rA rB K ρ.1.val (ρ.2.1 0) hB.ne' ρ.1.isLt]
  calc
    _ = rFactor rA rB K ρ.1.val ((selection σ).1 0) *
        ((∏ i, (Nat.lcmUpto (truncationOrders q F v0 i) : ℂ) ^ ⌊H / logWeights q i⌋₊) *
          ((∏ i, (q i : ℂ) ^ (selection σ).1 i.succ) / (∏ i, (q i : ℂ) ^ ρ.2.1 i.succ)) *
          entry (fun i => (p i : ℂ) / (q i : ℂ))
            (fun i => truncatedLog (truncationOrders q F v0 i)) ρ.1.val (ρ.2.1 0)
            (fun i => ρ.2.1 i.succ) ((selection σ).1 0) (fun i => (selection σ).1 i.succ)) := by
      unfold rFactor
      ring
    _ = _ := by
      rw [he, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring

end MuBLog.Arith
