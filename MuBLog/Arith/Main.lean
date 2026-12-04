-- Adapted from YinkaiYu/pi-base-b-irrationality-exponent (Apache-2.0), file ResearchClearedMinor.lean; modified.
import MuBLog.ArithInterface
import MuBLog.Arith.Rows
import MuBLog.Yu.Determinant

/-!
# The common-base arithmetic lower bound (the paper)

Proves `MuBLog.ArithStatement` for the base library's `centeredSelectedMinor`. Modifications from
Yu's `selectedMinor_normalized_lower`: integer (not Gaussian-integer) vectors carrying the r-factor,
the extra column cost `baseCost` bounded by the base library's `baseCost_le`, and the base library's
denominator `lcm(1, …, Tᵢ)` bounded by `MatrixArithmetic.log_denominator_le`.
-/

open scoped BigOperators
open OAI.PiExponent
open InterpolationMatrix MatrixArithmetic

namespace MuBLog.Arith

noncomputable section

abbrev Label {m : ℕ} (K : ℕ) (w : Fin m → ℝ) (w0 H : ℝ) :=
  Fin K × ↥(labels w H) × Fin (⌊H / w0⌋₊ + 1)

theorem sum_labels {m K : ℕ} (w : Fin m → ℝ) (w0 H : ℝ) (j : Fin K)
    (f : (Fin m →₀ ℕ) → ℕ → ℂ) :
    (∑ t : Label K w w0 H, if t.1 = j then f t.2.1.1 t.2.2.val else 0) =
      ∑ a ∈ labels w H, ∑ l ∈ Finset.range (⌊H / w0⌋₊ + 1), f a l := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp only [ite_true, Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_eq_sum_range]
    exact Finset.sum_attach (labels w H) (fun a => ∑ l ∈ Finset.range (⌊H / w0⌋₊ + 1), f a l)
  · intro i _ hij
    simp [hij]
  · simp

def labelCost {m K : ℕ} {w0 H : ℝ} {w : Fin m → ℝ} (n : Fin m → ℕ)
    (t : Label K w w0 H) : ℕ := cost n t.2.1.1

def rowOffset {m K : ℕ} {v0 θ H : ℝ} {w : Fin m → ℝ} (n : Fin m → ℕ)
    (ρ : Row K v0 θ w H) : ℕ := cost n (fun i => ρ.2.1 i.succ)

/-- Integer scalar `c_{ρ; j′,a,ℓ}` of the paper. -/
def labelScalar {m K : ℕ} {w0 v0 θ F H : ℝ} (q : Fin m → ℕ)
    (ρ : Row K v0 θ (logWeights q) H) (t : Label K (logWeights q) w0 H) : ℂ :=
  if t.1 = ρ.1 then clearedScalar (truncationOrders q F v0)
    (fun i => ⌊H / logWeights q i⌋₊) (fun i => ρ.2.1 i.succ) (ρ.2.1 0)
    t.2.1.1 t.2.2.val else 0

/-- Integer vector `v_{j′,a,ℓ}` of the paper, indexed by selected columns (with the r-factor). -/
def labelVector {m K : ℕ} {w0 v0 θ H : ℝ} {w : Fin m → ℝ} (rA rB : ℤ) (p : Fin m → ℤ)
    (selection : Row K v0 θ w H → Column w0 w H) (t : Label K w w0 H)
    (σ : Row K v0 θ w H) : ℂ :=
  rFactor rA rB K t.1.val ((selection σ).1 0) *
    vectorCoordinate (fun i => (p i : ℂ)) t.1.val t.2.1.1 t.2.2.val
      ((selection σ).1 0) (fun i => (selection σ).1 i.succ)

/-- Row decomposition (3.2) with integer scalars and integer fixed vectors. -/
theorem clearedMatrix_row_decomposition {m K : ℕ} {w0 v0 θ F H : ℝ}
    (rA rB : ℤ) (hB : 0 < rB) (p : Fin m → ℤ) (b : ℕ) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H) :
    (∀ (ρ : Row K v0 θ (logWeights q) H) (t : Label K (logWeights q) w0 H),
      labelScalar (F := F) q ρ t ∈ (Int.castRingHom ℂ).range) ∧
    (∀ t σ, labelVector rA rB p selection t σ ∈ (Int.castRingHom ℂ).range) ∧
    (∀ ρ σ, clearedMatrix (F := F) rA rB p q selection ρ σ =
      ∑ t, ((b : ℂ) ^ (labelCost n t - rowOffset n ρ) * labelScalar (F := F) q ρ t) *
        labelVector rA rB p selection t σ) := by
  refine ⟨?_, fun t σ => (Int.castRingHom ℂ).range.mul_mem (rFactor_integer _ _ _ _ _)
    (vectorCoordinate_integer _ _ _ _ _ _), ?_⟩
  · intro ρ t
    unfold labelScalar
    split
    · apply clearedScalar_integer
      intro i
      exact (Nat.sub_le _ _).trans (label_degree (fun i => ceil_log_weight_pos (hq i)) t.2.1.2 i)
    · exact (Int.castRingHom ℂ).range.zero_mem
  · intro ρ σ
    rw [selectedMinor_expansion rA rB hB p b n q hqn hq hw0 selection]
    rw [← sum_labels (logWeights q) w0 H ρ.1]
    apply Finset.sum_congr rfl
    intro t _
    dsimp only [labelScalar, labelVector, rowOffset, labelCost]
    split
    · rename_i ht
      rw [ht]
    · simp

/-- The determinant of the cleared minor is an explicit multiple of a power of `b` in `ℤ`
(the common-base divisibility lemma with `R = ℤ`). -/
theorem cleared_det_exists {m K : ℕ} {w0 v0 θ F H : ℝ}
    (rA rB : ℤ) (hB : 0 < rB) (p : Fin m → ℤ) (b : ℕ) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (A : ℕ) (bad : Finset (Label K (logWeights q) w0 H))
    (hbad : ∀ t ∉ bad, A ≤ labelCost n t) :
    ∃ z : ℤ, (clearedMatrix (F := F) rA rB p q selection).det =
      ((b : ℂ) ^ ((Fintype.card (Row K v0 θ (logWeights q) H) - bad.card) * A -
        ∑ ρ : Row K v0 θ (logWeights q) H, rowOffset n ρ)) * (z : ℂ) := by
  classical
  let I := Row K v0 θ (logWeights q) H
  let J := Label K (logWeights q) w0 H
  obtain ⟨hc, hv, hrows⟩ :=
    clearedMatrix_row_decomposition (F := F) rA rB hB p b n q hqn hq hw0 selection
  let c (ρ : I) (t : J) : ℤ := (hc ρ t).choose
  let v (t : J) (σ : I) : ℤ := (hv t σ).choose
  let B : Matrix I I ℤ :=
    fun ρ => ∑ t : J, ((b : ℤ) ^ (labelCost n t - rowOffset n ρ) * c ρ t) • v t
  have hce (ρ : I) (t : J) : Int.castRingHom ℂ (c ρ t) = labelScalar (F := F) q ρ t :=
    (hc ρ t).choose_spec
  have hve (t : J) (σ : I) : Int.castRingHom ℂ (v t σ) = labelVector rA rB p selection t σ :=
    (hv t σ).choose_spec
  have he (ρ σ : I) : Int.castRingHom ℂ (B ρ σ) =
      clearedMatrix (F := F) rA rB p q selection ρ σ := by
    simpa only [B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      map_pow, map_natCast, hce, hve] using (hrows ρ σ).symm
  have hmatrix : B.map (Int.castRingHom ℂ) = clearedMatrix (F := F) rA rB p q selection :=
    Matrix.ext he
  obtain ⟨z, hz⟩ := MuBLog.Yu.Determinant.capacity_dvd_det (b : ℤ) A
    (labelCost n : J → ℕ) (rowOffset n : I → ℕ) c v bad hbad
  refine ⟨z, ?_⟩
  rw [← hmatrix]
  change ((Int.castRingHom ℂ).mapMatrix B).det = _
  rw [← RingHom.map_det]
  change B.det = _ at hz
  rw [hz]
  simp

/-- Logarithmic size of the determinant after scaling rows and columns. -/
theorem scale_log {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (r c : I → ℝ) (hr : ∀ i, 0 < r i) (hc : ∀ i, 0 < c i)
    (hA : A.det ≠ 0) :
    Real.log ‖Matrix.det (fun i j => (r i : ℂ) * ((c j : ℂ) * A i j))‖ =
      (∑ i, Real.log (r i)) + (∑ i, Real.log (c i)) + Real.log ‖A.det‖ := by
  classical
  rw [Arithmetic.det_row_column_scale, norm_mul, norm_mul, norm_prod, norm_prod]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr _), abs_of_pos (hc _)]
  have hrp : 0 < ∏ i, r i := Finset.prod_pos (fun i _ => hr i)
  have hcp : 0 < ∏ i, c i := Finset.prod_pos (fun i _ => hc i)
  rw [Real.log_mul (mul_pos hrp hcp).ne' (norm_ne_zero_iff.mpr hA),
    Real.log_mul hrp.ne' hcp.ne', Real.log_prod (fun i _ => (hr i).ne'),
    Real.log_prod (fun i _ => (hc i).ne')]

theorem rowOffset_log {m K : ℕ} {v0 θ H : ℝ} (b : ℕ) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) :
    (∑ ρ : Row K v0 θ (logWeights q) H, (rowOffset n ρ : ℝ)) * Real.log b =
      rowCost K v0 θ q H := by
  unfold rowCost rowOffset cost
  simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ρ _
  apply Finset.sum_congr rfl
  intro i _
  rw [hqn, Nat.cast_pow, Real.log_pow]
  ring

/-- The row cost cancels against the real logarithm of the extracted denominator powers
(the paper). -/
theorem centeredSelectedMinor_log_lower {m K : ℕ} {w0 v0 θ F H : ℝ}
    (rA rB : ℤ) (hB : 0 < rB) (p : Fin m → ℤ) (b : ℕ) (hb : 2 ≤ b) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (A : ℕ) (bad : Finset (Label K (logWeights q) w0 H))
    (hbad : ∀ t ∉ bad, A ≤ labelCost n t)
    (hdet : (IrrationalityReview.RationalLogArithmeticAssembly.centeredSelectedMinor
      K w0 v0 θ F H rA rB p q selection).det ≠ 0) :
    (((Fintype.card (Row K v0 θ (logWeights q) H) - bad.card) * A : ℕ) : ℝ) * Real.log b -
      (Fintype.card (Row K v0 θ (logWeights q) H) : ℝ) *
        Real.log (denominator q (truncationOrders q F v0) H) - columnCost q selection -
        IrrationalityReview.RationalLogArithmeticAssembly.baseCost rB q selection ≤
      Real.log ‖(IrrationalityReview.RationalLogArithmeticAssembly.centeredSelectedMinor
        K w0 v0 θ F H rA rB p q selection).det‖ := by
  let J := Row K v0 θ (logWeights q) H
  let M := Fintype.card J
  let B := clearedMatrix (F := F) rA rB p q selection
  let D := denominator q (truncationOrders q F v0) H
  let R (ρ : J) := rowScale q (fun i => ρ.2.1 i.succ)
  let C (σ : J) := IrrationalityReview.OAIFormalLogAdapter.baseColumnScale rB K
    ((selection σ).1 0) q (fun i => (selection σ).1 i.succ)
  let V := IrrationalityReview.RationalLogArithmeticAssembly.centeredSelectedMinor
    K w0 v0 θ F H rA rB p q selection
  have hqp : ∀ i, 0 < q i := fun i => lt_of_lt_of_le (by decide) (hq i)
  have hD : 0 < D := denominator_pos _ _ _
  have hR (i : J) : 0 < R i := rowScale_pos hqp _
  have hC (i : J) : 0 < C i := mul_pos (pow_pos (by exact_mod_cast hB) _) (columnScale_pos hqp _)
  have hform : B = fun i j => ((D * R i : ℝ) : ℂ) * ((C j : ℂ) * V i j) := rfl
  have hBdet : B.det ≠ 0 := by
    rw [hform, Arithmetic.det_row_column_scale]
    apply mul_ne_zero _ hdet
    apply mul_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro i _
      exact_mod_cast (mul_pos hD (hR i)).ne'
    · apply Finset.prod_ne_zero_iff.mpr
      intro i _
      exact_mod_cast (hC i).ne'
  have hlogEq : Real.log ‖B.det‖ =
      (M : ℝ) * Real.log D - rowCost K v0 θ q H + columnCost q selection +
        IrrationalityReview.RationalLogArithmeticAssembly.baseCost rB q selection +
        Real.log ‖V.det‖ := by
    rw [hform, scale_log V _ _ (fun i => mul_pos hD (hR i)) hC hdet]
    simp_rw [Real.log_mul hD.ne' (hR _).ne']
    simp only [R, C, log_rowScale hqp,
      IrrationalityReview.RationalLogArithmeticAssembly.log_baseColumnScale rB K _ q hB hqp,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_neg_distrib, rowCost, columnCost,
      IrrationalityReview.RationalLogArithmeticAssembly.baseCost, M, J]
    ring
  let U := (M - bad.card) * A
  let W := ∑ ρ : J, rowOffset n ρ
  obtain ⟨z, hz⟩ := cleared_det_exists (F := F) rA rB hB p b n q hqn hq hw0 selection A bad hbad
  change B.det = (b : ℂ) ^ (U - W) * (z : ℂ) at hz
  have hzn : z ≠ 0 := by
    intro hzero
    rw [hzero, Int.cast_zero, mul_zero] at hz
    exact hBdet hz
  have hbp : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb1 : 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hz1 : (1 : ℝ) ≤ ‖(z : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hzn
  have hnormz : (0 : ℝ) < ‖(z : ℂ)‖ := lt_of_lt_of_le zero_lt_one hz1
  have hpow : ((U - W : ℕ) : ℝ) * Real.log b ≤ Real.log ‖B.det‖ := by
    rw [hz, norm_mul, norm_pow, Complex.norm_natCast, Real.log_mul
      (pow_pos hbp _).ne' hnormz.ne', Real.log_pow]
    have hh := Real.log_nonneg hz1
    linarith
  have hNat : (U : ℝ) - (W : ℝ) ≤ ((U - W : ℕ) : ℝ) := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (by omega : U ≤ (U - W) + W)
  have hwc : (W : ℝ) * Real.log b = rowCost K v0 θ q H := by
    simpa only [W, Nat.cast_sum] using
      rowOffset_log (K := K) (v0 := v0) (θ := θ) (H := H) b n q hqn
  have hReal := mul_le_mul_of_nonneg_right hNat (Real.log_nonneg hb1)
  rw [hlogEq] at hpow
  change (U : ℝ) * _ - (M : ℝ) * _ - _ - _ ≤ _
  linarith

/-- A tag is cheap when its multi-index lies in the smaller simplex. -/
def cheap {m : ℕ} (K : ℕ) (w : Fin m → ℝ) (w0 H U : ℝ) : Finset (Label K w w0 H) :=
  Finset.univ.filter (fun t => t.2.1.1 ∈ labels w U)

/-- Every cheap tag injects into the product of the smaller simplex and the
two finite horizontal coordinates. -/
theorem cheap_card {m : ℕ} (K : ℕ) (w : Fin m → ℝ) (w0 H U : ℝ) :
    (cheap K w w0 H U).card ≤ K * (⌊H / w0⌋₊ + 1) * (realWeightedSimplex w U).card := by
  classical
  let f (t : ↥(cheap K w w0 H U)) : Fin K × ↥(labels w U) × Fin (⌊H / w0⌋₊ + 1) :=
    (t.1.1, ⟨t.1.2.1.1, (Finset.mem_filter.mp t.2).2⟩, t.1.2.2)
  have hinj : Function.Injective f := by
    rintro ⟨⟨j,⟨a,ha⟩,l⟩,hx⟩ ⟨⟨j',⟨a',ha'⟩,l'⟩,hy⟩ hh
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at hh
    rcases hh with ⟨rfl,rfl,rfl⟩
    rfl
  have h := Fintype.card_le_of_injective f hinj
  simpa [Fintype.card_prod, labels_card, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

/-- Threshold in powers of the common base for noncheap tags. -/
theorem cheap_cost {m K : ℕ} {w0 H U wmin : ℝ} (b : ℕ) (hb : 2 ≤ b)
    (n q : Fin m → ℕ) (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i)
    (hmin : 0 < wmin) (hwm : ∀ i, wmin ≤ logWeights q i)
    (t : Label K (logWeights q) w0 H) (ht : t ∉ cheap K (logWeights q) w0 H U) :
    ⌈(U - H / wmin) / Real.log b⌉₊ ≤ labelCost n t := by
  classical
  let w := logWeights q
  let a := t.2.1.1
  have hw : ∀ i, 0 < w i := fun i => ceil_log_weight_pos (hq i)
  have hhi : ¬ a ∈ labels w U := fun ha => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
  have hgt := lt_of_not_ge (fun hh => hhi ((mem_labels w hw U a).mpr hh))
  have hinc := (mem_labels w hw H a).mp t.2.1.2
  have hn (i : Fin m) : Real.log (q i) = n i * Real.log b := by
    rw [hqn, Nat.cast_pow, Real.log_pow]
  have hcost : (∑ i, (a i : ℝ) * Real.log (q i)) = (labelCost n t : ℝ) * Real.log b := by
    simp only [labelCost, cost, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hn]
    dsimp only [a]
    ring
  have hweight := Arithmetic.row_log_cost_lower Finset.univ a q wmin H hmin
    (fun i _ => hwm i) (by simpa [w, logWeights, mul_comm] using hinc)
  have hweight' : (∑ i, w i * (a i : ℝ)) - H / wmin ≤ (labelCost n t : ℝ) * Real.log b := by
    rw [← hcost]
    simpa only [w, logWeights, mul_comm] using hweight
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < b)))).mpr
  linarith

/-- The arithmetic lower bound, in the form of `MuBLog.ArithStatement`. -/
theorem arith : MuBLog.ArithStatement := by
  intro m K w0 v0 θ F H wmin A η rA rB p b hb n q hqn hq hB hw0 hK hv0 hθ hH hF hA hmin hwm
    hcount selection hdet
  let I := Row K v0 θ (logWeights q) H
  let R := Fintype.card I
  let Bd := cheap K (logWeights q) w0 H (A * H)
  let D := denominator q (truncationOrders q F v0) H
  let X := ⌈(A * H - H / wmin) / Real.log (b : ℝ)⌉₊
  let E := Arithmetic.lcmConstant * F * m / v0 +
    Arithmetic.lcmConstant * ∑ i, 1 / logWeights q i
  let db := ((K - 1 : ℕ) : ℝ) * Real.log (rB : ℝ) / w0
  let iw := 1 / wmin
  have hw : ∀ i, 0 < logWeights q i := fun i => ceil_log_weight_pos (hq i)
  have hRpos : 0 < (R : ℝ) := by exact_mod_cast actual_row_card_pos hK hv0 hθ hH hw
  have hBd : (Bd.card : ℝ) ≤ η * R :=
    (by exact_mod_cast cheap_card K (logWeights q) w0 H (A * H) :
      (Bd.card : ℝ) ≤ ((K * (⌊H / w0⌋₊ + 1) *
        (realWeightedSimplex (logWeights q) (A * H)).card : ℕ) : ℝ)).trans hcount
  have he := centeredSelectedMinor_log_lower (F := F) rA rB hB p b hb n q hqn hq hw0 selection X Bd
    (fun t ht => cheap_cost b hb n q hqn hq hmin hwm t ht) hdet
  have hD : Real.log D ≤ H * E := log_denominator_le F v0 H hF hv0 hH hw
  have hC := selected_column_log_cost_le q hq hw0 selection
  have hbase := IrrationalityReview.RationalLogArithmeticAssembly.baseCost_le rB q hB hq hw0
    selection
  have hbase' : IrrationalityReview.RationalLogArithmeticAssembly.baseCost rB q selection ≤
      (R : ℝ) * H * db := by
    refine hbase.trans (le_of_eq ?_)
    dsimp only [db, R, I]
    ring
  have hlog : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hX : A * H - H * iw ≤ (X : ℝ) * Real.log b := by
    have h := (div_le_iff₀ hlog).mp (Nat.le_ceil ((A * H - H / wmin) / Real.log (b : ℝ)))
    have hiw : H * iw = H / wmin := by dsimp only [iw]; ring
    rw [hiw]
    exact h
  have hkeep : ((R - Bd.card : ℕ) : ℝ) ≥ (1 - η) * R := by
    have hdiff : (R : ℝ) - Bd.card ≤ ((R - Bd.card : ℕ) : ℝ) := by
      apply sub_le_iff_le_add.mpr
      exact_mod_cast (by omega : R ≤ (R - Bd.card) + Bd.card)
    linarith
  have hkeep' : ((R - Bd.card : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.sub_le _ _
  have hiw0 : 0 ≤ iw := by dsimp only [iw]; exact div_nonneg zero_le_one hmin.le
  have hLX := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg (R - Bd.card) : (0 : ℝ) ≤ _)
  have hAX := mul_le_mul_of_nonneg_right hkeep (mul_nonneg hA hH.le)
  have hMX := mul_le_mul_of_nonneg_right hkeep' (mul_nonneg hH.le hiw0)
  have hDX := mul_le_mul_of_nonneg_left hD hRpos.le
  change (((R - Bd.card) * X : ℕ) : ℝ) * Real.log b - (R : ℝ) * Real.log D -
    columnCost q selection -
    IrrationalityReview.RationalLogArithmeticAssembly.baseCost rB q selection ≤ _ at he
  rw [Nat.cast_mul] at he
  apply (le_div_iff₀ (mul_pos hRpos hH)).mpr
  change (-1 + (1 - η) * A - (E + iw + db)) * ((R : ℝ) * H) ≤ _
  change columnCost q selection ≤ (R : ℝ) * H at hC
  ring_nf at he hLX hAX hMX hDX hC hbase' ⊢
  linarith only [he, hLX, hAX, hMX, hDX, hC, hbase']

end
end MuBLog.Arith
