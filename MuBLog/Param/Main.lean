-- Adapted from YinkaiYu/pi-base-b-irrationality-exponent (Apache-2.0), file ResearchRestrictedComparison.lean; modified.
-- Parts adapted from r52367950-max/rational-log-irrationality (Apache-2.0), files RationalLogMain.lean, RationalLogAsymptotic.lean; modified.
import MuBLog.Interface
import MuBLog.ArithInterface
import MuBLog.Param.Data
import MuBLog.Param.CheapTags
import RationalLogMain

/-!
# Theorem A from the arithmetic statement (the paper)

* Interpolation: the base library's distinct-centre interpolation, with centres
  `r ^ j` and `j p_i / q_i`, at the geometry of `d.sel` (`cofinal_packets`).
* Analytic upper bound: the base library's `actual_minor_analytic_bound`, which needs
  only `0 ≤ ν`, for the analytic data `MuData.toAnalytic` at the exponent `ν` itself.
* Arithmetic lower bound: the hypothesis `arith : MuBLog.ArithStatement`, with the label
  cap obtained from the collision rate (`CheapTags.cheap_count_of_collision`).
* Contradiction: Yu's comparison, with parameters at `ν + 1` (`MuData`).
-/

set_option autoImplicit false

namespace MuBLog.Param

open Filter OAI.PiExponent RationalLogReview
open scoped Topology

variable {r : ℚ} {b : ℕ} {nu Lambda c : ℝ}

/-- The base library's analytic data at exponent `ν`, built from `MuData`. -/
noncomputable def MuData.toAnalytic (hr : 0 < r) (d : MuData r b nu Lambda c) :
    Analytic.Data nu := {
  r := r, r_pos := hr, m := d.sel.m, K := d.sel.K, K_pos := d.sel.K_pos,
  w0 := d.sel.w0, v0 := d.sel.v0, theta := d.sel.base.theta, A := d.sel.base.A,
  w0_pos := d.sel.w0_pos, v0_pos := d.sel.v0_pos, theta_pos := d.sel.base.theta_pos,
  A_pos := d.sel.base.A_pos, eta := d.sel.base.eta, eta_pos := d.sel.base.eta_pos,
  F0 := d.sel.F0, F0_pos := d.sel.F0_pos, wstar := d.sel.wstar, wstar_pos := d.sel.wstar_pos,
  R0 := Parameters.baseRadius r,
  R0_pos := lt_of_lt_of_le zero_lt_one (Parameters.baseRadius_bounds r).1,
  p := fun i => d.p i.val, q := fun i => d.sel.q i.val,
  q_two_le := fun i => (d.sel.approximations i.val).1,
  approximations := fun i => d.approximations i.val,
  wstar_lower := by
    intro i
    change d.sel.wstar ≤ (⌈Real.log (d.sel.q i.val)⌉₊ : ℝ)
    rw [← d.sel.w_log i.val]
    exact d.sel.wstar_lower i,
  radius_budget := by
    rw [Complex.norm_real]
    exact (Parameters.baseRadius_bounds r).2.le
}

/-- Interpolation at cofinally many degrees (the paper), with the
centres `r ^ j` and `j p_i / q_i`. -/
theorem cofinal_packets (hr : 0 < r) (hne : r ≠ 1) (d : MuData r b nu Lambda c) (L : ℝ) :
    ∃ H : ℚ, L ≤ (H : ℝ) ∧
      Function.Surjective (DistinctMultiplicative.packetMapAt
        (Analytic.sourceWeights (d.toAnalytic hr)) (Analytic.targetWeights (d.toAnalytic hr)) H
        (fun j : Fin d.sel.K => (r : ℂ) ^ j.val)
        (fun j : Fin d.sel.K => fun i => (j.val : ℂ) * ((d.p i.val : ℂ) / (d.sel.q i.val : ℂ)))) := by
  have hA := DistinctMultiplicative.Degree.Weighted.eventual_interpolation_of_separated_weights
    (GeometryParameters.sourceWeights d.sel) (GeometryParameters.targetWeights d.sel)
    (GeometryParameters.sourceWeights_pos d.sel) (GeometryParameters.targetWeights_pos d.sel)
    d.sel.K d.sel.sigma (by exact_mod_cast d.sel.sigma_pos)
    (GeometryParameters.curve_volume d.sel)
    (GeometryParameters.curve_separated_weight_products d.sel)
    (GeometryParameters.curve_coordinate_ratio d.sel)
  obtain ⟨R, hR, _hW, _hV, hpacket⟩ := hA
  have hy := Main.complex_rational_power_centers r hr hne d.sel.K
  have hsurj := hpacket (fun j : Fin d.sel.K => (r : ℂ) ^ j.val)
    (fun j : Fin d.sel.K => fun i => (j.val : ℂ) * ((d.p i.val : ℂ) / (d.sel.q i.val : ℂ)))
    hy.1 hy.2
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (R : ℝ)) atTop atTop :=
    Tendsto.atTop_mul_const (by exact_mod_cast hR) tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hlarge⟩ := (hsurj.and (hlim.eventually (eventually_ge_atTop L))).exists
  refine ⟨(n : ℚ) * (R : ℚ), by simpa using hlarge, ?_⟩
  exact hn

/-- Yu's final comparison (ResearchRestrictedComparison.determinant_bounds_inconsistent). -/
theorem determinant_bounds_inconsistent (nu theta x mean ear ean errn col value : ℝ)
    (hnu : 0 ≤ nu) (hx : 0 ≤ x) (hmean : mean ≤ theta)
    (hgap : ear + ean + errn < nu * (x - theta) - (1 - x))
    (hcol : 1 + ear + ean + errn < col)
    (hlo : -(1 - x) - ear ≤ value)
    (hhi : value ≤ ean + errn + max (-col) (-nu * (x - mean))) : False := by
  rcases le_total (-col) (-nu * (x - mean)) with h | h
  · rw [max_eq_right h] at hhi
    nlinarith only [hhi, hlo, hgap, mul_nonneg hnu (sub_nonneg.mpr hmean)]
  · rw [max_eq_left h] at hhi
    linarith only [hhi, hlo, hcol, hx]

/-- The arithmetic error of `MuBLog.ArithStatement` at analytic data. -/
noncomputable def arithErrorOf (a : Analytic.Data nu) : ℝ :=
  Arithmetic.lcmConstant * a.F0 * a.m / a.v0 +
    Arithmetic.lcmConstant * ∑ i, 1 / MatrixArithmetic.logWeights a.q i + 1 / a.wstar +
    ((a.K - 1 : ℕ) : ℝ) * Real.log ((a.r.den : ℤ) : ℝ) / a.w0

theorem MuData.error_sum_lt_epsilon (hr : 0 < r)
    (d : MuData r b nu Arithmetic.lcmConstant c) :
    arithErrorOf (d.toAnalytic hr) + Analytic.analyticError (d.toAnalytic hr) < d.sel.epsilon := by
  have hK : ((d.sel.K - 1 : ℕ) : ℝ) = (d.sel.K : ℝ) - 1 := by
    rw [Nat.cast_sub d.sel.K_pos, Nat.cast_one]
  have hsum : (∑ i, 1 / MatrixArithmetic.logWeights (d.toAnalytic hr).q i) =
      ∑ i : Fin d.sel.m, 1 / d.sel.w (i.val + 1) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [d.sel.w_log i.val]
    rfl
  have heq : arithErrorOf (d.toAnalytic hr) + Analytic.analyticError (d.toAnalytic hr) =
      nu / d.sel.F0 +
      ((Arithmetic.lcmConstant * d.sel.F0 * (d.sel.m : ℝ) + 2 * Real.log 2) / (d.sel.v0 : ℝ) +
        (Parameters.baseRadius r * (d.sel.K : ℝ) +
          ((d.sel.K : ℝ) - 1) * Parameters.denominatorHeight r) / (d.sel.w0 : ℝ)) +
      (Arithmetic.lcmConstant * (∑ i : Fin d.sel.m, 1 / d.sel.w (i.val + 1)) +
        (1 + Real.log 4 + Real.log (2 * (d.sel.K : ℝ)) + nu +
          Real.log (2 * Parameters.baseRadius r * (d.sel.K : ℝ))) / d.sel.wstar) := by
    unfold arithErrorOf Analytic.analyticError Analytic.translationError
      Analytic.holomorphicError Parameters.denominatorHeight
    rw [hsum]
    dsimp only [MuData.toAnalytic]
    rw [hK, Int.cast_natCast, mul_assoc 2 (Parameters.baseRadius r)]
    ring
  have h1 := d.sel.initial_margin
  have h2 := d.sel.dimension_margin
  have h3 := d.sel.weight_margin
  have h4 := d.sel.epsilon_lt_gap
  have hF := d.sel.F0_pos
  have hw := d.sel.wstar_pos
  have hnuF : nu / d.sel.F0 ≤ (nu + 1) / d.sel.F0 :=
    div_le_div_of_nonneg_right (by linarith) hF.le
  have hθ := d.sel.base.theta_pos
  have hcoef : (1 + Real.log 4 + Real.log (2 * (d.sel.K : ℝ)) + nu +
          Real.log (2 * Parameters.baseRadius r * (d.sel.K : ℝ))) / d.sel.wstar ≤
      Parameters.weightErrorCoefficient (nu + 1) d.sel.base.theta
        (Parameters.baseRadius r) d.sel.K / d.sel.wstar := by
    apply div_le_div_of_nonneg_right _ hw.le
    unfold Parameters.weightErrorCoefficient
    linarith
  rw [heq]
  linarith

/-- Yu's shift: the gap of OAI's parameters at `ν + 1` is Yu's gap at `ν`. -/
theorem MuData.epsilon_lt_gap (d : MuData r b nu Lambda c) :
    d.sel.epsilon < nu * ((d.sel.base.A : ℝ) * (1 - d.sel.base.eta) - d.sel.base.theta) -
        (1 - (d.sel.base.A : ℝ) * (1 - d.sel.base.eta)) := by
  have h := d.sel.epsilon_lt_gap
  linarith

/-- The horizontal size bound `2K ≤ w₀` from the dimension margin. -/
theorem MuData.two_K_le_w0 (d : MuData r b nu Lambda c) (hLambda : 0 < Lambda) :
    (2 : ℝ) * d.sel.K ≤ d.sel.w0 := by
  have h2 := d.sel.dimension_margin
  have he := d.sel.epsilon_le_half
  have hw := d.sel.w0_pos
  have hv := d.sel.v0_pos
  have hR0 := (Parameters.baseRadius_bounds r).1
  have hD := Parameters.denominatorHeight_nonneg r
  have hK1 : (1 : ℝ) ≤ d.sel.K := by exact_mod_cast d.sel.K_pos
  have hfirst : 0 ≤ (Lambda * d.sel.F0 * (d.sel.m : ℝ) + 2 * Real.log 2) / (d.sel.v0 : ℝ) := by
    apply div_nonneg _ hv.le
    have := d.sel.F0_pos
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hsecond : (Parameters.baseRadius r * (d.sel.K : ℝ) +
      ((d.sel.K : ℝ) - 1) * Parameters.denominatorHeight r) / (d.sel.w0 : ℝ) < 1 / 6 := by
    linarith
  rw [div_lt_iff₀ hw] at hsecond
  have : (0 : ℝ) ≤ ((d.sel.K : ℝ) - 1) * Parameters.denominatorHeight r :=
    mul_nonneg (by linarith) hD
  nlinarith

/-- No data exist: the contradiction of the paper. -/
theorem no_muData (arith : MuBLog.ArithStatement) (hr : 0 < r) (hne : r ≠ 1) (hb : 2 ≤ b)
    (hnu : 1 < nu)
    (d : MuData r b nu Arithmetic.lcmConstant Analytic.collisionConstant) : False := by
  classical
  let a := d.toAnalytic hr
  have hx : 0 ≤ (a.A : ℝ) * (1 - a.eta) :=
    (mul_pos d.sel.base.A_pos (sub_pos.mpr d.sel.base.eta_lt_one)).le
  have hEε : arithErrorOf a + Analytic.analyticError a < d.sel.epsilon :=
    d.error_sum_lt_epsilon hr
  have hgap : arithErrorOf a + Analytic.analyticError a <
      nu * ((a.A : ℝ) * (1 - a.eta) - a.theta) - (1 - (a.A : ℝ) * (1 - a.eta)) :=
    hEε.trans d.epsilon_lt_gap
  have hE : arithErrorOf a + Analytic.analyticError a < 1 / 2 :=
    lt_of_lt_of_le hEε d.sel.epsilon_le_half
  have hlim2 : 2 < Analytic.collisionLimit a := d.sel.collision_margin
  have hsum : Tendsto (fun H : ℝ => arithErrorOf a + Analytic.analyticError a +
      Analytic.analyticRemainder a H) atTop
      (𝓝 (arithErrorOf a + Analytic.analyticError a + 0)) :=
    tendsto_const_nhds.add (Analytic.tendsto_analyticRemainder a)
  have hsmall : ∀ᶠ H : ℝ in atTop,
      arithErrorOf a + Analytic.analyticError a + Analytic.analyticRemainder a H <
        nu * ((a.A : ℝ) * (1 - a.eta) - a.theta) - (1 - (a.A : ℝ) * (1 - a.eta)) :=
    hsum.eventually (Iio_mem_nhds (by simpa using hgap))
  have hdiff : Tendsto (fun H : ℝ => Analytic.collisionRate a H -
      (1 + (arithErrorOf a + Analytic.analyticError a) + Analytic.analyticRemainder a H)) atTop
      (𝓝 (Analytic.collisionLimit a - (1 + (arithErrorOf a + Analytic.analyticError a) + 0))) :=
    (Analytic.tendsto_collisionRate a).sub (tendsto_const_nhds.add
      (Analytic.tendsto_analyticRemainder a))
  have hlarge : ∀ᶠ H : ℝ in atTop, 0 < Analytic.collisionRate a H -
      (1 + (arithErrorOf a + Analytic.analyticError a) + Analytic.analyticRemainder a H) :=
    hdiff.eventually (Ioi_mem_nhds (by linarith))
  have hrate : ∀ᶠ H : ℝ in atTop, 1 < Analytic.collisionRate a H :=
    (Analytic.tendsto_collisionRate a).eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (hsmall.and (hlarge.and hrate))
  obtain ⟨H, hLH, hpacket⟩ := cofinal_packets hr hne d (max L (max 1 (d.sel.w0 : ℝ)))
  have hHL : L ≤ (H : ℝ) := (le_max_left _ _).trans hLH
  have hH1 : (1 : ℝ) ≤ H := ((le_max_left _ _).trans (le_max_right _ _)).trans hLH
  have hHw : (d.sel.w0 : ℝ) ≤ H := ((le_max_right _ _).trans (le_max_right _ _)).trans hLH
  have hHr : (0 : ℝ) < H := lt_of_lt_of_le zero_lt_one hH1
  obtain ⟨hsm, hlg, hrt⟩ := hL H hHL
  -- a nonzero minor at degree H
  have hFtheta : 1 ≤ a.F0 * (a.theta : ℝ) := by
    change 1 ≤ d.sel.F0 * (d.sel.base.theta : ℝ)
    have hf := (div_lt_iff₀ d.sel.base.theta_pos).mp d.sel.F0_large
    linarith
  have hT := IrrationalityReview.RationalLogMatrixBridge.truncationOrders_satisfy_packet_weight
    a.q a.q_two_le a.F0 a.v0 a.theta
    a.v0_pos a.theta_pos hFtheta (Analytic.targetWeights a)
    (Analytic.targetWeights_cast a)
  obtain ⟨selection, _hinj, hdet⟩ :=
    IrrationalityReview.RationalLogMatrixBridge.rationalBase_nonzero_centeredSelectedMinor
      a.K a.w0 a.v0 a.theta a.F0 H a.r.num (a.r.den : ℤ)
      a.p a.q a.w0_pos a.q_two_le
      (Analytic.sourceWeights a) (Analytic.targetWeights a)
      (Analytic.targetWeights_pos a) (Analytic.sourceWeights_cast a)
      (Analytic.targetWeights_cast a) hT
      (by simpa only [a, MuData.toAnalytic, Rat.cast_def, Int.cast_natCast] using hpacket)
  have hdet' : (Analytic.actualMinor a (H : ℝ) selection).det ≠ 0 := by
    rw [Analytic.actualMinor_eq_centeredSelectedMinor a (H : ℝ) selection]
    exact hdet
  -- analytic upper bound
  have hu := Analytic.actual_minor_analytic_bound a (by linarith) hHr selection hdet'
  rw [Analytic.actualMinor_eq_centeredSelectedMinor a (H : ℝ) selection] at hu
  have hmean := Analytic.actualMean_bounds a (H : ℝ) hHr
  -- arithmetic lower bound
  have hc1 : Analytic.collisionConstant ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    unfold Analytic.collisionConstant
    linarith
  have h2K : (2 : ℝ) * a.K ≤ a.w0 := d.two_K_le_w0 Arithmetic.lcmConstant_pos
  have hcount := CheapTags.cheap_count_of_collision (K := a.K)
    (M := Analytic.actualRowCount a H) (N := Analytic.lowIndexCount a H) a.w0_pos hHw h2K hc1
    a.eta_pos.le d.sel.base.eta_lt_one.le hrt.le
  let n (i : Fin a.m) : ℕ := (d.q_power i.val).choose
  have hqn (i : Fin a.m) : a.q i = b ^ n i := (d.q_power i.val).choose_spec
  have hB : (0 : ℤ) < (a.r.den : ℤ) := by exact_mod_cast a.r.pos
  have hlo := arith a.r.num (a.r.den : ℤ) a.p b hb n a.q hqn a.q_two_le hB a.w0_pos
    (Nat.zero_lt_of_lt a.K_pos) a.v0_pos a.theta_pos hHr a.F0_pos.le a.A_pos.le a.wstar_pos
    a.wstar_lower hcount selection hdet
  -- comparison
  have hlo' : -(1 - (a.A : ℝ) * (1 - a.eta)) - arithErrorOf a ≤
      Real.log ‖(IrrationalityReview.RationalLogArithmeticAssembly.centeredSelectedMinor
        a.K a.w0 a.v0 a.theta a.F0 (H : ℝ) a.r.num (a.r.den : ℤ) a.p a.q selection).det‖ /
        ((Analytic.actualRowCount a (H : ℝ) : ℝ) * (H : ℝ)) :=
    le_trans (le_of_eq (by unfold arithErrorOf; ring)) hlo
  exact determinant_bounds_inconsistent nu a.theta ((a.A : ℝ) * (1 - a.eta))
    (Analytic.actualMean a H) (arithErrorOf a) (Analytic.analyticError a)
    (Analytic.analyticRemainder a H) (Analytic.collisionRate a H) _
    (by linarith) hx hmean.2 (by linarith) (by linarith) hlo' hu

/-- **Theorem A** (the paper), in Yu's eventual form, from the arithmetic statement. -/
theorem log_power_bound_of_arith (arith : MuBLog.ArithStatement)
    (r : ℚ) (hr : 0 < r) (hne : r ≠ 1) (b : ℕ) (hb : 2 ≤ b) :
    MuBLog.PowerDenominatorLowerBound (Real.log (r : ℝ)) b := by
  intro nu hnu
  by_contra h
  rw [Filter.eventually_atTop] at h
  push Not at h
  have hc : ∀ N : ℕ, ∃ e : ℕ, ∃ p : ℤ, N ≤ e ∧
      |Real.log (r : ℝ) - (p : ℝ) / (b ^ e : ℕ)| ≤ ((b ^ e : ℕ) : ℝ) ^ (-nu) := by
    intro N
    obtain ⟨e, he, p, hp⟩ := h N
    exact ⟨e, p, he, hp⟩
  obtain ⟨d⟩ := exists_muData r b nu Arithmetic.lcmConstant Analytic.collisionConstant hnu
    Arithmetic.lcmConstant_pos Analytic.collisionConstant_pos (badPowers_of_cofinal hb hc)
  exact no_muData arith hr hne hb hnu d

end MuBLog.Param
