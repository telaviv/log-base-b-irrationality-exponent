import MuBLog.Arith.Main
import MuBLog.Param.Main
import MuBLog.Cor.Main

/-!
# Final assembly

Theorem A (the paper) in the eventual form, from the common-base arithmetic bound
(`MuBLog.Arith.arith`) and the parameter/interpolation/analytic assembly
(`MuBLog.Param.log_power_bound_of_arith`); then Theorems A–D in the frozen forms of
`MuBLog/Statements.lean` (`MuBLog.Cor.all_of_powerBound`).
-/

namespace MuBLog

theorem log_power_bound (r : ℚ) (hr : 0 < r) (hne : r ≠ 1) (b : ℕ) (hb : 2 ≤ b) :
    PowerDenominatorLowerBound (Real.log (r : ℝ)) b :=
  Param.log_power_bound_of_arith Arith.arith r hr hne b hb

theorem theoremA : StatementA := (Cor.all_of_powerBound log_power_bound).1

theorem theoremA_exponent : StatementA_exponent := (Cor.all_of_powerBound log_power_bound).2.1

theorem theoremB : StatementB := (Cor.all_of_powerBound log_power_bound).2.2.1

theorem theoremB_irrational : StatementB_irrational :=
  (Cor.all_of_powerBound log_power_bound).2.2.2.1

theorem theoremB_exponent : StatementB_exponent :=
  (Cor.all_of_powerBound log_power_bound).2.2.2.2.1

theorem theoremB_linear : StatementB_linear :=
  (Cor.all_of_powerBound log_power_bound).2.2.2.2.2.1

theorem corollaryC : StatementC := (Cor.all_of_powerBound log_power_bound).2.2.2.2.2.2.1

theorem corollaryC_convergents : StatementC_convergents :=
  (Cor.all_of_powerBound log_power_bound).2.2.2.2.2.2.2.1

theorem corollaryD_runs : StatementD_runs :=
  (Cor.all_of_powerBound log_power_bound).2.2.2.2.2.2.2.2.1

theorem corollaryD_changes : StatementD_changes :=
  (Cor.all_of_powerBound log_power_bound).2.2.2.2.2.2.2.2.2.1

theorem corollaryD_other : StatementD_other :=
  (Cor.all_of_powerBound log_power_bound).2.2.2.2.2.2.2.2.2.2.1

theorem corollaryD_binary : StatementD_binary :=
  (Cor.all_of_powerBound log_power_bound).2.2.2.2.2.2.2.2.2.2.2.1

theorem theoremB_linear_reduction : StatementB_linear_reduction :=
  (Cor.all_of_powerBound log_power_bound).2.2.2.2.2.2.2.2.2.2.2.2

/-- Everything at once. -/
theorem main : StatementA ∧ StatementA_exponent ∧ StatementB ∧ StatementB_irrational ∧
    StatementB_exponent ∧ StatementB_linear ∧ StatementC ∧ StatementC_convergents ∧
    StatementD_runs ∧ StatementD_changes ∧ StatementD_other ∧ StatementD_binary ∧
    StatementB_linear_reduction :=
  Cor.all_of_powerBound log_power_bound

end MuBLog
