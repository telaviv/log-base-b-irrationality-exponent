# What you have to trust

1. **The Lean kernel and Mathlib** (`d13f23b7`), with the axioms `propext`, `Classical.choice`, `Quot.sound`
   (`Axioms.lean`). No `sorry`, `admit`, `axiom` or `native_decide` occurs in `MuBLog/` or `vendor/`.
2. **The statements** in `MuBLog/Statements.lean`. They use only Mathlib definitions plus three short local ones
   (`baseExponent`, `digit`, `greatestPrimeFactor`), all in that file. `digit` is certified by `MuBLog.digit_bounds`
   and `MuBLog.hasSum_digits`. An independent fidelity referee compared the statements with the accompanying paper
   (`FIDELITY_REFEREE.md`: PASS, two minor remarks, both applied; the revised wording was not re-refereed).

You do **not** have to trust:

* the vendored library `vendor/rational_log/` or the code ported from Yu's repository (both AI-written and not
  reviewed by humans): every theorem used from them is re-checked by the kernel in this build, and none of their
  statements enters ours as a hypothesis;
* the accompanying paper, the Liu–Jiang–Zhang interpolation theorem, Yu's paper or OpenAI's paper: the Lean proof
  replaces them. In particular the interpolation theorem is proved in `vendor/rational_log/`, not assumed;
* the internal interfaces `MuBLog/Interface.lean` and `MuBLog/ArithInterface.lean`: they are proved
  (`MuBLog.Arith.arith`, `MuBLog.Param.log_power_bound_of_arith`), not assumed.

Not done: a replay in an independent checker (nanoda, lean4checker, Comparator), and human review of the statements.
