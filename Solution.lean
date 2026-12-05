/-
SOLUTION ASSEMBLY FILE — proves `Sl2F23Galois.sl2_f23_isRealizable` matching `Challenge.lean`
verbatim from the machine-checked reduction (`Sl2F23Galois/EmbeddingReduction.lean`) and the
explicit open targets in `Targets.lean`.

STATUS: OPEN (currently depends on `sorryAx` solely through the 10 open leaf targets in
`Targets.lean`).

This file exists from Day 1 so that `lake comparator --config comparator.json` continuously
verifies **exact statement and definition alignment** between `Challenge.lean` and our reduction
pipeline, while honestly rejecting `check_axioms` (`sorryAx`) until every open leaf target in
`Targets.lean` is discharged without `sorry`.
-/
import Targets

set_option autoImplicit false

namespace Sl2F23Galois

/-- **SL₂(𝔽₂₃) over ℚ** (assembled without new `sorry` from `Sl2F23Galois/EmbeddingReduction.lean`
and the open leaf targets in `Targets.lean`). -/
theorem sl2_f23_isRealizable :
    IsRealizable ℚ (Matrix.SpecialLinearGroup (Fin 2) (ZMod 23)) :=
  Targets.sl2_f23_isRealizable_from_targets

end Sl2F23Galois
