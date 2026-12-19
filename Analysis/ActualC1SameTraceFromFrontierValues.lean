module
public import ActualC1BoundaryDatumReadout
/-! Literal frontier equality of genuine C1 scalars implies the ORIGINAL
full simultaneous W1p zero-trace relation for every p>1. The actual
finite-exponent fractional trace and its genuine smooth-density kernel
are reused. No smoothness beyond C1 or boundary certificate is assumed.
Codex AI; actual C1 boundary data by boundary_regularity reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open Set
open scoped ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_C1_sameTrace_of_eqOn_frontier
    {m : ℕ} (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (F H : Space (m+1) → ℝ) (hF : ContDiff ℝ 1 F) (hH : ContDiff ℝ 1 H)
    (hEq : EqOn F H (frontier (D.carrier : Set (Space (m+1))))) :
    SameTrace D.carrier p F H (gradient F) (gradient H) := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  apply (geometricTrace_eq_iff_sameTrace D
    (actual_global_C1_memW1p D p F hF) (actual_global_C1_memW1p D p H hH)).mp
  calc
    geometricTrace D (actual_global_C1_memW1p D p F hF)=
      boundaryValue D (actualC1BoundaryDatum D hp F hF) :=
        geometricTrace_actualC1BoundaryDatum D hp F hF
    _=boundaryValue D (actualC1BoundaryDatum D hp H hH) :=
      congrArg (boundaryValue D) (actual_C1_boundary_datum_eq_of_boundary_values
        D hp F H hF hH hEq)
    _=geometricTrace D (actual_global_C1_memW1p D p H hH) :=
      (geometricTrace_actualC1BoundaryDatum D hp H hH).symm

end WeightedCalderon.WeakProblem
end
