module
public import VectorDivergenceCutoffEnergy
public import HalfspaceTraceTailEnergy

/-! True trace-admissible boundary tail energy for a full vector L2 load.
The actual H1 state may have nonzero trace; the displayed trace upper bound
constructs the genuine squared-cutoff H10 hard-tail test. Exact weak rows
identify the real coefficient form on the tail, and the literal all-H10
vector divergence equation supplies its one-test identity. The actual
Hilbert tuple bound retains every load component with 8/12/2 constants.
No unknown continuity, whole-state H10, load derivative/infinity estimate,
energy premise or bounded halfspace atlas is assumed. The actual curved
coefficient/load rows must be constructed separately from the source PDE.
Reuse: attributed actual trace/ACL/cutoff and positive-matrix mathematics
through the checked imports. New assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev Topology Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

 theorem halfspace_trace_upper_vector_divergence_energy {m : ℕ}
    (B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    {α : ℝ} (hB : AEUniformlyElliptic B α) (hSym : AESymmetricCoefficient B)
    (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (hEq : ∀ v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      interiorVariableCoeffForm (multiplicationCoefficientOperator B) U v = -(∑ j,⟪F j,derivCoordCLM j v⟫))
    (k : ℝ) (hk : 0 ≤ k)
    (htrace : ∀ᵐ y : EuclideanSpace ℝ (Fin m),trace m U y ≤ k)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) :
    let T := halfspaceUpperTailState k hk U
    let c : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop η
    let X := fun i : Fin (m+1) => c • wkpCoordinateCLM (singleDerivIndex (m+1) i) T
    let Y := fun i : Fin (m+1) => partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i • wkpBaseCoordinateCLM T
    α^2*∑ i,‖X i‖^2 ≤ 8*α*WeightedCalderon.CriticalRegularity.nativeMatrixBilinear B Y Y+
      12*(∑ j,‖(c • F j : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))‖^2)+2*α^2*(∑ j,‖Y j‖^2) := by
  let T := halfspaceUpperTailState k hk U
  let v := halfspaceTraceUpperCutoffTest η k hk U htrace
  have heq : interiorVariableCoeffForm (multiplicationCoefficientOperator B) T v = -(∑ j,⟪F j,derivCoordCLM j v⟫) :=
    (halfspace_trace_upper_cutoff_form_eq B U k hk htrace η).symm.trans (hEq v)
  exact atlasFree_cutoff_vector_divergence_energy B hB hSym F T η v rfl heq

end WeightedCalderon.Extension
