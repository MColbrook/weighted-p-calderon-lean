module
public import SuperlevelCoefficientLocalization

/-! True active-set matrix energy for boundary hard-tail tests.
The original all-H10 equation is retained. The matrix is replaced only off
the actual superlevel, where every derivative of the real test vanishes.
Thus coefficient ellipticity/symmetry and uniform caps are needed only on
that attained active set. No modified all-test PDE, gradient continuity or
cap-independent bound is supplied as a certificate.
Reuse: attributed actual indicator-matrix, trace/tail and finite-Hilbert
energy mathematics through the checked imports. New assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev Topology Distributions Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000

 def halfspaceActiveMatrix {m : ℕ}
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : ℝ)
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1))) (κ : ℝ) :
    Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) :=
  indicatorMatrix {x | k < wkpBaseCoordinateCLM U x}
    (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable) A κ

 theorem halfspaceActiveMatrix_norm_le {m : ℕ}
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : ℝ)
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (κ Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hA : ∀ i j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      k < wkpBaseCoordinateCLM U x → ‖A i j x‖ ≤ Λ) :
    ∀ i j,‖halfspaceActiveMatrix U k A κ i j‖ ≤ max Λ |κ| :=
  indicatorMatrix_norm_le _ _ A κ Λ hΛ hA

 theorem halfspace_active_matrix_vector_energy {m : ℕ}
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (hEq : ∀ v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) U v = -(∑ j,⟪F j,derivCoordCLM j v⟫))
    (k : ℝ) (hk : 0 ≤ k)
    (htrace : ∀ᵐ y : EuclideanSpace ℝ (Fin m),trace m U y ≤ k)
    (α : ℝ) (hα : 0 < α)
    (hSym : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      k < wkpBaseCoordinateCLM U x → ∀ i j,A i j x = A j i x)
    (hEll : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      k < wkpBaseCoordinateCLM U x → ∀ ξ : Fin (m+1) → ℝ,
        α*(∑ i,ξ i*ξ i) ≤ ∑ i,∑ j,A i j x*ξ j*ξ i)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) :
    let T := halfspaceUpperTailState k hk U
    let B := halfspaceActiveMatrix U k A α
    let c : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop η
    let X := fun i : Fin (m+1) => c • wkpCoordinateCLM (singleDerivIndex (m+1) i) T
    let Y := fun i : Fin (m+1) => partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i • wkpBaseCoordinateCLM T
    α^2*∑ i,‖X i‖^2 ≤ 8*α*WeightedCalderon.CriticalRegularity.nativeMatrixBilinear B Y Y+
      12*(∑ j,‖(c • halfspaceSuperlevelLoad k U (F j) :
        DerivLp (m+1) 2 (HalfSpace.upper (m+1)))‖^2)+2*α^2*(∑ j,‖Y j‖^2) := by
  let E := {x | k < wkpBaseCoordinateCLM U x}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable
  let B := indicatorMatrix E hE A α
  let T := halfspaceUpperTailState k hk U
  let v := halfspaceTraceUpperCutoffTest η k hk U htrace
  have hB : AEUniformlyElliptic B α :=
    indicatorMatrix_elliptic E hE A α α hα le_rfl hEll
  have hBs : AESymmetricCoefficient B := indicatorMatrix_symmetric E hE A α hSym
  have hz (i : Fin (m+1)) : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∉ E → derivCoordCLM i v x = 0 :=
    halfspace_upper_test_derivative_zero_off U k hk (squaredCutoff η) v rfl i
  have heq : interiorVariableCoeffForm (multiplicationCoefficientOperator B) T v =
      -(∑ j,⟪F j,derivCoordCLM j v⟫) :=
    (halfspace_trace_upper_cutoff_form_eq B U k hk htrace η).symm.trans
      ((interior_form_eq_indicatorMatrix_of_test_rows_zero_off E hE A α U v hz).trans (hEq v))
  have hp : (∑ j,⟪F j,derivCoordCLM j v⟫) =
      ∑ j,⟪halfspaceSuperlevelLoad k U (F j),derivCoordCLM j v⟫ := by
    apply Finset.sum_congr rfl
    intro j _
    exact halfspace_upper_test_inner_superlevel U k hk (F j) (squaredCutoff η) v rfl j
  have htest := heq.trans (congrArg (fun t : ℝ => -t) hp)
  exact atlasFree_cutoff_vector_divergence_energy B hB hBs
    (fun j => halfspaceSuperlevelLoad k U (F j)) T η v rfl htest

end WeightedCalderon.Extension
