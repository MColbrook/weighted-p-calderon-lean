module
public import HalfspaceActiveMatrixEnergy
public import AdmissibleCutoffSupport

/-! True one-test active-matrix energy inside a measurable chart window.
The matrix is retained only on E intersect the genuine upper set, and is
alpha I elsewhere. Actual cutoff support and the hard-tail weak rows
prove the test vanishes off that intersection. Only the literal tested
original equation is used: no all-test halfspace PDE outside the chart
core and no desired energy conclusion is assumed. The coefficient bounds
need only hold on the actual attained window. Source Piola testing remains
a separately derived input to the eventual physical specialization.
Reuse: attributed actual native support, indicator matrix, trace/tail and
finite-Hilbert energy proofs in the imports. New assembly: Codex AI.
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

 def halfspaceWindowMatrix {m : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin (m+1)))) (hE : MeasurableSet E)
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : ℝ)
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1))) (κ : ℝ) :
    Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) :=
  indicatorMatrix (E ∩ {x | k < wkpBaseCoordinateCLM U x})
    (hE.inter (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable)) A κ

 theorem halfspaceWindowMatrix_norm_le {m : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin (m+1)))) (hE : MeasurableSet E)
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : ℝ)
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (κ Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hA : ∀ i j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ E → k < wkpBaseCoordinateCLM U x → ‖A i j x‖ ≤ Λ) :
    ∀ i j,‖halfspaceWindowMatrix E hE U k A κ i j‖ ≤ max Λ |κ| := by
  apply indicatorMatrix_norm_le _ _ A κ Λ hΛ
  intro i j
  filter_upwards [hA i j] with x hx hs
  exact hx hs.1 hs.2

 theorem halfspace_window_test_rows_zero_off {m : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin (m+1))))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : ℝ) (hk : 0 ≤ k)
    (htrace : ∀ᵐ y : EuclideanSpace ℝ (Fin m),trace m U y ≤ k)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hηE : tsupport η.toFun ⊆ E) (i : Fin (m+1)) :
    ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∉ E ∩ {x | k < wkpBaseCoordinateCLM U x} →
        derivCoordCLM i (halfspaceTraceUpperCutoffTest η k hk U htrace) x = 0 := by
  let T := halfspaceUpperTailState k hk U
  let v := halfspaceTraceUpperCutoffTest η k hk U htrace
  filter_upwards [native_admissible_cutoff_derivative_zero_off (squaredCutoff η) T v rfl i,
    halfspace_upper_test_derivative_zero_off U k hk (squaredCutoff η) v rfl i] with x hs hl hn
  by_cases he : x ∈ E
  · exact hl (fun hc => hn ⟨he,hc⟩)
  · exact hs (fun ht => he (hηE (tsupport_squaredCutoff_subset η ht)))

 theorem halfspace_window_matrix_vector_energy_of_test {m : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin (m+1)))) (hE : MeasurableSet E)
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (k : ℝ) (hk : 0 ≤ k)
    (htrace : ∀ᵐ y : EuclideanSpace ℝ (Fin m),trace m U y ≤ k)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) (hηE : tsupport η.toFun ⊆ E)
    (hEq : interiorVariableCoeffForm (multiplicationCoefficientOperator A) U
      (halfspaceTraceUpperCutoffTest η k hk U htrace) =
        -(∑ j,⟪F j,derivCoordCLM j (halfspaceTraceUpperCutoffTest η k hk U htrace)⟫))
    (α : ℝ) (hα : 0 < α)
    (hSym : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ E → k < wkpBaseCoordinateCLM U x → ∀ i j,A i j x = A j i x)
    (hEll : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ E → k < wkpBaseCoordinateCLM U x → ∀ ξ : Fin (m+1) → ℝ,
        α*(∑ i,ξ i*ξ i) ≤ ∑ i,∑ j,A i j x*ξ j*ξ i) :
    let T := halfspaceUpperTailState k hk U
    let B := halfspaceWindowMatrix E hE U k A α
    let c : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop η
    let X := fun i : Fin (m+1) => c • wkpCoordinateCLM (singleDerivIndex (m+1) i) T
    let Y := fun i : Fin (m+1) => partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i • wkpBaseCoordinateCLM T
    α^2*∑ i,‖X i‖^2 ≤ 8*α*WeightedCalderon.CriticalRegularity.nativeMatrixBilinear B Y Y+
      12*(∑ j,‖(c • halfspaceSuperlevelLoad k U (F j) :
        DerivLp (m+1) 2 (HalfSpace.upper (m+1)))‖^2)+2*α^2*(∑ j,‖Y j‖^2) := by
  let S := E ∩ {x | k < wkpBaseCoordinateCLM U x}
  have hS : MeasurableSet S := hE.inter
    (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable)
  let B := indicatorMatrix S hS A α
  let T := halfspaceUpperTailState k hk U
  let v := halfspaceTraceUpperCutoffTest η k hk U htrace
  have hB : AEUniformlyElliptic B α := by
    apply indicatorMatrix_elliptic S hS A α α hα le_rfl
    filter_upwards [hEll] with x hx hs
    exact hx hs.1 hs.2
  have hBs : AESymmetricCoefficient B := by
    apply indicatorMatrix_symmetric S hS A α
    filter_upwards [hSym] with x hx hs
    exact hx hs.1 hs.2
  have hz (i : Fin (m+1)) : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∉ S → derivCoordCLM i v x = 0 := halfspace_window_test_rows_zero_off E U k hk htrace η hηE i
  have heq : interiorVariableCoeffForm (multiplicationCoefficientOperator B) T v =
      -(∑ j,⟪F j,derivCoordCLM j v⟫) :=
    (halfspace_trace_upper_cutoff_form_eq B U k hk htrace η).symm.trans
      ((interior_form_eq_indicatorMatrix_of_test_rows_zero_off S hS A α U v hz).trans hEq)
  have hp : (∑ j,⟪F j,derivCoordCLM j v⟫) =
      ∑ j,⟪halfspaceSuperlevelLoad k U (F j),derivCoordCLM j v⟫ := by
    apply Finset.sum_congr rfl
    intro j _
    exact halfspace_upper_test_inner_superlevel U k hk (F j) (squaredCutoff η) v rfl j
  have htest := heq.trans (congrArg (fun t : ℝ => -t) hp)
  exact atlasFree_cutoff_vector_divergence_energy B hB hBs
    (fun j => halfspaceSuperlevelLoad k U (F j)) T η v rfl htest

end WeightedCalderon.Extension
