module
public import NativeH1MatrixEnergy

/-! Exact resolvent energy identity for the constructed smooth-SPD
Dirichlet state with genuine physical boundary trace. The source
correction is the actual unshifted variational inverse. Symmetry and
both load pairings are derived from that inverse and the true matrix
weak equations; no boundary DN or resolvent identity is assumed.
New proof assembly: Codex AI. Attributed real
native forms, Lax-Milgram inverse and smooth boundary lift reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

 theorem matrixBoundaryDirichletState_energy
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G) {α : ℝ}
    (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (φ ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) :
    nativeH1MatrixEnergy (w1MatrixBase (globalSmoothTensorGraph D G hG 1))
      (matrixBoundaryDirichletState D G hG hA φ)
      (matrixBoundaryDirichletState D G hG hA ψ)=
    nativeH1MatrixEnergy (w1MatrixBase (globalSmoothTensorGraph D G hG 1))
      (compactBoundaryLift D φ) (compactBoundaryLift D ψ)-
      ⟪matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG φ,
        baseCoordCLM (matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
          (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
          (matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG ψ))⟫_ℝ := by
  let A := w1MatrixBase (globalSmoothTensorGraph D G hG 1)
  let F := matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG
  let S := matrixDirichletSource (Nat.zero_lt_succ m) D.bounded A hA
  let U := compactBoundaryLift D
  let u := matrixBoundaryDirichletState D G hG hA
  have hsym : AESymmetricCoefficient A := smoothTensor_native_matrix_symmetric D G hG
  have hz : nativeH1MatrixEnergy A (u φ) (S (F ψ)).val=0 :=
    (nativeH1MatrixEnergy_H10_right A (u φ) (S (F ψ))).trans
      (matrixBoundaryDirichletState_weak D G hG hA φ (S (F ψ)))
  have hload : nativeH1MatrixEnergy A (U ψ) (S (F φ)).val=
      loadFunctional (F ψ) (S (F φ)) :=
    (nativeH1MatrixEnergy_H10_right A (U ψ) (S (F φ))).trans
      (native_matrix_boundary_lift_weak D G hG ψ (S (F φ)))
  have hloads : loadFunctional (F ψ) (S (F φ))=
      ⟪F φ,baseCoordCLM (S (F ψ))⟫_ℝ := by
    rw [loadFunctional_apply]
    exact (real_inner_comm _ _).trans (matrixDirichletSource_value_symmetry (Nat.zero_lt_succ m) D.bounded A hA hsym (F φ) (F ψ))
  have hcross : nativeH1MatrixEnergy A (u φ) (U ψ)=
      nativeH1MatrixEnergy A (U φ) (U ψ)-⟪F φ,baseCoordCLM (S (F ψ))⟫_ℝ := by
    calc
      _ = nativeH1MatrixEnergy A (U ψ) (u φ) := nativeH1MatrixEnergy_symmetric A hsym _ _
      _ = nativeH1MatrixEnergy A (U ψ) (U φ)-nativeH1MatrixEnergy A (U ψ) (S (F φ)).val := by
        change nativeH1MatrixEnergy A (U ψ) (U φ-(S (F φ)).val)=_
        exact nativeH1MatrixEnergy_sub_right A _ _ _
      _ = _ := by rw [hload,hloads,nativeH1MatrixEnergy_symmetric A hsym (U ψ) (U φ)]
  change nativeH1MatrixEnergy A (u φ) (U ψ-(S (F ψ)).val)=_
  rw [nativeH1MatrixEnergy_sub_right,hz,sub_zero]
  exact hcross

end WeightedCalderon.GreenSource
