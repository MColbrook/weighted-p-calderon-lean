module
public import MatrixCollarAllOrders
public import SupportedL2SourceSpace
public import PDE.Analysis.Normed.Operator.InjectiveLift
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
public import PDE.Spaces.Sobolev.GraphSpace.Topology.Completeness

/-! True bounded all-order boundary readouts of the actual smooth SPD
matrix Dirichlet inverse on separated measurable source sets. Sources
may approach the physical boundary. Actual homogeneous collar regularity
proves membership; injective Banach lifting derives one bounded operator
before all sources. The raw endpoint constructs its positive ellipticity
floor from the genuine smooth SPD tensor on the compact domain closure.
No off-source norm, inverse regularity or kernel certificate is supplied.
New proof assembly: Codex AI; imported variational/regularity/closed-graph
proofs retain PDEAtlas Apache-2.0 and prior AI attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ENNReal Sobolev InnerProductSpace Distributions Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

 theorem smoothMatrix_source_offsource_sobolev_operator
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G) {α : ℝ}
    (hA : AEUniformlyElliptic (fun i j => wkpBaseCoordinateCLM (globalSmoothTensorGraph D G hG 1 i j)) α)
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (S : Set (Space (m+1))) (hS : MeasurableSet S) (hSV : Disjoint S V)
    (q : ℕ) (ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hρ : tsupport ρ.toFun ⊆ V) :
    let T := matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
      (fun i j => wkpBaseCoordinateCLM (globalSmoothTensorGraph D G hG 1 i j)) hA
    ∃ L : SourceBanach.supportedL2Subspace
        (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) S →L[ℝ]
        W^{q,2}((D.carrier : Set (Space (m+1)))),
      (∀ F,wkpBaseCoordinateCLM (L F) = baseCoordCLM (cutoffH10 D.carrier.isOpen ρ (T F.val))) ∧
      ∃ B : ℝ,0 < B ∧ ∀ F,‖L F‖ ≤ B*‖F‖ := by
  let T := matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
    (fun i j => wkpBaseCoordinateCLM (globalSmoothTensorGraph D G hG 1 i j)) hA
  let B0 : SourceBanach.supportedL2Subspace
      (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) S →L[ℝ]
      DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) :=
    (baseCoordCLM.comp (cutoffH10 D.carrier.isOpen ρ)).comp
      (T.comp (SourceBanach.supportedL2Subspace
        (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) S).subtypeL)
  obtain ⟨L,hL⟩ := ContinuousLinearMap.exists_lift_of_injective
    (wkpBaseCoordinateCLM (m := q) (p := 2) (Ω := (D.carrier : Set (Space (m+1))))) B0
    (wkpBaseCoordinateCLM_injective D.carrier.isOpen) (fun F => by
      have hs := SourceBanach.supportedL2Subspace_support
        (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) hS F
      have hf : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
          x ∈ V → F.val x = 0 := by
        filter_upwards [hs] with x hx hxV
        exact hx (fun hxS => Set.disjoint_left.mp hSV hxS hxV)
      exact smoothMatrix_source_collar_all_orders D G hG hA V hV F.val hf q ρ hρ)
  refine ⟨L,?_,‖L‖+1,by positivity,?_⟩
  · intro F
    exact DFunLike.congr_fun hL F
  · intro F
    exact (L.le_opNorm F).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)) (norm_nonneg F))

 theorem exists_actual_smoothMatrix_boundary_offsource_regularizers
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G) :
    ∃ (α : ℝ) (hA : AEUniformlyElliptic
      (fun i j => wkpBaseCoordinateCLM (globalSmoothTensorGraph D G hG 1 i j)) α),
      ∀ (V : Set (Space (m+1))) (hV : IsOpen V)
        (S : Set (Space (m+1))),MeasurableSet S → Disjoint S V →
        ∀ (q : ℕ) (ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hρ : tsupport ρ.toFun ⊆ V),
        let T := matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
          (fun i j => wkpBaseCoordinateCLM (globalSmoothTensorGraph D G hG 1 i j)) hA
        ∃ L : SourceBanach.supportedL2Subspace
            (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) S →L[ℝ]
            W^{q,2}((D.carrier : Set (Space (m+1)))),
          (∀ F,wkpBaseCoordinateCLM (L F) = baseCoordCLM (cutoffH10 D.carrier.isOpen ρ (T F.val))) ∧
          ∃ B : ℝ,0 < B ∧ ∀ F,‖L F‖ ≤ B*‖F‖ := by
  obtain ⟨α,hA⟩ := globalSmoothTensorGraph_exists_uniformlyElliptic D G hG 1
  refine ⟨α,hA,?_⟩
  intro V hV S hS hSV q ρ hρ
  exact smoothMatrix_source_offsource_sobolev_operator D G hG hA V hV S hS hSV q ρ hρ

end WeightedCalderon.GreenSource
