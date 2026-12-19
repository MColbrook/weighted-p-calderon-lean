module
public import MatrixBoundaryEnergy
public import WeightedBoundaryBulkEnergy
public import WeightedBoundarySourceProjection

/-! Literal physical boundary-form resolvent identity on the common
smooth SPD collar. The true weighted projection/load identity, actual
smooth-SPD Dirichlet state and actual native energy identity cancel the
lift energy. The remaining full-domain load integral is proved
integrable. No inverse-difference, DN smoothing or source cancellation
identity is assumed. The local observation is a genuine bounded H1
map with its true compact-test restriction identity; raw source data
construct it in the downstream specialization.
New proof assembly: Codex AI. Attributed real
canonical source adjoint, tensor forms and native inverse reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (C N : ℝ) (hp : 2 < p) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier,0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier,γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (haBound : ∀ᵐ x ∂domainMeasure D.carrier,‖a x‖≤N)
variable (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
variable {α : ℝ} (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
variable (V : Set (Space (m+1))) (hV : IsOpen V)
variable (hGmatch : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V,∀ i j : Fin (m+1),
  G x i j=fluxDerivative p (γ x) (a x) (EuclideanSpace.single j (1 : ℝ)) i)
variable (I : (WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  C hp hC γ a hγm hγnonneg hγC ha).toSubmodule →L[ℝ] H¹(V))
variable (hi : ∀ ψ : SmoothTest D.carrier,I (testEmbedding D C hp hC γ a hγm hγnonneg hγC ha ψ)=
  testRestriction D V hV ψ)
local notation "T" => windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha V I
local notation "F" => matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG
local notation "S" => matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
  (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA

 include hV hGmatch hi in
 theorem actual_physical_boundary_DN_resolvent_identity
    (φ ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hφ : tsupport φ.toFun ⊆ V) (hψ : tsupport ψ.toFun ⊆ V) :
    Integrable (fun x => F φ x*(wkpBaseCoordinateCLM (I (T (F ψ))) x-baseCoordCLM (S (F ψ)) x))
      (domainMeasure D.carrier) ∧
    superquadraticPhysicalBoundaryForm D hp C N hC hN γ a hγm hγnonneg hγC ha haBound
      (physicalFractionalTraceTwo D (compactBoundaryLift D φ))
      (physicalFractionalTraceTwo D (compactBoundaryLift D ψ))-
      nativeH1MatrixEnergy (w1MatrixBase (globalSmoothTensorGraph D G hG 1))
        (matrixBoundaryDirichletState D G hG hA φ)
        (matrixBoundaryDirichletState D G hG hA ψ)=
      -(∫ x,F φ x*(wkpBaseCoordinateCLM (I (T (F ψ))) x-baseCoordCLM (S (F ψ)) x)
        ∂domainMeasure D.carrier) := by
  let E : H¹((D.carrier : Set (Space (m+1)))) →L[ℝ]
      Lp (Space (m+1)) 2 (volume.restrict (D.carrier : Set (Space (m+1)))) :=
    boundedH1WeightedGradient D C N hp hC hN γ a hγm hγnonneg hγC ha haBound
  have hQ := actual_physical_boundary_form_eq_lift_minus_source D C N hp hC hN γ a
    hγm hγnonneg hγC ha haBound G hG V hV hGmatch I hi φ ψ hφ hψ
  change superquadraticPhysicalBoundaryForm D hp C N hC hN γ a hγm hγnonneg hγC ha haBound
      (physicalFractionalTraceTwo D (compactBoundaryLift D φ))
      (physicalFractionalTraceTwo D (compactBoundaryLift D ψ))=
      ⟪E (compactBoundaryLift D φ),E (compactBoundaryLift D ψ)⟫_ℝ-⟪T (F φ),T (F ψ)⟫_ℝ at hQ
  have hB : ⟪E (compactBoundaryLift D φ),E (compactBoundaryLift D ψ)⟫_ℝ=
      nativeH1MatrixEnergy (w1MatrixBase (globalSmoothTensorGraph D G hG 1))
        (compactBoundaryLift D φ) (compactBoundaryLift D ψ) := by
    exact compactBoundaryLift_weighted_energy_eq_matrix D C N hp hC hN γ a
      hγm hγnonneg hγC ha haBound G hG V hGmatch φ hφ (compactBoundaryLift D ψ)
  have hGenergy := matrixBoundaryDirichletState_energy D G hG hA φ ψ
  have hT := window_source_equation_global D C hp hC γ a hγm hγnonneg hγC ha V hV I
    (F φ) (matrixBoundaryForcingLp_supported D G hG φ V hφ) (T (F ψ))
  have hSi : Integrable (fun x => F φ x*baseCoordCLM (S (F ψ)) x)
      (domainMeasure D.carrier) := by
    exact (L2.integrable_inner (𝕜 := ℝ) (F φ) (baseCoordCLM (S (F ψ)))).congr
      (Filter.Eventually.of_forall (fun x => by simp only [Real.inner_apply]))
  have hSinner : ⟪F φ,baseCoordCLM (S (F ψ))⟫_ℝ=
      ∫ x,F φ x*baseCoordCLM (S (F ψ)) x ∂domainMeasure D.carrier := by
    rw [L2.inner_def]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by simp only [Real.inner_apply])
  refine ⟨(hT.1.sub hSi).congr ?_,?_⟩
  · exact Filter.Eventually.of_forall (fun x => by
      change F φ x*wkpBaseCoordinateCLM (I (T (F ψ))) x-
        F φ x*baseCoordCLM (S (F ψ)) x=F φ x*
          (wkpBaseCoordinateCLM (I (T (F ψ))) x-baseCoordCLM (S (F ψ)) x)
      ring)
  · have hsub : (∫ x,F φ x*(wkpBaseCoordinateCLM (I (T (F ψ))) x-baseCoordCLM (S (F ψ)) x)
        ∂domainMeasure D.carrier)=
        (∫ x,F φ x*wkpBaseCoordinateCLM (I (T (F ψ))) x ∂domainMeasure D.carrier)-
        ∫ x,F φ x*baseCoordCLM (S (F ψ)) x ∂domainMeasure D.carrier := by
      simp only [mul_sub]
      exact integral_sub hT.1 hSi
    rw [hQ,hB,hGenergy,hT.2,hSinner,hsub]
    ring

end WeightedCalderon.SuperquadraticSource
