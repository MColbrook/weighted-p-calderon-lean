module
public import ActualSmoothDomainInteriorScalarHessianPatches
public import ActualPhysicalBoundaryScalarHessianPatch
public import ActualClosedHessianFromLocalClassicalFields
public import ActualSmoothDomainScalarGradientPrescribedExponent
public import ActualSharpFlatAdmissibleExponent
public import ActualSmoothDomainGlobalSPDModel
import Mathlib.Tactic
/-! The ORIGINAL smooth-domain scalar Dirichlet equation constructs one
closed-domain gradient and ENTIRE Hessian with the SAME prescribed exponent.
All global smooth coefficient models, true H2 graphs, boundary scalar Piola
laws, undifferentiated H1 commutators, interior/boundary readings and finite
partition assembly are constructed. Classical derivatives are those of the
SAME weak gradient, not an independently integrated field. No source
derivative, ambient C2 extension, gradient/Hessian/PDE/trace certificate.
Codex AI; attributed pinned H2/native calculus, Root sharp tangent/readout
proofs and Physical genuine chart/global first-gradient proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal Sobolev InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_smooth_domain_scalar_closed_hessian_prescribed_exponent
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (O : Set (Space (m+1))) (hO : IsOpen O)
    (hClosed : closure (D.carrier : Set (Space (m+1)))⊆O)
    (a : CalderonN.MetricField (m+1)) (ha : CalderonN.SmoothMetric O a)
    (B : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    (hB : ∀ i j,(B i j : Space (m+1)→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => a x i j)
    (U : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))))
    (f0 : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (f : Space (m+1)→ℝ)
    (hf0 : (f0 : Space (m+1)→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f)
    {Cf γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ<1)
    (hf : HolderOnWith Cf γ f (closure (D.carrier : Set (Space (m+1)))))
    (hWeak : ∀ V : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))),
      variableCoeffForm (multiplicationCoefficientOperator B) U V=⟪f0,baseCoordCLM V⟫_ℝ) :
    ∃ (CG CH : ℝ≥0)
      (G : Fin (m+1)→Space (m+1)→ℝ)
      (H : Fin (m+1)→Fin (m+1)→Space (m+1)→ℝ),
      (∀ i,ContinuousOn (G i) (closure (D.carrier : Set (Space (m+1))))) ∧
      (∀ i,HolderOnWith CG γ (G i) (closure (D.carrier : Set (Space (m+1))))) ∧
      (∀ i,G i =ᵐ[SobolevSpace.domainMeasure (m+1)
        (D.carrier : Set (Space (m+1)))] derivCoordCLM i U) ∧
      (∀ i j,ContinuousOn (H i j) (closure (D.carrier : Set (Space (m+1))))) ∧
      (∀ i j,HolderOnWith CH γ (H i j) (closure (D.carrier : Set (Space (m+1))))) ∧
      (∀ i,ContDiffOn ℝ 1 (G i) (D.carrier : Set (Space (m+1)))) ∧
      ∀ i,∀ x∈(D.carrier : Set (Space (m+1))),HasFDerivAt (G i)
        (∑ j,H i j x • (EuclideanSpace.proj j : Space (m+1)→L[ℝ] ℝ)) x := by
  classical
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  obtain ⟨V,g,hV,hKV,hVO,hg,hgEq,hBg⟩ :=
    exists_actual_smooth_domain_global_SPD_model D O hO hClosed a ha B hB
  obtain ⟨CG,G,hGC,hGH,hGRead⟩ :=
    exists_actual_smooth_domain_scalar_closed_gradient_prescribed_exponent
      D O hO hClosed a ha B hB U f0 f hf0 hγ0 hγ1 hf hWeak
  obtain ⟨q,hq2,hq⟩ := exists_actual_sharp_flat_admissible_q m
  obtain ⟨A,hA,hAi⟩ := GreenSource.exists_smooth_physical_boundary_atlas D
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := A
  have hInterior := exists_actual_smooth_domain_interior_scalar_hessian_patches
    D hq2 hq g hg B hBg U f0 f hf0 hγ0 hγ1 hf G hGC hGH hGRead hWeak
  have hLocal : ∀ P∈closure (D.carrier : Set (Space (m+1))),
      ∃ (r : ℝ) (C : ℝ≥0) (F : Fin (m+1)→Fin (m+1)→Space (m+1)→ℝ),
        0<r ∧
        (∀ i j,HolderOnWith C γ (F i j)
          (closure (D.carrier : Set (Space (m+1)))∩closedBall P r)) ∧
        ∀ i,ContDiffOn ℝ 1 (G i) ((D.carrier : Set (Space (m+1)))∩ball P r) ∧
          ∀ x∈(D.carrier : Set (Space (m+1)))∩ball P r,HasFDerivAt (G i)
            (∑ j,F i j x • (EuclideanSpace.proj j : Space (m+1)→L[ℝ] ℝ)) x := by
    intro P hP
    by_cases hPD : P∈(D.carrier : Set (Space (m+1)))
    · obtain ⟨r,C,F,hr,hBall,hFH,hClass⟩ := hInterior P hPD
      refine ⟨r,C,F,hr,fun i j => (hFH i j).mono inter_subset_right,?_⟩
      intro i
      exact ⟨(hClass i).1.mono inter_subset_right,fun x hx => (hClass i).2 x hx.2⟩
    · have hPFront : P∈frontier (D.carrier : Set (Space (m+1))) := by
        rw [D.carrier.isOpen.frontier_eq]
        exact ⟨hP,hPD⟩
      obtain ⟨j,hj⟩ := Trace.C1.exists_chart_source_of_mem_frontier
        (n := m+1) (Ω := (D.carrier : Set (Space (m+1)))) hPFront
      obtain ⟨r,C,F,hr,hRoom,hFC,hFH,hClass⟩ :=
        exists_actual_physical_boundary_patch_scalar_hessian D hq2 hq A j
          (hA j) (hAi j) P hPFront hj g hg B hBg U f0 f hf0 hγ0 hγ1 hf hWeak
          G hGC hGRead
      exact ⟨r,C,F,hr,hFH,hClass⟩
  obtain ⟨CH,H,hHC,hHH,hGC1,hDG⟩ :=
    exists_actual_closed_holder_derivative_of_local_classical_fields
      (D.carrier : Set (Space (m+1))) (closure (D.carrier : Set (Space (m+1))))
      D.carrier.isOpen D.bounded.isCompact_closure subset_closure G hγ0 hγ1.le hLocal
  exact ⟨CG,CH,G,H,hGC,hGH,hGRead,hHC,hHH,hGC1,hDG⟩
end WeightedCalderon.CriticalRegularity
