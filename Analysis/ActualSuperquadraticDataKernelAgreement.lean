module
public import ActualMatchedKernelWindow
public import ActualSuperquadraticMeasuredGreenDistribution
/-! Actual DATA constructs two SAME-source measured kernel windows and
proves their pointwise equality on the whole common exterior room.
The true enlarged Q is explicitly the G/M/L construction for each
background. No response equality, Green kernel, collar homogeneity or
desired kernel agreement is supplied. Literal smooth conductivity
matching near the original boundary remains an explicit input.
Codex AI; existing actual DATA, gluing,
matched-source kernel and LF tensor uniqueness proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open WeightedCalderon.SuperquadraticSource WeightedCalderon.SingularSource
open MeasureTheory Set Filter TopologicalSpace CalderonN
open scoped ENNReal Sobolev InnerProductSpace Distributions ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
local notation "E" => Space (m+1)

theorem exists_actual_superquadratic_data_kernel_agreement
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens E)
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set E)]
    (hClosure : closure (D.carrier : Set E)⊆Dhat.carrier)
    (hExterior : (O : Set E)=(Dhat.carrier : Set E)\closure (D.carrier : Set E))
    (hFront : frontier (O : Set E)=
      frontier (D.carrier : Set E)∪frontier (Dhat.carrier : Set E))
    (hp : 2<p) (γ1 γ2 : E→ℝ) (a1 a2 : E→E)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (ha1 : ContinuousOn a1 (closure (D.carrier : Set E)))
    (ha2 : ContinuousOn a2 (closure (D.carrier : Set E)))
    (hne1 : ∀ x∈frontier (D.carrier : Set E),a1 x≠0)
    (hne2 : ∀ x∈frontier (D.carrier : Set E),a2 x≠0)
    (hData : actualSuperquadraticDataForm D hp γ1 a1 hγ1 ha1=
      actualSuperquadraticDataForm D hp γ2 a2 hγ2 ha2)
    (U : Set E) (hU : IsOpen U) (hΓU : frontier (D.carrier : Set E)⊆U)
    (C1 C2 : MetricField (m+1))
    (hC1 : SmoothMetric univ C1) (hC2 : SmoothMetric univ C2)
    (hCD1 : ∀ x∈(D.carrier : Set E)∩U,∀ i j,
      C1 x i j=LinearizedLocal.coefficient p γ1 a1 i j x)
    (hCD2 : ∀ x∈(D.carrier : Set E)∩U,∀ i j,
      C2 x i j=LinearizedLocal.coefficient p γ2 a2 i j x)
    (bE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set E))
    (hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set E)) bE))
    (hBSym : AESymmetricCoefficient bE)
    (hCO1 : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set E),
      x∈U→bE i j x=C1 x i j)
    (hCO2 : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set E),
      x∈U→bE i j x=C2 x i j) :
    let S:=frontier (Dhat.carrier : Set E)
    let M1:=actualSuperquadraticInteriorSpace D hp γ1 a1 hγ1 ha1
    let M2:=actualSuperquadraticInteriorSpace D hp γ2 a2 hγ2 ha2
    let L1:=actualSuperquadraticExteriorInteriorLift D hp γ1 a1 hγ1 ha1 O S
    let L2:=actualSuperquadraticExteriorInteriorLift D hp γ2 a2 hγ2 ha2 O S
    let hΓhatO : frontier (Dhat.carrier : Set E)⊆frontier (O : Set E):=by
      rw [hFront]; exact subset_union_right
    ∃ (G1 : partialDirichletH1 O S × M1.toSubmodule →L[ℝ] HkSpaceOn (m+1) 1 (univ : Set E))
      (he1 : ∀ u z,restrictCLM O.isOpen.measurableSet (subset_univ (O : Set E))
        (G1 (u,z))=u.val)
      (G2 : partialDirichletH1 O S × M2.toSubmodule →L[ℝ] HkSpaceOn (m+1) 1 (univ : Set E))
      (he2 : ∀ u z,restrictCLM O.isOpen.measurableSet (subset_univ (O : Set E))
        (G2 (u,z))=u.val),
      let Q1:=exteriorEnlargedH10Source Dhat O hΓhatO bE hB M1.toSubmodule L1 G1 he1
      let Q2:=exteriorEnlargedH10Source Dhat O hΓhatO bE hB M2.toSubmodule L2 G2 he2
      ∃ (α1 α2 : ℝ)
        (hA1 : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph Dhat C1 hC1 1)) α1)
        (hA2 : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph Dhat C2 hC2 1)) α2)
        (V1 V2 : Set E),
        IsOpen V1 ∧ IsOpen V2 ∧
        V1⊆U∩(Dhat.carrier : Set E) ∧ V2⊆U∩(Dhat.carrier : Set E) ∧
        ∃ (w1 : ActualMatchedKernelWindow D Dhat C1 hC1 hA1 Q1 V1)
          (w2 : ActualMatchedKernelWindow D Dhat C2 hC2 hA2 Q2 V2),
          EqOn (actualMatchedKernelFunction Dhat C1 hC1 hA1 w1.residual)
            (actualMatchedKernelFunction Dhat C2 hC2 hA2 w2.residual)
            (OffDiagonal ((w1.room⊓w2.room⊓O : Opens E) : Set E)) := by
  dsimp only
  obtain ⟨δ1,V1,hV1,hδ1,hΓV1,hV1U,G1,he1,α1,hA1,hsym1,hhom1,hext1,hM1⟩ :=
    exists_actual_superquadratic_measured_collar_green_distribution
      D Dhat O hClosure hExterior hFront hp γ1 a1 hγ1 ha1 hne1 U hU hΓU
      C1 hC1 hCD1 bE hB hBSym hCO1
  obtain ⟨δ2,V2,hV2,hδ2,hΓV2,hV2U,G2,he2,α2,hA2,hsym2,hhom2,hext2,hM2⟩ :=
    exists_actual_superquadratic_measured_collar_green_distribution
      D Dhat O hClosure hExterior hFront hp γ2 a2 hγ2 ha2 hne2 U hU hΓU
      C2 hC2 hCD2 bE hB hBSym hCO2
  obtain ⟨w1⟩ := exists_actual_matched_kernel_window_of_green
    D Dhat C1 hC1 hA1 _ V1 hM1
  obtain ⟨w2⟩ := exists_actual_matched_kernel_window_of_green
    D Dhat C2 hC2 hA2 _ V2 hM2
  refine ⟨G1,he1,G2,he2,α1,α2,hA1,hA2,V1,V2,hV1,hV2,hV1U,hV2U,w1,w2,?_⟩
  have hODhat : (O : Set E)⊆Dhat.carrier := by
    rw [hExterior]; exact sdiff_subset
  apply ActualMatchedKernelWindow.agree_exterior D Dhat C1 C2 hC1 hC2
    hA1 hA2 _ _ V1 V2 w1 w2 O (w1.room⊓w2.room⊓O) hODhat
    (fun _ hx => hx.1.1) (fun _ hx => hx.1.2) (fun _ hx => hx.2)
  intro F
  exact actual_superquadratic_data_enlarged_source_exterior_eq D Dhat hp
    γ1 γ2 a1 a2 hγ1 hγ2 ha1 ha2 hData O hExterior hFront bE hB
    G1 G2 he1 he2 _ (w1.room⊓w2.room⊓O).isOpen.measurableSet
    (fun _ hx => hx.2) F

end WeightedCalderon.PhysicalExterior
