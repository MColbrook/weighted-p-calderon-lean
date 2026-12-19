module
public import OriginalNoncriticalSmoothTensorSource
public import OriginalSmoothBoundaryDatum
public import BoundaryCauchyCollar
/-! Actual original common nonlinear Cauchy data initialize BOTH backgrounds.
Only the FIRST original gradient is assumed continuous and nonzero on the
entire closure. The SECOND boundary noncriticality, one genuine smooth
collar scalar and BOTH global comparison tensors are constructed.
No second-state noncritical/smooth/model certificate is input.
Reuse: original nonlinear all-order bootstrap and scalar/tensor extensions;
actual continuous weak normal-flux equality, tangential Cauchy argument and
compact collar construction. Attribution: earlier Codex AI
Codex AI and Codex AI; new assembly Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory WeightedCalderon.WeakProblem
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.ConductivityMetric
open scoped ContDiff ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => Space (m+1)

theorem original_C1_scalar_has_gradient_fderivWithin
    (F : X → ℝ) (hF : ContDiff ℝ 1 F) (S : Set X) (P : X) :
    HasFDerivWithinAt F ((InnerProductSpace.toDual ℝ X) (gradient F P)) S P := by
  have hd : HasFDerivAt F (fderiv ℝ F P) P :=
    ((hF.differentiable (by norm_num)) P).hasFDerivAt
  simpa [gradient] using hd.hasFDerivWithinAt (s := S)

theorem exists_original_paired_nonlinear_cauchy_tensor_initialization
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1 < p)
    (γ1 γ2 : X → ℝ)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (u1 u2 : X → ℝ) (g1 g2 : X → X)
    (hu1 : IsWeakSolution D.carrier p γ1 u1 g1)
    (hu2 : IsWeakSolution D.carrier p γ2 u2 g2)
    (ht1 : SameTrace D.carrier p u1 f0 g1 (gradient f0))
    (ht2 : SameTrace D.carrier p u2 f0 g2 (gradient f0))
    (hg1 : ContinuousOn g1 (closure (D.carrier : Set X)))
    (hNon1 : ∀ x∈closure (D.carrier : Set X),g1 x≠0)
    (hDN : nonlinearDN D hn hp γ1 hγ1 (originalSmoothBoundaryDatum D hp f0 hf0) =
      nonlinearDN D hn hp γ2 hγ2 (originalSmoothBoundaryDatum D hp f0 hf0)) :
    ∃ (F1 F2 Ψ2 : X → ℝ) (β Cu : NNReal) (O1 O : Set X)
      (A1 A2 : CalderonN.MetricField (m+1)) (c1 c2 δ : ℝ)
      (hF1 : ContDiff ℝ ∞ F1) (hF2 : ContDiff ℝ 1 F2)
      (hweak1 : IsWeakSolution D.carrier p γ1 F1 (gradient F1))
      (hweak2 : IsWeakSolution D.carrier p γ2 F2 (gradient F2)),
      HasCompactSupport F1 ∧ HasCompactSupport F2 ∧
      0<β ∧ β<1 ∧ HolderWith Cu β (fderiv ℝ F2) ∧
      EqOn F1 f0 (frontier (D.carrier : Set X)) ∧
      EqOn F2 f0 (frontier (D.carrier : Set X)) ∧
      EqOn (gradient F1) g1 (closure (D.carrier : Set X)) ∧
      F1=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]u1 ∧
      F2=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]u2 ∧
      gradient F1=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]g1 ∧
      gradient F2=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]g2 ∧
      SameTrace D.carrier p F1 f0 (gradient F1) (gradient f0) ∧
      SameTrace D.carrier p F2 f0 (gradient F2) (gradient f0) ∧
      geometricTrace D hweak1.2.1 =
        boundaryValue D (originalSmoothBoundaryDatum D hp f0 hf0) ∧
      geometricTrace D hweak2.2.1 =
        boundaryValue D (originalSmoothBoundaryDatum D hp f0 hf0) ∧
      EqOn (originalNonlinearNormalFlux D p γ1 F1)
        (originalNonlinearNormalFlux D p γ2 F2) (frontier (D.carrier : Set X)) ∧
      (∀ P∈frontier (D.carrier : Set X),gradient F2 P≠0) ∧
      ContDiffOn ℝ ∞ F2 (closure (D.carrier : Set X)∩{x | gradient F2 x≠0}) ∧
      IsOpen O1 ∧ closure (D.carrier : Set X)⊆O1 ∧
      (∀ x∈O1,gradient F1 x≠0) ∧
      IsOpen O ∧ frontier (D.carrier : Set X)⊆O ∧ O⊆O1 ∧
      (∀ x∈O,gradient F2 x≠0) ∧
      0<δ ∧
      (∀ x∈(D.carrier : Set X)∩O,δ≤‖gradient F1 x‖ ∧ δ≤‖gradient F2 x‖) ∧
      ContDiff ℝ ∞ Ψ2 ∧ HasCompactSupport Ψ2 ∧
      EqOn Ψ2 F2 (closure (D.carrier : Set X)∩O) ∧
      EqOn (gradient Ψ2) (gradient F2) (closure (D.carrier : Set X)∩O) ∧
      (∀ x∈O,gradient Ψ2 x≠0) ∧
      CalderonN.SmoothMetric univ A1 ∧ CalderonN.SmoothMetric univ A2 ∧
      EqOn A1 (linearizedConductivity p γ1 (gradient F1))
        (closure (D.carrier : Set X)) ∧
      EqOn A2 (linearizedConductivity p γ2 (gradient F2))
        (closure (D.carrier : Set X)∩O) ∧
      0<c1 ∧ 0<c2 ∧
      (∀ x∈(D.carrier : Set X),MatrixEllipticLowerBound (A1 x) c1) ∧
      ∀ x∈(D.carrier : Set X),MatrixEllipticLowerBound (A2 x) c2 := by
  obtain ⟨F1,O1,A1,c1,hF1,hF1c,hFace1,hG1,hF1u,hF1g,hweak1,htrace1,
      hO1,hClosureO1,hNonF1,hA1,hMatch1,hc1,hEll1,hGraph1,hData1⟩ :=
    exists_original_everywhere_noncritical_smooth_scalar_and_tensor
      D hn p hp γ1 hγ1 f0 hf0 u1 g1 hu1 ht1 hg1 hNon1
  obtain ⟨F2,β,Cu,hβ,hβ1,hF2,hF2c,hDF2,hFace2,hF2u,hF2g,hweak2,htrace2,
      hRelative2,hModels2⟩ :=
    exists_original_noncritical_boundary_linearized_tensor_extension
      D hn p hp γ2 hγ2 f0 hf0 u2 g2 hu2 ht2
  have hC1F1 : ContDiff ℝ 1 F1 := hF1.of_le (by simp)
  have hCont1 : ContinuousOn (gradient F1) (closure (D.carrier : Set X)) :=
    (actual_gradient_continuous_of_C1 F1 hC1F1).continuousOn
  have hCont2 : ContinuousOn (gradient F2) (closure (D.carrier : Set X)) :=
    (actual_gradient_continuous_of_C1 F2 hF2).continuousOn
  have hTrace1 := original_sameTrace_geometricTrace_smoothDatum
    D hp f0 hf0 F1 (gradient F1) hweak1.2.1 htrace1
  have hTrace2 := original_sameTrace_geometricTrace_smoothDatum
    D hp f0 hf0 F2 (gradient F2) hweak2.2.1 htrace2
  have hDs : ∀ P∈frontier (D.carrier : Set X),
      HasFDerivWithinAt F1 ((InnerProductSpace.toDual ℝ X) (gradient F1 P))
        (closure (D.carrier : Set X)) P :=
    fun P _ => original_C1_scalar_has_gradient_fderivWithin F1 hC1F1 _ P
  have hDt : ∀ P∈frontier (D.carrier : Set X),
      HasFDerivWithinAt F2 ((InnerProductSpace.toDual ℝ X) (gradient F2 P))
        (closure (D.carrier : Set X)) P :=
    fun P _ => original_C1_scalar_has_gradient_fderivWithin F2 hF2 _ P
  have hN1 : ∀ P∈frontier (D.carrier : Set X),gradient F1 P≠0 :=
    fun P hP => hNonF1 P (hClosureO1 (frontier_subset_closure hP))
  have hN2 : ∀ P∈frontier (D.carrier : Set X),gradient F2 P≠0 := by
    intro P hP
    exact geometricTrace_nonlinearDN_boundary_noncritical D hn hp hγ1 hγ2
      hweak1 hweak2 hC1F1.continuous.continuousOn hF2.continuous.continuousOn
      hCont1 hCont2 (originalSmoothBoundaryDatum D hp f0 hf0)
      hTrace1 hTrace2 hDN P hP (hDs P hP) (hDt P hP) (hN1 P hP)
  have hFlux := originalNonlinearNormalFlux_eq_of_continuous_gradient_and_nonlinearDN_eq
    D hn hp hγ1 hγ2 hweak1 hweak2 hCont1 hCont2
      (originalSmoothBoundaryDatum D hp f0 hf0) hTrace1 hTrace2 hDN
  have hK : IsCompact (frontier (D.carrier : Set X)) :=
    D.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨O2,V2,Ψ2,A2,c2,hO2,hKO2,hO2Reg,hΨ2,hΨ2c,hΨ2Reg,hΨ2Eq,
      hΨ2Grad,hΨ2Non,hV2,hKV2,hV2O2,hA2,hMatch2,hc2,hEll2,hGraph2,hData2⟩ :=
    hModels2 (frontier (D.carrier : Set X)) hK (Subset.refl _) hN2
  obtain ⟨δ,O0,hδ,hO0,hKO0,hFloor⟩ :=
    exists_common_boundary_collar_of_nonlinearDN_eq D hn hp hγ1 hγ2
      hweak1 hweak2 hC1F1.continuous.continuousOn hF2.continuous.continuousOn
      hCont1 hCont2 (originalSmoothBoundaryDatum D hp f0 hf0)
      hTrace1 hTrace2 hDN hDs hDt hN1
  let O : Set X := O0∩O1∩V2
  have hOV2 : O⊆V2 := inter_subset_right
  have hOO2 : O⊆O2 := hOV2.trans hV2O2
  have hClosedO : closure (D.carrier : Set X)∩O⊆closure (D.carrier : Set X)∩O2 :=
    fun x hx => ⟨hx.1,hOO2 hx.2⟩
  have hTensor1 : EqOn A1 (linearizedConductivity p γ1 (gradient F1))
      (closure (D.carrier : Set X)) := by
    intro x hx
    rw [hMatch1 hx]
    ext i j
    change fluxDerivative p (γ1 x) (g1 x) (EuclideanSpace.single j (1 : ℝ)) i =
      fluxDerivative p (γ1 x) (gradient F1 x) (EuclideanSpace.single j (1 : ℝ)) i
    rw [hG1 hx]
  have hTensor2 : EqOn A2 (linearizedConductivity p γ2 (gradient F2))
      (closure (D.carrier : Set X)∩O) :=
    fun x hx => hMatch2 ⟨hx.1,hOV2 hx.2⟩
  refine ⟨F1,F2,Ψ2,β,Cu,O1,O,A1,A2,c1,c2,δ,hF1,hF2,hweak1,hweak2,
    hF1c,hF2c,hβ,hβ1,hDF2,hFace1,hFace2,hG1,hF1u,hF2u,hF1g,hF2g,
    htrace1,htrace2,hTrace1,hTrace2,hFlux,hN2,hRelative2,hO1,hClosureO1,hNonF1,
    (hO0.inter hO1).inter hV2,?_,?_,?_,hδ,?_,hΨ2,hΨ2c,
    (fun x hx => hΨ2Eq (hClosedO hx)),(fun x hx => hΨ2Grad (hClosedO hx)),?_,hA1,hA2,hTensor1,
    hTensor2,hc1,hc2,hEll1,hEll2⟩
  · exact fun P hP => ⟨⟨hKO0 hP,hClosureO1 (frontier_subset_closure hP)⟩,hKV2 hP⟩
  · exact fun x hx => hx.1.2
  · exact fun x hx => hO2Reg (hOO2 hx)
  · exact fun x hx => hFloor x ⟨hx.1,hx.2.1.1⟩
  · exact fun x hx => hΨ2Non x (hOO2 hx)

end WeightedCalderon.CriticalRegularity
