module
public import ClosedCoefficientSobolevLift
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Point evaluation on the true closed value-jet space and its actual native
Sobolev base-coordinate readout. These bounded maps permit genuine Bochner
integration before Sobolev evaluation; no point evaluation on an L2 quotient
is asserted. Codex AI; attributed actual graph lift and
Mathlib bounded-continuous Lp evaluation/Bochner calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open CalderonN CalderonN.BallDirichlet Set MeasureTheory
open SobolevSpace SobolevSpace.GraphSpace WeightedCalderon.WeakProblem
open scoped ContDiff BoundedContinuousFunction ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {d k : ℕ} [NeZero d]

def closedCoefficientValueAtL (k : ℕ) (x : Space d) : ClosedCoefficientJets d k →L[ℝ] ℝ :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Space d) ℝ (fun _ => 0)).comp
    (closedCoefficientJetEvaluationL k ⟨0,by omega⟩ x)

theorem closedCoefficientValueAtL_commonSupport
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (f : P × Space d → ℝ) (hf : ContDiff ℝ ∞ f)
    (K : Set (Space d)) (hK : IsCompact K) (hSupp : ∀ p x,x∉K → f (p,x)=0)
    (p : P) (x : Space d) :
    closedCoefficientValueAtL k x (commonSupportClosedCoefficientFamily k f hf K hK hSupp p)=f (p,x) := by
  unfold closedCoefficientValueAtL
  change (closedCoefficientJetEvaluationL k ⟨0,by omega⟩ x
    (commonSupportClosedCoefficientFamily k f hf K hK hSupp p)) (fun _ => 0)=f (p,x)
  rw [closedCoefficientJetEvaluationL_apply,commonSupportClosedCoefficientFamily_val,
    commonSupportCoefficientFamily_jet,iteratedFDeriv_zero_apply]

theorem closedCoefficientSobolevCLM_base_ae
    (Ω : Set (Space d)) [IsFiniteMeasure (SobolevSpace.domainMeasure d Ω)]
    (J : ClosedCoefficientJets d k) :
    (wkpBaseCoordinateCLM (closedCoefficientSobolevCLM Ω k J) : Space d → ℝ)
      =ᵐ[SobolevSpace.domainMeasure d Ω] fun x => closedCoefficientValueAtL k x J := by
  change (BoundedContinuousFunction.toLp 2 (SobolevSpace.domainMeasure d Ω) ℝ
    (coefficientJetWordReadoutCLM k (baseIndex d k).toList (baseIndex d k).toList_length_le J.val) :
      Space d → ℝ) =ᵐ[SobolevSpace.domainMeasure d Ω] _
  simp only [baseIndex_toList]
  have h := BoundedContinuousFunction.coeFn_toLp
    (p := 2) (μ := SobolevSpace.domainMeasure d Ω) (𝕜 := ℝ)
      (coefficientJetWordReadoutCLM k [] (by simp) J.val)
  apply h.trans
  exact Filter.Eventually.of_forall (fun x => by
    change (J.val ⟨0,by omega⟩ x) (fun j => EuclideanSpace.single ([].get j) (1:ℝ))=
      closedCoefficientValueAtL k x J
    unfold closedCoefficientValueAtL
    rw [ContinuousLinearMap.comp_apply,ContinuousMultilinearMap.apply_apply,
      closedCoefficientJetEvaluationL_apply]
    congr 1
    exact funext (fun j => Fin.elim0 j))

end WeightedCalderon.DistributionRegularity
