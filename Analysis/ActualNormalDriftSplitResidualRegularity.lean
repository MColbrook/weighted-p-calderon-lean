module
public import NativeInwardNormalDriftResidual

/-! True joint local smoothness of the computed normal-drift split operator, including
frequency, tangential and depth variables. The inverse-metric and drift
principal coefficients are the actual inverse metric and the first-order fields are the actual given smooth drift. No residual smoothness is assumed.
Codex AI; attributed native coefficient calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem actualNormalDriftSplitResidual_joint_contDiffOn
    {O : Set (X (n+1))} (hO : IsOpen O)
    (g : MetricField (n+1)) (hg : SmoothMetric O g)
    (d : X (n+1) → Fin (n+1) → ℝ)
    (hd : ∀ i,ContDiffOn ℝ ∞ (fun x => d x i) O)
    (V : (X n × X n) × ℝ → ℂ) (hV : ContDiff ℝ ∞ V) :
    let A' := fun q : (X n × X n) × ℝ => Matrix.of
      (fun i j : Fin n => (((g (signedLayerCoordinates (q.1.2,q.2)))⁻¹ i.succ j.succ : ℝ) : ℂ))
    let τ' := fun q : (X n × X n) × ℝ =>
      ((-2*d (signedLayerCoordinates (q.1.2,q.2)) 0 : ℝ) : ℂ)
    let b' := fun q : (X n × X n) × ℝ => fun i : Fin n =>
      (d (signedLayerCoordinates (q.1.2,q.2)) i.succ : ℂ)
    ContDiffOn ℝ ∞ (jointSplitOperator A' τ' b' V) (actualMetricLayerDomain O) := by
  let T := fun q : (X n × X n) × ℝ => signedLayerCoordinates (q.1.2,q.2)
  have hT : ContDiff ℝ ∞ T :=
    signedLayerCoordinates.contDiff.comp (contDiff_fst.snd.prodMk contDiff_snd)
  have hTO : MapsTo T (actualMetricLayerDomain O) O := fun _ h => h
  apply jointSplitOperator_contDiffOn
  · intro i j
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_metric_inv_entry hg i.succ j.succ).comp hT.contDiffOn hTO)
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_const.mul
        ((hd 0).comp hT.contDiffOn hTO))
  · intro i
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((hd i.succ).comp hT.contDiffOn hTO)
  · exact hV

end WeightedCalderon.DistributionRegularity
