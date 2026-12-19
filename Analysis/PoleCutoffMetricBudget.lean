module
public import PoleCutoffFlatProductJets
import Mathlib.Tactic

/-! A genuine metric Laplacian budget for the cancelled scaled test r*phi*chi.
The original smooth metric on a compact set is the only coefficient input.
The constant is selected before every pole with phi(q)=0 and every scale.
Reuses attributed OpenAICalderon GreenPoleScaledJet and Mathlib tools.
New AI proof: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter Metric
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_cancelled_poleCutoff_metric_laplace_bound
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {g : CalderonN.MetricField n} (hg : CalderonN.SmoothMetric U g)
    (beta : E → ℝ) (hb : ContDiff ℝ ∞ beta)
    (hbs : tsupport beta ⊆ closedBall (0 : E) 1)
    (C : ℝ) (hC : 0 ≤ C)
    (hCb : ∀ j ≤ 2,∀ x,‖iteratedFDeriv ℝ j beta x‖ ≤ C)
    (phi : E → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (hpcompact : HasCompactSupport phi) :
    ∃ A : ℝ,0 ≤ A ∧ ∀ q : E,phi q=0 →
      ∀ r : ℝ,0<r → r≤1 → ∀ x∈K,
        |CalderonN.laplace g
          (fun y => r*(phi y*poleCutoff beta q r y)) x| ≤ A := by
  obtain ⟨B,hB,hBp⟩ := hpcompact.exists_bound_iteratedFDeriv hphi 2
  obtain ⟨A,hA,hAf⟩ :=
    CalderonPatch.GreenPole.exists_laplace_bound_of_uniform_jets
      hU hK hKU hg (B := 4*C*B) (by positivity)
  refine ⟨A,hA,fun q hq r hr hr1 x hx => ?_⟩
  have hs : ContDiff ℝ ∞ (fun y => r*(phi y*poleCutoff beta q r y)) :=
    (hphi.mul (poleCutoff_contDiff beta hb q r)).const_smul r
  exact hAf _ hs
    (fun j hj y => poleCutoff_zero_value_scaled_product_jets
      beta hb hbs C hC hCb phi hphi B hB hBp q hq r hr hr1 j hj y) x hx

end WeightedCalderon.DistributionRegularity
