module
public import NormalLogJointInverse
import Mathlib.Tactic

/-! Genuine restriction of the protected normal-coordinate radius. All
geodesic and differential fields come from the original witness; this lets
the parametrix and actual chart use the SAME smaller normal ball.
New assembly: Codex AI; attributed normal data reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter Metric CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {n : ℕ} [NeZero n]

theorem normalCoordinates_mono_radius
    {Y Ω : Set (X n)} {g : MetricField n}
    {expMap : X n × X n → X n} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R)
    (hN : NormalCoordinates Y Ω g expMap (fun _ => R)) :
    NormalCoordinates Y Ω g expMap (fun _ => r) := by
  have hDisk (q v : X n) (hv : v ∈ disk g q r) : v ∈ disk g q R :=
    hv.trans (pow_le_pow_left₀ hr.le hrR 2)
  rcases hN.1 with ⟨U,hU,hTube,hReg⟩
  refine ⟨⟨U,hU,fun p hp => hTube ⟨hp.1,hDisk p.1 p.2 hp.2⟩,hReg⟩,?_⟩
  intro q hq
  exact ⟨hr,(hN.2 q hq).2.1.mono (fun v hv => hDisk q v hv),
    fun v hv => (hN.2 q hq).2.2 v (hDisk q v hv)⟩

end WeightedCalderon.DistributionRegularity
