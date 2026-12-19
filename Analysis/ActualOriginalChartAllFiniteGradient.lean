module
public import ActualOriginalChartFiniteGradientIteration
public import ActualOriginalChartFiniteGradientStep

/-! Genuine ORIGINAL all-finite gradient readings. The strong iteration
receives the proved SOURCE/native/nonlinear successor, so no hStep or
tangent/linear gain certificate remains as a hypothesis. One SAME cutoff
scalar/weak state is retained at every order. Codex AI
Codex AI; attributed actual first-jet seed and proved
original finite PDE successor reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff NNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => Space (m+1)

theorem actual_original_chart_all_finite_gradient_readings
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (p : ℝ) (hp : 1<p)
    (F f0 b : X → ℝ) (hF : ContDiff ℝ 1 F)
    (hf0 : ContDiff ℝ ∞ f0) (hb : ContDiff ℝ ∞ b)
    (Cu β : ℝ≥0) (hβ : 0<β) (hβ1 : β<1)
    (hDF : HolderWith Cu β (fderiv ℝ F))
    (U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X)) (P : X)
    (s : OriginalNoncriticalChartBootstrapState D p F f0 b U G P) :
    ∀ k : ℕ,∃ (r : ℝ) (Gh : X → X),0<r ∧ ContDiff ℝ k Gh ∧
      EqOn Gh (gradient (fun y => s.η.toFun y*
        (F ((s.atlas.chart s.index).symm y)-f0 ((s.atlas.chart s.index).symm y))))
        (closedBall ((s.atlas.chart s.index) P) r∩{x | 0≤x (Fin.last m)}) := by
  apply actual_original_chart_all_finite_gradient_readings_of_step
    D p hp F f0 b hF hf0 hb Cu β hβ hβ1 hDF U G P s
  intro w hwEq k hk r hr hrR Gh hGh CG a ha ha1 hTop hRead
  exact exists_actual_original_chart_finite_gradient_step
    D hn p hp F f0 b hF hf0 hb U G P s w hwEq k hk r hr hrR Gh hGh CG a ha ha1 hTop hRead

end WeightedCalderon.CriticalRegularity
