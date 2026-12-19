module
public import ActualBootstrapChartC1HolderGradient
public import ActualIteratedDerivativeHolderTransport

/-! Actual original finite-gradient induction seed in literal first-jet
form. The genuine source C1 vector reading already has Holder fderiv;
zero-jet and curry-right LINEAR ISOMETRIES convert it to actual D1 Holder
with the EXACT SAME constant/exponent. No extra analytic or jet
certificate. Codex AI; attributed Root's genuine
source/PDE gradient seed and reviewed Mathlib actual-jet isometries reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped NNReal ContDiff Sobolev
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => Space (m+1)

theorem exists_actual_bootstrap_chart_finite_gradient_seed
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1<p)
    (F f0 b : X → ℝ) (hF : ContDiff ℝ 1 F)
    (hf0 : ContDiff ℝ ∞ f0) (hb : ContDiff ℝ ∞ b)
    (Cu β : ℝ≥0) (hβ : 0<β) (hβ1 : β<1)
    (hDF : HolderWith Cu β (fderiv ℝ F))
    (U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X)) (P : X)
    (s : OriginalNoncriticalChartBootstrapState D p F f0 b U G P) :
    ∃ (w : X → ℝ) (ρ : ℝ) (a C : ℝ≥0) (Gh : X → X),
      w=(fun y => s.η.toFun y*(F ((s.atlas.chart s.index).symm y)-
        f0 ((s.atlas.chart s.index).symm y))) ∧ ContDiff ℝ 1 w ∧
      0<ρ ∧ ρ ≤ s.R/64 ∧ 0<a ∧ a<1 ∧ ContDiff ℝ 1 Gh ∧
      HolderOnWith C a (iteratedFDeriv ℝ 1 Gh)
        (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0≤x (Fin.last m)}) ∧
      EqOn Gh (gradient w)
        (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0≤x (Fin.last m)}) := by
  obtain ⟨w,ρ,a,C,Gh,hwEq,hw,hρ,hρR,ha,ha1,haβ,hGh,hGH,hGEq⟩ :=
    exists_actual_bootstrap_chart_C1_holder_gradient_extension D p hp F f0 b hF hf0 hb
      Cu β hβ hβ1 hDF U G P s
  let K := closedBall ((s.atlas.chart s.index) P) ρ∩{x : X | 0≤x (Fin.last m)}
  have hZero : HolderOnWith C a (iteratedFDeriv ℝ 0 (fderiv ℝ Gh)) K :=
    (actual_holderOn_iteratedFDeriv_zero_iff (fderiv ℝ Gh) K C a).mpr hGH
  have hOne : HolderOnWith C a (iteratedFDeriv ℝ 1 Gh) K := by
    simpa only [Nat.zero_add] using
      (actual_holderOn_iteratedFDeriv_fderiv_iff 0 Gh K C a).mp hZero
  exact ⟨w,ρ,a,C,Gh,hwEq,hw,hρ,hρR,ha,ha1,hGh,hOne,hGEq⟩

end WeightedCalderon.CriticalRegularity
