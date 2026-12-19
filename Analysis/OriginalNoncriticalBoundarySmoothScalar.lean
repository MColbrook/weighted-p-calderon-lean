module
public import ActualOriginalChartAllFiniteGradient
public import OriginalNoncriticalBoundarySmoothOfFiniteChartGains

/-! ORIGINAL source-only noncritical closed-boundary smooth scalar.
The actual all-order PDE induction DISCHARGES the previous hAll premise.
One original C1/Holder weak representative is chosen before all boundary
points, then true closed-regular-set infinity and ONE ambient smooth scalar
near any compact noncritical frontier subset are constructed, with actual
value/gradient agreement and a genuine ambient noncritical room.
Codex AI; attributed original source factory,
genuine finite PDE induction and actual scalar assembly reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff ENNReal NNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => Space (m+1)

theorem exists_original_noncritical_boundary_smooth_scalar_representative
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (p : ℝ) (hp : 1<p)
    (γ : X → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0) (u : X → ℝ) (g : X → X)
    (hu : IsWeakSolution D.carrier p γ u g)
    (ht : SameTrace D.carrier p u f0 g (gradient f0)) :
    ∃ (F : X → ℝ) (β Cu : ℝ≥0),
      0<β ∧ β<1 ∧ ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
      HolderWith Cu β (fderiv ℝ F) ∧ EqOn F f0 (frontier (D.carrier : Set X)) ∧
      F=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]u ∧
      gradient F=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]g ∧
      IsWeakSolution D.carrier p γ F (gradient F) ∧
      SameTrace D.carrier p F f0 (gradient F) (gradient f0) ∧
      ContDiffOn ℝ ∞ F (closure (D.carrier : Set X)∩{x | gradient F x≠0}) ∧
      ∀ (K : Set X),IsCompact K → K⊆frontier (D.carrier : Set X) →
        (∀ P∈K,gradient F P≠0) →
        ∃ (V : Set X) (Ψ : X → ℝ),
          IsOpen V ∧ K⊆V ∧ V⊆{x | gradient F x≠0} ∧
          ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧ tsupport Ψ⊆{x | gradient F x≠0} ∧
          EqOn Ψ F (closure (D.carrier : Set X)∩V) ∧
          EqOn (gradient Ψ) (gradient F) (closure (D.carrier : Set X)∩V) ∧
          ∀ x∈V,gradient Ψ x≠0 := by
  apply exists_original_noncritical_smooth_scalar_of_all_finite_chart_gradient_readings
    D hn p hp γ hγ f0 hf0 u g hu ht
  intro F b U G P s β Cu hF hb hβ hβ1 hDF
  exact actual_original_chart_all_finite_gradient_readings
    D hn p hp F f0 b hF hf0 hb Cu β hβ hβ1 hDF U G P s

end WeightedCalderon.CriticalRegularity
