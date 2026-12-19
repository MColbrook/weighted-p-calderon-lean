module
public import ActualBootstrapStateFinitePhysicalGerms
public import OriginalClosedRegularSetSmoothFromFiniteGerms
public import WeakRepresentativeTransport

/-! ORIGINAL weak/source composite with the all-order chart gain premise
EXPLICIT until the genuine nonlinear/linear induction discharges it.
ONE original C1 scalar and log/native affine state are chosen BEFORE every
boundary point. All finite gradient readings for EVERY retained state give
actual finite physical scalar germs at EVERY noncritical frontier point.
The SAME original PDE supplies interior infinity; true closed-regular-set
and compact-frontier assembly then construct ONE actual smooth scalar,
with value/gradient agreement and a genuine ambient noncritical room.
No fixed infinity neighborhood is inferred from one point's infinity-at.
Codex AI; attributed source factory, original
interior bootstrap and reviewed actual scalar gluing reused. NOT an
unconditional source-only smoothness theorem until hAll is discharged. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff ENNReal NNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => Space (m+1)

theorem exists_original_noncritical_smooth_scalar_of_all_finite_chart_gradient_readings
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (p : ℝ) (hp : 1<p)
    (γ : X → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0) (u : X → ℝ) (g : X → X)
    (hu : IsWeakSolution D.carrier p γ u g)
    (ht : SameTrace D.carrier p u f0 g (gradient f0))
    (hAll : ∀ (F b : X → ℝ)
      (U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X)) (P : X)
      (s : OriginalNoncriticalChartBootstrapState D p F f0 b U G P)
      (β Cu : ℝ≥0),
      ContDiff ℝ 1 F → ContDiff ℝ ∞ b → 0<β → β<1 →
      HolderWith Cu β (fderiv ℝ F) →
      ∀ k : ℕ,∃ (r : ℝ) (Gh : X → X),0<r ∧ ContDiff ℝ k Gh ∧
        EqOn Gh (gradient (fun y => s.η.toFun y*
          (F ((s.atlas.chart s.index).symm y)-f0 ((s.atlas.chart s.index).symm y))))
          (Metric.closedBall ((s.atlas.chart s.index) P) r∩{x | 0≤x (Fin.last m)})) :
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
  obtain ⟨F,β,Cu,U,G,b,O,hβ,hβ1,hF,hFc,hDF,hFace,hFu,hFg,
      hUB,hUG,hGB,hGG,hTrace,hb,hbc,hCl,hExp,hWeak,hStates⟩ :=
    exists_original_noncritical_chart_bootstrap_state D hn p hp γ hγ f0 hf0 u g hu ht
  have hWeakF : IsWeakSolution D.carrier p γ F (gradient F) :=
    original_weak_solution_congr_ae hFu.symm hFg.symm hu
  have hTraceF : SameTrace D.carrier p F f0 (gradient F) (gradient f0) :=
    original_sameTrace_congr_ae hFu.symm hFg.symm ht
  have hBoundary : ∀ P∈frontier (D.carrier : Set X),gradient F P≠0 →
      ∀ k : ℕ,∃ (Ψ : X → ℝ) (V : Set X),
        IsOpen V ∧ P∈V ∧ ContDiff ℝ k Ψ ∧
          EqOn Ψ F (closure (D.carrier : Set X)∩V) := by
    intro P hP hNon k
    obtain ⟨s⟩ := hStates P hP hNon
    let w : X → ℝ := fun y => s.η.toFun y*
      (F ((s.atlas.chart s.index).symm y)-f0 ((s.atlas.chart s.index).symm y))
    have hFinite : ∀ j : ℕ,∃ (r : ℝ) (Gh : X → X),0<r ∧ ContDiff ℝ j Gh ∧
        EqOn Gh (gradient w)
          (Metric.closedBall ((s.atlas.chart s.index) P) r∩{x | 0≤x (Fin.last m)}) :=
      hAll F b U G P s β Cu hF hb hβ hβ1 hDF
    obtain ⟨Ψ,V,hV,hPV,hΨ,hΨc,hEq,hGrad⟩ :=
      actual_bootstrap_state_all_finite_physical_scalar_germs
        D p F f0 b hF hf0 U G P s w rfl hFinite k
    exact ⟨Ψ,V,hV,hPV,hΨ,hEq⟩
  have hRelative :=
    original_C1_closed_regular_set_smooth_of_frontier_finite_germs D hn p hp γ hγ
      f0 hf0 u g hu ht F hF hFu hFg hBoundary
  exact ⟨F,β,Cu,hβ,hβ1,hF,hFc,hDF,hFace,hFu,hFg,hWeakF,hTraceF,hRelative,
    fun K hK hKF hKN =>
      exists_original_C1_smooth_noncritical_scalar_near_compact_frontier_of_finite_germs
        D hn p hp γ hγ f0 hf0 u g hu ht F hF hFu hFg hBoundary K hK hKF hKN⟩

end WeightedCalderon.CriticalRegularity
