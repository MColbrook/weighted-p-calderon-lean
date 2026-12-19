module
public import OriginalRegularSetBootstrap
public import ActualInteriorBoundaryFiniteSmoothAssembly

/-! The SAME original C1 weak representative is relatively smooth on its
TRUE closed regular set, CONDITIONAL ONLY on actual finite scalar germs at
EVERY noncritical frontier point. Genuine original interior infinity is
derived from the original weak equation; no second representative or
interior certificate. Compact boundary smooth assembly uses ALL relevant
frontier points in an actual open regular collar, never one point's
infinity-at germ. Codex AI; attributed original
interior PDE bootstrap and reviewed actual scalar boundary assembly reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff ENNReal
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => Space (m+1)

theorem original_C1_closed_regular_set_smooth_of_frontier_finite_germs
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (p : ℝ) (hp : 1<p)
    (γ : X → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0) (u : X → ℝ) (g : X → X)
    (hu : IsWeakSolution D.carrier p γ u g)
    (ht : SameTrace D.carrier p u f0 g (gradient f0))
    (F : X → ℝ) (hF : ContDiff ℝ 1 F)
    (hFu : F=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]u)
    (hFg : gradient F=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]g)
    (hBoundary : ∀ P∈frontier (D.carrier : Set X),gradient F P≠0 →
      ∀ k : ℕ,∃ (Ψ : X → ℝ) (V : Set X),
        IsOpen V ∧ P∈V ∧ ContDiff ℝ k Ψ ∧
          EqOn Ψ F (closure (D.carrier : Set X)∩V)) :
    ContDiffOn ℝ ∞ F (closure (D.carrier : Set X)∩{x | gradient F x≠0}) := by
  have hGC : Continuous (gradient F) := actual_gradient_continuous_of_C1 F hF
  obtain ⟨hReg,hInterior,hGradInterior⟩ :=
    original_C1_representative_is_smooth_on_actual_regular_set D hn p hp γ hγ
      f0 hf0 u g hu ht F hF.contDiffOn hGC.continuousOn hFu hFg
  have hO : IsOpen {x : X | gradient F x≠0} := isOpen_ne.preimage hGC
  exact actual_relative_infty_of_interior_infty_and_frontier_finite_germs
    (D.carrier : Set X) {x | gradient F x≠0} D.carrier.isOpen hO F hInterior
      (fun P hP => hBoundary P hP.1 hP.2)

theorem exists_original_C1_smooth_noncritical_scalar_near_compact_frontier_of_finite_germs
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (p : ℝ) (hp : 1<p)
    (γ : X → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0) (u : X → ℝ) (g : X → X)
    (hu : IsWeakSolution D.carrier p γ u g)
    (ht : SameTrace D.carrier p u f0 g (gradient f0))
    (F : X → ℝ) (hF : ContDiff ℝ 1 F)
    (hFu : F=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]u)
    (hFg : gradient F=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]g)
    (hBoundary : ∀ P∈frontier (D.carrier : Set X),gradient F P≠0 →
      ∀ k : ℕ,∃ (Ψ : X → ℝ) (V : Set X),
        IsOpen V ∧ P∈V ∧ ContDiff ℝ k Ψ ∧
          EqOn Ψ F (closure (D.carrier : Set X)∩V))
    (K : Set X) (hK : IsCompact K) (hKF : K⊆frontier (D.carrier : Set X))
    (hKN : ∀ P∈K,gradient F P≠0) :
    ∃ (V : Set X) (Ψ : X → ℝ),
      IsOpen V ∧ K⊆V ∧ V⊆{x | gradient F x≠0} ∧
      ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧
      tsupport Ψ⊆{x | gradient F x≠0} ∧
      EqOn Ψ F (closure (D.carrier : Set X)∩V) ∧
      EqOn (gradient Ψ) (gradient F) (closure (D.carrier : Set X)∩V) ∧
      ∀ x∈V,gradient Ψ x≠0 := by
  let O : Set X := {x | gradient F x≠0}
  have hO : IsOpen O :=
    isOpen_ne.preimage (actual_gradient_continuous_of_C1 F hF)
  have hRelative :=
    original_C1_closed_regular_set_smooth_of_frontier_finite_germs D hn p hp γ hγ
      f0 hf0 u g hu ht F hF hFu hFg hBoundary
  obtain ⟨V,hV,hKV,hVO,Ψ,hΨ,hΨc,hΨO,hEq⟩ :=
    InterfaceGluing.exists_ambient_smooth_scalar_near_compact_frontier
      D.carrier D.smoothBoundary K hK hKF O hO hKN F hRelative
  have hGrad := actual_closed_domain_gradient_eq_of_local_C1_scalar_eq
    (D.carrier : Set X) V D.carrier.isOpen hV Ψ F (hΨ.of_le (by simp)) hF hEq
  have hNC : IsOpen {x : X | gradient Ψ x≠0} :=
    isOpen_ne.preimage (actual_gradient_continuous_of_C1 Ψ (hΨ.of_le (by simp)))
  let V1 := V∩{x | gradient Ψ x≠0}
  have hKV1 : K⊆V1 := by
    intro P hP
    refine ⟨hKV hP,?_⟩
    change gradient Ψ P≠0
    rw [hGrad ⟨frontier_subset_closure (hKF hP),hKV hP⟩]
    exact hKN P hP
  have hSub : closure (D.carrier : Set X)∩V1⊆closure (D.carrier : Set X)∩V :=
    fun x hx => ⟨hx.1,hx.2.1⟩
  exact ⟨V1,Ψ,hV.inter hNC,hKV1,(fun x hx => hVO hx.1),hΨ,hΨc,hΨO,
    (fun x hx => hEq (hSub hx)),(fun x hx => hGrad (hSub hx)),(fun x hx => hx.2)⟩

end WeightedCalderon.CriticalRegularity
