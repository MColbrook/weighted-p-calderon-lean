module
public import ActualRelativeInfinityFromFiniteAmbientGerms
public import RelativeSmoothBoundaryScalarAmbientExtension
public import ActualClosedDomainScalarGradientAgreement

/-! All-finite ACTUAL physical scalar germs on an ACTUAL open collar give
relative infinity for the SAME function, hence ONE compact ambient smooth
scalar near a compact/entire true frontier. The genuine smooth source
charts, scalar halfspace extension and finite scalar partition are reused.
Values and ACTUAL gradients match on the true closure. Finite models and
rooms may depend on order/point; no fixed infinity room is inferred from
one ContDiffAt-infinity germ. The all-finite physical hypotheses are kept
explicit: this bridge itself is not the PDE bootstrap. Codex AI
Codex AI; attributed Mathlib actual within-germ calculus,
project true source charts and scalar smooth assembly reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => Space (m+1)

theorem exists_actual_smooth_scalar_near_compact_frontier_of_all_finite_physical_germs
    (Ω : TopologicalSpace.Opens X) (hΩ : HasSmoothBoundary Ω)
    (K O : Set X) (hK : IsCompact K)
    (hKFrontier : K⊆frontier (Ω : Set X)) (hO : IsOpen O) (hKO : K⊆O)
    (f : X → ℝ) (hf : ContDiff ℝ 1 f)
    (hFinite : ∀ P∈closure (Ω : Set X)∩O,∀ k : ℕ,
      ∃ (g : X → ℝ) (W : Set X),
        IsOpen W ∧ P∈W ∧ ContDiff ℝ k g ∧
          EqOn g f (closure (Ω : Set X)∩W)) :
    ∃ (V : Set X) (Ψ : X → ℝ),
      IsOpen V ∧ K⊆V ∧ V⊆O ∧ ContDiff ℝ ∞ Ψ ∧
      HasCompactSupport Ψ ∧ tsupport Ψ⊆O ∧
      EqOn Ψ f (closure (Ω : Set X)∩V) ∧
      EqOn (gradient Ψ) (gradient f) (closure (Ω : Set X)∩V) := by
  have hRelative : ContDiffOn ℝ ∞ f (closure (Ω : Set X)∩O) := by
    apply actual_relative_infty_on_of_all_finite_ambient_extensions
    intro P hP k
    obtain ⟨g,W,hW,hPW,hg,hEq⟩ := hFinite P hP k
    refine ⟨g,W,hW,hPW,hg,?_⟩
    exact fun x hx => hEq ⟨hx.1.1,hx.2⟩
  obtain ⟨V,hV,hKV,hVO,Ψ,hΨ,hΨc,hΨO,hEq⟩ :=
    InterfaceGluing.exists_ambient_smooth_scalar_near_compact_frontier
      Ω hΩ K hK hKFrontier O hO hKO f hRelative
  refine ⟨V,Ψ,hV,hKV,hVO,hΨ,hΨc,hΨO,hEq,?_⟩
  exact actual_closed_domain_gradient_eq_of_local_C1_scalar_eq
    Ω V Ω.isOpen hV Ψ f (hΨ.of_le (by simp)) hf hEq

theorem exists_actual_smooth_scalar_near_entire_frontier_of_all_finite_physical_germs
    (D : SmoothBoundedDomain (m+1)) (O : Set X) (hO : IsOpen O)
    (hFrontierO : frontier (D.carrier : Set X)⊆O)
    (f : X → ℝ) (hf : ContDiff ℝ 1 f)
    (hFinite : ∀ P∈closure (D.carrier : Set X)∩O,∀ k : ℕ,
      ∃ (g : X → ℝ) (W : Set X),
        IsOpen W ∧ P∈W ∧ ContDiff ℝ k g ∧
          EqOn g f (closure (D.carrier : Set X)∩W)) :
    ∃ (V : Set X) (Ψ : X → ℝ),
      IsOpen V ∧ frontier (D.carrier : Set X)⊆V ∧ V⊆O ∧
      ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧ tsupport Ψ⊆O ∧
      EqOn Ψ f (closure (D.carrier : Set X)∩V) ∧
      EqOn (gradient Ψ) (gradient f) (closure (D.carrier : Set X)∩V) := by
  have hCompact : IsCompact (frontier (D.carrier : Set X)) :=
    isCompact_of_isClosed_isBounded isClosed_frontier
      (D.bounded.closure.subset frontier_subset_closure)
  exact exists_actual_smooth_scalar_near_compact_frontier_of_all_finite_physical_germs
    D.carrier D.smoothBoundary (frontier (D.carrier : Set X)) O hCompact
      (Subset.refl _) hO hFrontierO f hf hFinite

theorem exists_actual_smooth_noncritical_scalar_near_compact_frontier_of_all_finite_physical_germs
    (D : SmoothBoundedDomain (m+1)) (K : Set X) (hK : IsCompact K)
    (hKFrontier : K⊆frontier (D.carrier : Set X))
    (f : X → ℝ) (hf : ContDiff ℝ 1 f)
    (hKN : ∀ P∈K,gradient f P≠0)
    (hFinite : ∀ P∈closure (D.carrier : Set X),gradient f P≠0 →
      ∀ k : ℕ,∃ (g : X → ℝ) (W : Set X),
        IsOpen W ∧ P∈W ∧ ContDiff ℝ k g ∧
          EqOn g f (closure (D.carrier : Set X)∩W)) :
    ∃ (V : Set X) (Ψ : X → ℝ),
      IsOpen V ∧ K⊆V ∧ ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧
      EqOn Ψ f (closure (D.carrier : Set X)∩V) ∧
      EqOn (gradient Ψ) (gradient f) (closure (D.carrier : Set X)∩V) ∧
      ∀ x∈V,gradient Ψ x≠0 := by
  let O : Set X := {x | gradient f x≠0}
  have hO : IsOpen O :=
    isOpen_ne.preimage (actual_gradient_continuous_of_C1 f hf)
  have hKO : K⊆O := hKN
  have hAllFinite : ∀ P∈closure (D.carrier : Set X)∩O,∀ k : ℕ,
      ∃ (g : X → ℝ) (W : Set X),IsOpen W ∧ P∈W ∧ ContDiff ℝ k g ∧
        EqOn g f (closure (D.carrier : Set X)∩W) :=
    fun P hP => hFinite P hP.1 hP.2
  obtain ⟨V,Ψ,hV,hKV,hVO,hΨ,hΨc,hΨO,hEq,hGrad⟩ :=
    exists_actual_smooth_scalar_near_compact_frontier_of_all_finite_physical_germs
      D.carrier D.smoothBoundary K O hK hKFrontier hO hKO f hf hAllFinite
  have hNC : IsOpen {x : X | gradient Ψ x≠0} :=
    isOpen_ne.preimage (actual_gradient_continuous_of_C1 Ψ (hΨ.of_le (by simp)))
  let V1 := V∩{x : X | gradient Ψ x≠0}
  have hKV1 : K⊆V1 := by
    intro P hP
    refine ⟨hKV hP,?_⟩
    change gradient Ψ P≠0
    rw [hGrad ⟨frontier_subset_closure (hKFrontier hP),hKV hP⟩]
    exact hKN P hP
  have hSub : closure (D.carrier : Set X)∩V1 ⊆ closure (D.carrier : Set X)∩V :=
    fun x hx => ⟨hx.1,hx.2.1⟩
  exact ⟨V1,Ψ,hV.inter hNC,hKV1,hΨ,hΨc,
    (fun x hx => hEq (hSub hx)),(fun x hx => hGrad (hSub hx)),
    (fun x hx => hx.2)⟩

end WeightedCalderon.CriticalRegularity
