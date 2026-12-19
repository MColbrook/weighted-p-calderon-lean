module

public import TopologyContinuation
public import WeakProblem

/-!
# Actual Euclidean completion of a matched regular component

This instantiates the proved component/frontier argument at manuscript
lines 2586--2596 with genuine Frechet gradients on the open domain.
Gradient continuity is derived from C1 regularity, and equality of the
backgrounds on the open component gives equality of their true gradients.
The first background is noncritical on the whole domain. Global
noncriticality of the second background is a conclusion.

The analytic equality on the entire regular component and C1 regularity
of both backgrounds remain explicit inputs. This does not prove that
equality from boundary measurements or prove arbitrary weak-background
regularity. Reuse: Mathlib calculus, open subtype and connected components,
and the attributed TopologyContinuation proofs. New assembly: Codex AI.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Continuation

open Set Filter
open WeightedCalderon.WeakProblem
open scoped Topology Gradient ContDiff

variable {n : ℕ}

theorem continuousOn_gradient_of_C1
    (Ω : TopologicalSpace.Opens (Space n)) (u : Space n → ℝ)
    (hu : ContDiffOn ℝ 1 u (Ω : Set (Space n))) :
    ContinuousOn (gradient u) (Ω : Set (Space n)) := by
  exact (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp_continuousOn
    (hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)

/-- The literal connected component of the nonzero-gradient set, relative
to the actual open domain. -/
def physicalRegularComponent
    (Ω : TopologicalSpace.Opens (Space n)) (u : Space n → ℝ) (x₀ : Ω) : Set Ω :=
  connectedComponentIn {x : Ω | gradient u x ≠ 0} x₀

theorem physical_component_match_exhausts_domain
    (Ω : TopologicalSpace.Opens (Space n))
    (hconn : IsConnected (Ω : Set (Space n)))
    (u₁ u₂ γ₁ γ₂ : Space n → ℝ)
    (hu₁ : ContDiffOn ℝ 1 u₁ (Ω : Set (Space n)))
    (hu₂ : ContDiffOn ℝ 1 u₂ (Ω : Set (Space n)))
    (hreg₁ : ∀ x ∈ Ω, gradient u₁ x ≠ 0)
    (x₀ : Ω) (hreg₂₀ : gradient u₂ x₀ ≠ 0)
    (huMatch : EqOn u₁ u₂
      (Subtype.val '' physicalRegularComponent Ω u₂ x₀))
    (hγMatch : EqOn γ₁ γ₂
      (Subtype.val '' physicalRegularComponent Ω u₂ x₀)) :
    physicalRegularComponent Ω u₂ x₀ = univ ∧
      EqOn u₁ u₂ (Ω : Set (Space n)) ∧
      EqOn γ₁ γ₂ (Ω : Set (Space n)) ∧
      EqOn (gradient u₁) (gradient u₂) (Ω : Set (Space n)) ∧
      ∀ x ∈ Ω, gradient u₂ x ≠ 0 := by
  let : PreconnectedSpace Ω := Subtype.preconnectedSpace hconn.isPreconnected
  let : LocallyConnectedSpace Ω := Ω.isOpen.locallyConnectedSpace
  have hc₁ := continuousOn_gradient_of_C1 Ω u₁ hu₁
  have hc₂ := continuousOn_gradient_of_C1 Ω u₂ hu₂
  have ha : Continuous (fun x : Ω => gradient u₁ x) := continuousOn_iff_continuous_domRestrict.mp hc₁
  have hb : Continuous (fun x : Ω => gradient u₂ x) := continuousOn_iff_continuous_domRestrict.mp hc₂
  have hR : IsOpen {x : Ω | gradient u₂ x ≠ 0} :=
    (isClosed_eq hb continuous_const).isOpen_compl
  have hC : IsOpen (Subtype.val '' physicalRegularComponent Ω u₂ x₀) :=
    Ω.isOpen.isOpenMap_subtype_val _ hR.connectedComponentIn
  have hgradMatch : EqOn (fun x : Ω => gradient u₁ x)
      (fun x : Ω => gradient u₂ x) (physicalRegularComponent Ω u₂ x₀) := by
    intro x hx
    have hgerm : u₁ =ᶠ[𝓝 (x : Space n)] u₂ := by
      filter_upwards [hC.mem_nhds ⟨x,hx,rfl⟩] with y hy
      exact huMatch hy
    exact hgerm.gradient_eq
  have hfill := regular_component_fills
    (fun x : Ω => gradient u₁ x) (fun x : Ω => gradient u₂ x)
    ha hb x₀ (fun x => hreg₁ x x.property) hreg₂₀ hgradMatch
  have hmem (x : Space n) (hx : x ∈ Ω) :
      x ∈ Subtype.val '' physicalRegularComponent Ω u₂ x₀ := by
    refine ⟨⟨x,hx⟩,?_,rfl⟩
    change (⟨x,hx⟩ : Ω) ∈ connectedComponentIn {x : Ω | gradient u₂ x ≠ 0} x₀
    rw [hfill.1]
    trivial
  exact ⟨hfill.1,
    fun x hx => huMatch (hmem x hx),
    fun x hx => hγMatch (hmem x hx),
    fun x hx => hfill.2.1 ⟨x,hx⟩,
    fun x hx => hfill.2.2 ⟨x,hx⟩⟩

end WeightedCalderon.Continuation

end
