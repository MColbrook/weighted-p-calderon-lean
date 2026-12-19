module
public import PhysicalLayerBoxGeometry
public import PhysicalFiniteLayerResidual

/-! Genuine signed compact-tube support implies precisely the support
conditions used by the physical normal-box Green theorem. Negative
heights are allowed; only tangential sides and the top must be avoided.
All inverse-chart cancellations use the actual point in the chart
source. New Codex AI; finite coordinate geometry
and the attributed genuine compact physical-layer construction reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set TopologicalSpace SobolevSpace
open WeightedCalderon.WeakProblem CalderonPatch.BoundaryLayer
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem physical_compact_layer_support_normal_box
    (Ψ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    {l r : Fin (m+1) → ℝ} {K : Set (Space m)}
    (η : ContDiffBump (0 : ℝ)) (hTop : η.rOut<r 0)
    (hKbox : ∀ y∈K,∀ j : Fin m,l j.succ<y j ∧ y j<r j.succ)
    (hTube : K ×ˢ Icc (-η.rOut) η.rOut ⊆ signedLayerCoordinates ⁻¹' Ψ.source)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℂ))
    (hSupp : tsupport φ.toFun ⊆ Ψ '' (signedLayerCoordinates '' (K ×ˢ Icc (-η.rOut) η.rOut))) :
    ∀ x∈tsupport φ.toFun,x∈Ψ.target ∧
      (∀ i : Fin (m+1),Ψ.symm x i<r i) ∧
      ∀ i : Fin (m+1),i≠0 → l i<Ψ.symm x i := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := hSupp hx
  obtain ⟨⟨y,t⟩,hyt,rfl⟩ := hz
  have hS : signedLayerCoordinates (y,t)∈Ψ.source := hTube hyt
  refine ⟨Ψ.mapsTo hS,?_,?_⟩
  · intro i
    rw [Ψ.left_inv hS]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [signedLayerCoordinates_height]
      exact hyt.2.2.trans_lt hTop
    · rw [signedLayerCoordinates_tangent]
      exact (hKbox y hyt.1 j).2
  · intro i hi
    rw [Ψ.left_inv hS]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
    rw [Fin.succAbove_zero,signedLayerCoordinates_tangent]
    exact (hKbox y hyt.1 j).1

end WeightedCalderon.GreenSource
