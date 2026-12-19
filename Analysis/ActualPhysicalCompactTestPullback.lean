module
public import PDE.DistributionTheory.TestFunction.CompactCutoff
public import Proof.CalderonN.MetricPullback
/-! Genuine compact test pullback along an actual smooth physical local
diffeomorphism. A constructed cutoff on the compact inverse image repairs
global precomposition; its values on the WHOLE actual source are precisely
phi composed with the physical map. Its support is inside that exact compact
inverse image, so no false global properness or smooth zero-extension
certificate is assumed.
Codex AI; attributed PDEAtlas compact cutoff and
Mathlib actual compact-image, smooth product and partial inverse proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set TopologicalSpace
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_physical_compact_test_pullback
    {n : ℕ}
    (E : OpenPartialHomeomorph (CalderonN.X n) (CalderonN.X n))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (φ : 𝓓(⟨E.target,E.open_target⟩,ℝ)) :
    ∃ ψ : 𝓓(⟨E.source,E.open_source⟩,ℝ),
      (∀ x∈E.source,ψ x=φ (E x)) ∧
      (∀ y∈E.target,ψ (E.symm y)=φ y) ∧
      tsupport ψ.toFun⊆E.symm '' tsupport φ.toFun := by
  let K : Set (CalderonN.X n) := E.symm '' tsupport φ.toFun
  have hK : IsCompact K := φ.hasCompactSupport.image hEi.continuous
  have hKSource : K⊆E.source := by
    rintro x ⟨y,hy,rfl⟩
    exact E.map_target (φ.tsupport_subset hy)
  obtain ⟨σ,hσSource,hσOne,_hσGerm,_hσRange⟩ :=
    _root_.TestFunction.exists_eq_one_on_compact E.open_source hK hKSource
  let ψ : 𝓓(⟨E.source,E.open_source⟩,ℝ) :=
    { toFun := fun x => σ.toFun x*φ (E x)
      contDiff' := σ.contDiff.mul (φ.contDiff.comp hE)
      hasCompactSupport' := σ.hasCompactSupport.mul_right
      tsupport_subset' := tsupport_mul_subset_left.trans hσSource }
  have hValue : ∀ x∈E.source,ψ x=φ (E x) := by
    intro x hx
    change σ.toFun x*φ (E x)=φ (E x)
    by_cases hz : φ (E x)=0
    · simp only [hz,mul_zero]
    · have hxK : x∈K := ⟨E x,subset_tsupport φ hz,E.left_inv hx⟩
      rw [hσOne x hxK,one_mul]
  refine ⟨ψ,hValue,?_,?_⟩
  · intro y hy
    exact (hValue (E.symm y) (E.map_target hy)).trans
      (congrArg φ (E.right_inv hy))
  · change closure (Function.support ψ.toFun)⊆K
    apply closure_minimal ?_ hK.isClosed
    intro x hx
    have hxSource : x∈E.source := ψ.tsupport_subset (subset_tsupport ψ hx)
    have hφ : φ (E x)≠0 := by
      rw [←hValue x hxSource]
      exact hx
    exact ⟨E x,subset_tsupport φ hφ,E.left_inv hxSource⟩

end WeightedCalderon.GreenSource
