module

public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Tactic

/-! An actual functional bounded by the norm of a genuine linear image
factors through a bounded functional on the whole normed target. The map
on the image is constructed from the true kernel inclusion and extended
by the proved Hahn-Banach theorem. This will apply distributions to finite
supremum-norm jets without assuming a finite-order or smoothness oracle.
AI-author Codex AI; Mathlib quotient lifting and
Hahn-Banach (Apache-2.0) are reused. -/

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open Module
open scoped NNReal

variable {V B : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem exists_bounded_factor_extension
    (J : V →ₗ[ℝ] B) (T : V →ₗ[ℝ] ℝ) (C : ℝ≥0)
    (hbound : ∀ v, ‖T v‖ ≤ (C : ℝ) * ‖J v‖) :
    ∃ ℓ : B →L[ℝ] ℝ, (∀ v, ℓ (J v) = T v) ∧ ‖ℓ‖ ≤ (C : ℝ) := by
  let q : V →ₗ[ℝ] J.range := J.rangeRestrict
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨v,hv⟩ := z.property
    exact ⟨v,Subtype.ext hv⟩
  have hker : LinearMap.ker q ≤ LinearMap.ker T := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    have hj : J v = 0 := by
      have he := congrArg Subtype.val (LinearMap.mem_ker.mp hv)
      simpa [q] using he
    have ht := hbound v
    rw [hj,norm_zero,mul_zero] at ht
    exact norm_eq_zero.mp (le_antisymm ht (norm_nonneg _))
  let f : J.range →ₗ[ℝ] ℝ := q.liftOfSurjective hq ⟨T,hker⟩
  have hf (v : V) : f (q v) = T v := by
    simp [f]
  have hfr (z : J.range) : ‖f z‖ ≤ (C : ℝ) * ‖(z : B)‖ := by
    obtain ⟨v,rfl⟩ := hq z
    simpa [hf,q] using hbound v
  obtain ⟨ℓ,hℓ,hℓbound⟩ :=
    Module.Dual.exists_continuous_extension_of_le_seminorm J.range f
      (p := C • normSeminorm ℝ B)
      (continuous_norm.const_smul C)
      (fun z => by convert! hfr z using 1)
  refine ⟨ℓ,?_,?_⟩
  · intro v
    simpa [hf,q] using hℓ (q v)
  · apply ℓ.opNorm_le_bound C.coe_nonneg
    intro b
    convert! hℓbound b using 1


end WeightedCalderon.DistributionRegularity
end
