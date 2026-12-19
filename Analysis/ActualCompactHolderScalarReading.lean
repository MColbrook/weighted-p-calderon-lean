module
public import FullHolderScalarAlgebraCharacterization
/-! A genuine SAME-exponent Holder reading on a compact subset is
realized in the FULL big Holder Banach algebra. Its value bound is
derived from compactness; no boundedness or algebra membership
certificate is supplied. Pinned Mathlib Holder continuity/compact
bounds and the attributed full-carrier characterization are reused.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_holderScalar_of_compact_holder_reading
    {X : Type*} [MetricSpace X] (K : Set X) (hK : IsCompact K)
    (f : X → ℝ) {M γ : ℝ≥0} (hγ : 0<γ)
    (hf : HolderOnWith M γ f K) :
    ∃ F : HolderScalar K (γ : ℝ),
      ∀ x : K,holderScalarValue K F x=f x := by
  have hc := hf.continuousOn hγ
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc
  have hBounded : Continuous (fun x : K => f x) ∧
      ∃ C : ℝ,0≤C ∧ (∀ x : K,‖f x‖≤C) ∧
        ∀ x y : K,‖f x-f y‖≤C*dist x y^(γ : ℝ) := by
    refine ⟨continuousOn_iff_continuous_restrict.mp hc,|B|+(M : ℝ),by positivity,?_,?_⟩
    · intro x
      exact (hB x x.property).trans
        ((le_abs_self B).trans (le_add_of_nonneg_right M.coe_nonneg))
    · intro x y
      have hh : ‖f x-f y‖≤(M : ℝ)*dist x y^(γ : ℝ) := by
        simpa only [dist_eq_norm] using! hf.dist_le x.property y.property
      exact hh.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (abs_nonneg B))
        (Real.rpow_nonneg dist_nonneg _))
  obtain ⟨F,hF⟩ :=
    (exists_holderScalar_iff_full_bounded_holder K (γ : ℝ) (fun x : K => f x)).mpr hBounded
  exact ⟨F,fun x => congrFun hF x⟩

end WeightedCalderon.HolderBanach
end
