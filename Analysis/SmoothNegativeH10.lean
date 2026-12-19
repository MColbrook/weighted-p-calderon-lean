module

public import SmoothNegativeProbe
public import PDE.Spaces.Sobolev.Boundary.ZeroTrace.Composition.Smooth
public import LocalGradientRestriction

/-! A genuinely constructed smooth negative test in actual H1-zero-trace,
with the literal weak-gradient chain rule. Its scalar probe and global
slope bound are proved, not assumed. Reuse: PDEAtlas supported-composition
and actual weak-gradient coordinates, Apache-2.0.
New bridge: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

 theorem exists_smooth_negative_H10_tests {n : ℕ}
    (Ω : Set (Space n)) (hΩ : MeasurableSet Ω) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ ψ 0 = 0 ∧
      (∀ t, ψ t ≤ 0) ∧ (∀ t < 0, ψ t < 0) ∧ (∀ t, 0 ≤ deriv ψ t ∧ deriv ψ t ≤ 1) ∧
      ∀ U : H¹₀(Ω), ∃ V : H¹₀(Ω),
        (wkpBaseCoordinateCLM V.val : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n Ω]
          (fun x => ψ (wkpBaseCoordinateCLM U.val x)) ∧
        (wkpGradientCLM V.val : Space n → Space n) =ᵐ[SobolevSpace.domainMeasure n Ω]
          (fun x => deriv ψ (wkpBaseCoordinateCLM U.val x) • wkpGradientCLM U.val x) := by
  obtain ⟨ψ,hψ,hzero,hmono,hnonpos,hneg,hLip,hbound⟩ := exists_normalized_negative_probe
  have hψ' : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have hd (t) : HasDerivAt ψ (deriv ψ t) t := (hψ.differentiable (by simp) t).hasDerivAt
  refine ⟨ψ,hψ,hzero,hnonpos,hneg,fun t => ⟨hmono.deriv_nonneg,(le_abs_self _).trans (hbound t)⟩,?_⟩
  intro U
  let V := smoothCompositionWkp0 hΩ (by norm_num : (2 : ENNReal) ≠ ∞)
    hψ hψ' hd hzero hLip hbound U
  refine ⟨V,smoothCompositionWkp0_base_ae hΩ (by norm_num : (2 : ENNReal) ≠ ∞)
    hψ hψ' hd hzero hLip hbound U,?_⟩
  have hrows : ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω, ∀ i : Fin n,
      wkpCoordinateCLM (singleDerivIndex n i) V.val x =
        deriv ψ (wkpBaseCoordinateCLM U.val x) * wkpCoordinateCLM (singleDerivIndex n i) U.val x := by
    apply ae_all_iff.mpr
    intro i
    exact smoothCompositionWkp0_derivative_ae hΩ (by norm_num : (2 : ENNReal) ≠ ∞)
      hψ hψ' hd hzero hLip hbound U i
  filter_upwards [wkpGradientCLM_apply_ae V.val,wkpGradientCLM_apply_ae U.val,hrows] with x hx hy hrow
  ext i
  change (wkpGradientCLM V.val x) i = deriv ψ (wkpBaseCoordinateCLM U.val x) * (wkpGradientCLM U.val x) i
  rw [hx i,hy i]
  exact hrow i

end WeightedCalderon.GreenSource
end
