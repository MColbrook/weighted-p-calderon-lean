module

public import PDE.Spaces.Sobolev.Localization.Cutoff.Coordinates
public import PDE.Spaces.Sobolev.GraphSpace.Operators.Cutoff
public import LinearizedTestEquation

/-! Genuine H10 cutoff germs. Weak derivative coordinates are unchanged
where the true smooth cutoff is identically one. Nested cutoffs equal
the smaller actual H10 state by genuine base uniqueness. No state
derivative or support identity is supplied as a certificate.
Reuse: pinned PDEAtlas Team Apache-2.0 actual weak cutoff products,
Mathlib germ differentiation; new assembly Codex AI. -/

@[expose] public section
noncomputable section
namespace SobolevSpace.GraphSpace

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev Topology Distributions

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

theorem cutoffH10_coordinate_eq_on_one_ae
    (hΩ : IsOpen Ω) (ζ : 𝓓((⊤ : Opens (ℝ^n)), ℝ))
    (W : Set (ℝ^n)) (hW : IsOpen W)
    (hζone : EqOn ζ.toFun (fun _ => 1) W)
    (u : H¹₀(Ω)) (i : Fin n) :
    ∀ᵐ x ∂domainMeasure n Ω, x ∈ W →
      derivCoordCLM i (cutoffH10 hΩ ζ u) x = derivCoordCLM i u x := by
  filter_upwards [cutoffCLM_singleDeriv_apply_ae (p := 2) ζ u.val i]
    with x hx hxW
  change derivCoordCLM i (cutoffH10 hΩ ζ u) x =
    ζ.toFun x * derivCoordCLM i u x +
      PDE.iteratedPartialDeriv [i] ζ.toFun x * baseCoordCLM u x at hx
  have heq : ζ.toFun =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
    filter_upwards [hW.mem_nhds hxW] with y hy
    exact hζone hy
  have hdf : fderiv ℝ ζ.toFun x = 0 :=
    heq.fderiv_eq.trans (fderiv_const_apply (1 : ℝ))
  have hz : PDE.iteratedPartialDeriv [i] ζ.toFun x = 0 := by
    change (fderiv ℝ ζ.toFun x) (EuclideanSpace.single i (1 : ℝ)) = 0
    exact congrArg (fun L : (ℝ^n) →L[ℝ] ℝ => L (EuclideanSpace.single i (1 : ℝ))) hdf
  simpa only [hζone hxW,hz,one_mul,zero_mul,add_zero] using hx

theorem cutoffH10_gradient_eq_on_one_ae
    (hΩ : IsOpen Ω) (ζ : 𝓓((⊤ : Opens (ℝ^n)), ℝ))
    (W : Set (ℝ^n)) (hW : IsOpen W)
    (hζone : EqOn ζ.toFun (fun _ => 1) W)
    (u : H¹₀(Ω)) :
    ∀ᵐ x ∂domainMeasure n Ω, x ∈ W →
      wkpGradientCLM (cutoffH10 hΩ ζ u).val x = wkpGradientCLM u.val x := by
  have hrows : ∀ᵐ x ∂domainMeasure n Ω, ∀ i : Fin n,
      x ∈ W → derivCoordCLM i (cutoffH10 hΩ ζ u) x = derivCoordCLM i u x :=
    ae_all_iff.mpr fun i => cutoffH10_coordinate_eq_on_one_ae hΩ ζ W hW hζone u i
  filter_upwards [gradientCLM_apply_ae (cutoffH10 hΩ ζ u),
    gradientCLM_apply_ae u,hrows] with x hc hu hr hxW
  ext i
  exact (hc i).trans ((hr i hxW).trans (hu i).symm)

theorem cutoffH10_nested_of_eq_one
    (hΩ : IsOpen Ω) (ζ ρ : 𝓓((⊤ : Opens (ℝ^n)), ℝ))
    (hζρ : ∀ x ∈ tsupport ρ.toFun, ζ.toFun x = 1) (u : H¹₀(Ω)) :
    cutoffH10 hΩ ρ (cutoffH10 hΩ ζ u) = cutoffH10 hΩ ρ u := by
  apply baseCoordCLM_injective hΩ
  apply Lp.ext
  filter_upwards [cutoffCLM_base_apply_ae (p := 2) ρ (cutoffH10 hΩ ζ u).val,
    cutoffCLM_base_apply_ae (p := 2) ζ u.val,
    cutoffCLM_base_apply_ae (p := 2) ρ u.val] with x hρζ hζ hρ
  change baseCoordCLM (cutoffH10 hΩ ρ (cutoffH10 hΩ ζ u)) x =
    ρ.toFun x * baseCoordCLM (cutoffH10 hΩ ζ u) x at hρζ
  change baseCoordCLM (cutoffH10 hΩ ζ u) x =
    ζ.toFun x * baseCoordCLM u x at hζ
  change baseCoordCLM (cutoffH10 hΩ ρ u) x =
    ρ.toFun x * baseCoordCLM u x at hρ
  rw [hρζ,hζ,hρ]
  by_cases hx : x ∈ tsupport ρ.toFun
  · rw [hζρ x hx,one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,zero_mul]

end SobolevSpace.GraphSpace
end
