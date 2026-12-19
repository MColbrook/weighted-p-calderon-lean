module

public import CutoffCommutatorDensity

/-! A true L2 load vanishing on the cutoff window acts as zero on every
actual cutoffH10 test. Both the localized base and the outside-window
zero germ are proved, so no support/integral certificate is supplied.
Reuse: pinned Apache-2.0 PDEAtlas load/cutoff maps and Mathlib L2 pairing.
Author: Codex AI. -/

@[expose] public section
noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Distributions Sobolev ENNReal

namespace SobolevSpace.GraphSpace

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {Ω : Set (ℝ^n)}

theorem cutoff_load_eq_zero
    (hΩ : IsOpen Ω) (V : Set (ℝ^n))
    (ρ : 𝓓((⊤ : Opens (ℝ^n)), ℝ)) (hρ : tsupport ρ.toFun ⊆ V)
    (F : DerivLp n 2 Ω)
    (hF : ∀ᵐ x ∂domainMeasure n Ω, x ∈ V → F x = 0)
    (v : H¹₀(Ω)) :
    loadFunctional F (cutoffH10 hΩ ρ v) = 0 := by
  have hb : (baseCoordCLM (cutoffH10 hΩ ρ v) : ℝ^n → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => ρ.toFun x * baseCoordCLM v x := by
    rw [baseCoordCLM_cutoffH10]
    filter_upwards [Lp.coeFn_lpSMul (r := 2)
      (testFunctionLpTop (n := n) (Ω := Ω) ρ) (baseCoordCLM v),
      testFunctionLpTop_apply_ae (n := n) (Ω := Ω) ρ] with x hx hρx
    rw [hx,Pi.smul_apply',hρx,smul_eq_mul]
  rw [loadFunctional_apply,L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hb,hF] with x hx hFx
  change _ = (0 : ℝ)
  rw [hx]
  by_cases hxV : x ∈ V
  · rw [hFx hxV,inner_zero_left]
  · have hz : ρ.toFun x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hs => hxV (hρ hs))
    rw [hz,zero_mul,inner_zero_right]

end SobolevSpace.GraphSpace
