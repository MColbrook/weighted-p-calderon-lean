module

public import CollarReadoutAgreement
public import PDE.Spaces.Sobolev.Approximation.Density.Global

/-! Nested genuine cutoff localizations equal the direct inner localization.
The conclusion is equality of actual bounded H10 operators, proved by
their true AE values and weak-derivative uniqueness. The outer cutoff
need only equal one on a region containing the inner support.
Author: Codex AI; PDEAtlas cutoff/uniqueness and
Mathlib continuous-linear composition are reused with attribution. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.SuperquadraticSource

open Filter MeasureTheory Set TopologicalSpace
open WeightedCalderon.WeakProblem
open SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cutoffReadoutH10_nested
    (D : SmoothBoundedDomain (m+1)) (V : Set (Space (m+1))) (hV : IsOpen V)
    (ζ : Friedrichs.NativeTest (m+1)) (hζ : tsupport ζ.toFun ⊆ V)
    (e : SmoothTest D.carrier →ₗ[ℝ] E) (he : DenseRange e)
    (I : E →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (W : Set (Space (m+1))) (hWV : W ⊆ V)
    (hζone : EqOn ζ.toFun (fun _ => 1) W)
    (ρ : Friedrichs.NativeTest (m+1)) (hρ : tsupport ρ.toFun ⊆ W) :
    (cutoffH10 D.carrier.isOpen ρ).comp
      (cutoffReadoutH10 D V hV ζ hζ e he I hi) =
      cutoffReadoutH10 D V hV ρ (hρ.trans hWV) e he I hi := by
  apply ContinuousLinearMap.ext
  intro z
  apply Subtype.ext
  apply WkpSpaceOn.ext_of_base_ae D.carrier.isOpen
  let U := cutoffReadoutH10 D V hV ζ hζ e he I hi z
  have hc := cutoffCLM_base_apply_ae (n := m+1) (p := 2)
    (Ω := (D.carrier : Set (Space (m+1)))) ρ U.val
  have ho := cutoffReadoutH10_base D V hV ζ hζ e he I hi z
  have hi' := cutoffReadoutH10_base D V hV ρ (hρ.trans hWV) e he I hi z
  filter_upwards [hc,ho,hi'] with x hx hox hix
  have hc' : wkpBaseCoordinateCLM (cutoffH10 D.carrier.isOpen ρ U).val x =
      ρ.toFun x * wkpBaseCoordinateCLM U.val x := by
    simpa only [wkpBaseCoordinateCLM_apply,cutoffH10_apply_coe] using hx
  change wkpBaseCoordinateCLM (cutoffH10 D.carrier.isOpen ρ U).val x =
    wkpBaseCoordinateCLM
      (cutoffReadoutH10 D V hV ρ (hρ.trans hWV) e he I hi z).val x
  calc
    _ = ρ.toFun x * wkpBaseCoordinateCLM U.val x := hc'
    _ = ρ.toFun x * (ζ.toFun x * wkpBaseCoordinateCLM (I z) x) :=
      congrArg (ρ.toFun x * ·) hox
    _ = ρ.toFun x * wkpBaseCoordinateCLM (I z) x := by
      by_cases hxW : x ∈ W
      · rw [hζone hxW,one_mul]
      · have hz : ρ.toFun x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hs => hxW (hρ hs))
        rw [hz,zero_mul,zero_mul]
    _ = _ := hix.symm

end WeightedCalderon.SuperquadraticSource
end
