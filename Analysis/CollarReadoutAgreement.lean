module

public import CollarReadoutDerivatives

/-! The genuine boundary-crossing H10 localization agrees with its actual local
H1 reading wherever the outer cutoff is identically one. Both the value and
the true weak gradient are derived from proved AE product coordinates.
No gradient agreement or regularity witness is supplied.
Reuse: PDEAtlas actual graph gradients/cutoffs and Mathlib germ derivatives.
Author: Codex AI. -/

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

theorem cutoffReadoutH10_base_eq_on_one
    (D : SmoothBoundedDomain (m+1)) (V : Set (Space (m+1))) (hV : IsOpen V)
    (ζ : Friedrichs.NativeTest (m+1)) (hζ : tsupport ζ.toFun ⊆ V)
    (e : SmoothTest D.carrier →ₗ[ℝ] E) (he : DenseRange e)
    (I : E →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (W : Set (Space (m+1))) (hζone : EqOn ζ.toFun (fun _ => 1) W)
    (z : E) :
    ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      x ∈ W →
        wkpBaseCoordinateCLM (cutoffReadoutH10 D V hV ζ hζ e he I hi z).val x =
          wkpBaseCoordinateCLM (I z) x := by
  filter_upwards [cutoffReadoutH10_base D V hV ζ hζ e he I hi z] with x hx hxW
  rw [hx,hζone hxW,one_mul]

theorem cutoffReadoutH10_gradient_eq_on_one
    (D : SmoothBoundedDomain (m+1)) (V : Set (Space (m+1))) (hV : IsOpen V)
    (ζ : Friedrichs.NativeTest (m+1)) (hζ : tsupport ζ.toFun ⊆ V)
    (e : SmoothTest D.carrier →ₗ[ℝ] E) (he : DenseRange e)
    (I : E →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (W : Set (Space (m+1))) (hW : IsOpen W) (hWV : W ⊆ V)
    (hζone : EqOn ζ.toFun (fun _ => 1) W) (z : E) :
    ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      x ∈ W →
        wkpGradientCLM (cutoffReadoutH10 D V hV ζ hζ e he I hi z).val x =
          wkpGradientCLM (I z) x := by
  let U := cutoffReadoutH10 D V hV ζ hζ e he I hi z
  have hd : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))), ∀ i : Fin (m+1),
      U.val.val (singleDerivIndex (m+1) i) x =
        ζ.toFun x * (I z).val (singleDerivIndex (m+1) i) x +
          PDE.iteratedPartialDeriv [i] ζ.toFun x * wkpBaseCoordinateCLM (I z) x :=
    ae_all_iff.mpr fun i => cutoffReadoutH10_singleDeriv D V hV ζ hζ e he I hi z i
  have hI : ∀ᵐ x ∂(volume : Measure (Space (m+1))), x ∈ V →
      ∀ i : Fin (m+1),
        (wkpGradientCLM (I z) x) i = (I z).val (singleDerivIndex (m+1) i) x :=
    (ae_restrict_iff' hV.measurableSet).mp (wkpGradientCLM_apply_ae (I z))
  have hIΩ := hI.filter_mono
    (MeasureTheory.ae_mono (Measure.restrict_le_self :
      SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))) ≤ volume))
  filter_upwards [hd,wkpGradientCLM_apply_ae U.val,hIΩ] with x hx hU hIx hxW
  ext i
  change (wkpGradientCLM U.val x) i = (wkpGradientCLM (I z) x) i
  rw [hU i,hx i,hIx (hWV hxW) i,hζone hxW,one_mul]
  have hconst := hζone.eventuallyEq_of_mem (hW.mem_nhds hxW)
  have hz : PDE.iteratedPartialDeriv [i] ζ.toFun x = 0 := by
    simp only [PDE.iteratedPartialDeriv]
    unfold PDE.partialDeriv
    rw [hconst.fderiv_eq]
    simp
  rw [hz,zero_mul,add_zero]

end WeightedCalderon.SuperquadraticSource
end
