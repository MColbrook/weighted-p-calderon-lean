module

public import BoundaryTruncationZeroExtension

/-! True whole-ball coordinates of the boundary truncation zero extension.
The cutoff is genuinely one on the observed open set, so its actual
classical differential vanishes there. Whole-space AE weak-coordinate
formulas are proved by gluing the original-domain and exterior identities.
Inside an observed ball they are the literal positive-part weak derivative
and zero outside the actual domain. No equation for the zero extension
across the boundary, and no continuity of the H1 state, is asserted.
Author: Codex AI. Reuse: pinned PDEAtlas actual
zero-extension weak coordinates and Mathlib local Frechet uniqueness. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ENNReal InnerProductSpace Sobolev Distributions Topology

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

 theorem smoothTest_partial_zero_on_eq_one {n : ℕ}
    (η : SmoothTest (⊤ : Opens (Space n))) (O : Set (Space n)) (hO : IsOpen O)
    (hone : ∀ x∈O,η x=1) (x : Space n) (hx : x∈O) (i : Fin n) :
    PDE.iteratedPartialDeriv [i] η.toFun x=0 := by
  have hnear : η.toFun =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact hone y hy
  have hc : HasFDerivAt (fun _ : Space n ↦ (1 : ℝ)) (0 : Space n →L[ℝ] ℝ) x :=
    hasFDerivAt_const _ _
  have hd : HasFDerivAt η.toFun (0 : Space n →L[ℝ] ℝ) x := hc.congr_of_eventuallyEq hnear
  change fderiv ℝ η.toFun x (EuclideanSpace.single i 1)=0
  rw [hd.fderiv]
  rfl

 theorem boundaryUpperZeroExtension_base_ae {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) (k : ℝ)
    (η : SmoothTest (⊤ : Opens (Space (m+1))))
    (ht : ∀ᵐ x ∂surfaceMeasure (D.carrier : Set (Space (m+1))),
      x∈tsupport η.toFun → boundaryNativeTrace D U x≤k) :
    baseRepresentative (boundaryUpperZeroExtension D U k η ht)=ᵐ[volume]
      (D.carrier : Set (Space (m+1))).indicator
        (fun x ↦ η x*max (wkpBaseCoordinateCLM U x-k) 0) := by
  have hi : ∀ᵐ x ∂volume,x∈(D.carrier : Set (Space (m+1))) →
      baseRepresentative (boundaryUpperZeroExtension D U k η ht) x=
        η x*max (wkpBaseCoordinateCLM U x-k) 0 := by
    apply (ae_restrict_iff' D.carrier.isOpen.measurableSet).mp
    simpa only [SobolevSpace.domainMeasure,Filter.EventuallyEq] using boundaryUpperZeroExtension_base_ae_on D U k η ht
  filter_upwards [hi,boundaryUpperZeroExtension_coordinate_zero_off D U k η ht (baseIndex (m+1) 1)]
    with x hx hz
  by_cases hd : x∈(D.carrier : Set (Space (m+1)))
  · simpa only [indicator_of_mem hd] using hx hd
  · have hb : baseRepresentative (boundaryUpperZeroExtension D U k η ht) x=0 := hz hd
    simpa only [indicator_of_notMem hd] using hb

 theorem boundaryUpperZeroExtension_derivative_ae {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) (k : ℝ)
    (η : SmoothTest (⊤ : Opens (Space (m+1))))
    (ht : ∀ᵐ x ∂surfaceMeasure (D.carrier : Set (Space (m+1))),
      x∈tsupport η.toFun → boundaryNativeTrace D U x≤k) (i : Fin (m+1)) :
    (wkpCoordinateCLM (singleDerivIndex (m+1) i) (boundaryUpperZeroExtension D U k η ht) :
      Space (m+1) → ℝ)=ᵐ[volume]
      (D.carrier : Set (Space (m+1))).indicator (fun x ↦
        η x*(if k<wkpBaseCoordinateCLM U x then wkpCoordinateCLM (singleDerivIndex (m+1) i) U x else 0)+
          PDE.iteratedPartialDeriv [i] η.toFun x*max (wkpBaseCoordinateCLM U x-k) 0) := by
  have hi : ∀ᵐ x ∂volume,x∈(D.carrier : Set (Space (m+1))) →
      wkpCoordinateCLM (singleDerivIndex (m+1) i) (boundaryUpperZeroExtension D U k η ht) x=
        η x*(if k<wkpBaseCoordinateCLM U x then wkpCoordinateCLM (singleDerivIndex (m+1) i) U x else 0)+
          PDE.iteratedPartialDeriv [i] η.toFun x*max (wkpBaseCoordinateCLM U x-k) 0 := by
    apply (ae_restrict_iff' D.carrier.isOpen.measurableSet).mp
    simpa only [SobolevSpace.domainMeasure,Filter.EventuallyEq] using boundaryUpperZeroExtension_derivative_ae_on D U k η ht i
  filter_upwards [hi,boundaryUpperZeroExtension_coordinate_zero_off D U k η ht
    (singleDerivIndex (m+1) i)] with x hx hz
  by_cases hd : x∈(D.carrier : Set (Space (m+1)))
  · simpa only [indicator_of_mem hd] using hx hd
  · simpa only [indicator_of_notMem hd] using hz hd

 theorem boundaryUpperZeroExtension_base_ae_on_ball {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) (k : ℝ)
    (η : SmoothTest (⊤ : Opens (Space (m+1))))
    (ht : ∀ᵐ x ∂surfaceMeasure (D.carrier : Set (Space (m+1))),
      x∈tsupport η.toFun → boundaryNativeTrace D U x≤k)
    (P : Space (m+1)) (R : ℝ) (hone : ∀ x∈ball P R,η x=1) :
    baseRepresentative (boundaryUpperZeroExtension D U k η ht)=ᵐ[volume.restrict (ball P R)]
      (D.carrier : Set (Space (m+1))).indicator (fun x ↦ max (wkpBaseCoordinateCLM U x-k) 0) := by
  filter_upwards [(boundaryUpperZeroExtension_base_ae D U k η ht).filter_mono
    (ae_mono Measure.restrict_le_self),ae_restrict_mem isOpen_ball.measurableSet] with x hx hb
  rw [hx]
  by_cases hd : x∈(D.carrier : Set (Space (m+1)))
  · rw [indicator_of_mem hd,indicator_of_mem hd,hone x hb,one_mul]
  · rw [indicator_of_notMem hd,indicator_of_notMem hd]

 theorem boundaryUpperZeroExtension_derivative_ae_on_ball {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) (k : ℝ)
    (η : SmoothTest (⊤ : Opens (Space (m+1))))
    (ht : ∀ᵐ x ∂surfaceMeasure (D.carrier : Set (Space (m+1))),
      x∈tsupport η.toFun → boundaryNativeTrace D U x≤k)
    (P : Space (m+1)) (R : ℝ) (hone : ∀ x∈ball P R,η x=1) (i : Fin (m+1)) :
    (wkpCoordinateCLM (singleDerivIndex (m+1) i) (boundaryUpperZeroExtension D U k η ht) :
      Space (m+1) → ℝ)=ᵐ[volume.restrict (ball P R)]
      (D.carrier : Set (Space (m+1))).indicator (fun x ↦
        if k<wkpBaseCoordinateCLM U x then wkpCoordinateCLM (singleDerivIndex (m+1) i) U x else 0) := by
  filter_upwards [(boundaryUpperZeroExtension_derivative_ae D U k η ht i).filter_mono
    (ae_mono Measure.restrict_le_self),ae_restrict_mem isOpen_ball.measurableSet] with x hx hb
  rw [hx]
  by_cases hd : x∈(D.carrier : Set (Space (m+1)))
  · rw [indicator_of_mem hd,indicator_of_mem hd,hone x hb,
      smoothTest_partial_zero_on_eq_one η (ball P R) isOpen_ball hone x hb i,
      one_mul,zero_mul,add_zero]
  · rw [indicator_of_notMem hd,indicator_of_notMem hd]

end WeightedCalderon.WeakProblem
