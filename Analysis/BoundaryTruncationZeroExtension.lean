module

public import BoundaryTraceOrder
public import BoundaryUpperEquation
public import PDE.Spaces.Sobolev.Boundary.ZeroTrace.WkpExtensionByZero

/-! Actual zero extension of a trace-admissible boundary truncation.
The true closure-defined H10 element is constructed from the AE Sobolev
trace order. Its zero extension is a genuine whole-space H1 graph with
actual weak-coordinate identities inside the original domain and zero
coordinates outside it. This does NOT claim that the zero extension
satisfies the original PDE across the physical boundary.
Author: Codex AI. Reuse: pinned PDEAtlas Team,
Apache-2.0, WkpExtensionByZero.lean, actual trace kernel and positive-part
chain rule. No extension or derivative certificate is an input. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.ZeroTrace
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

 def boundaryUpperZeroExtension {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) (k : ℝ)
    (η : SmoothTest (⊤ : Opens (Space (m+1))))
    (ht : ∀ᵐ x ∂surfaceMeasure (D.carrier : Set (Space (m+1))),
      x∈tsupport (η : Space (m+1) → ℝ) → boundaryNativeTrace D U x≤k) :
    WkpSpaceOn (m+1) 1 2 (Set.univ : Set (Space (m+1))) :=
  zeroExtendWkp0 D.carrier.isOpen.measurableSet
    (⟨cutoffCLM η (boundaryUpperState D U k),
      boundary_cutoff_upperState_mem_H10_of_trace_bound D U k η ht⟩ :
        H¹₀((D.carrier : Set (Space (m+1)))))

 theorem boundaryUpperZeroExtension_base_ae_on {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) (k : ℝ)
    (η : SmoothTest (⊤ : Opens (Space (m+1))))
    (ht : ∀ᵐ x ∂surfaceMeasure (D.carrier : Set (Space (m+1))),
      x∈tsupport (η : Space (m+1) → ℝ) → boundaryNativeTrace D U x≤k) :
    baseRepresentative (boundaryUpperZeroExtension D U k η ht)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x ↦ η x*max (wkpBaseCoordinateCLM U x-k) 0 := by
  let v : H¹₀((D.carrier : Set (Space (m+1)))) :=
    ⟨cutoffCLM η (boundaryUpperState D U k),
      boundary_cutoff_upperState_mem_H10_of_trace_bound D U k η ht⟩
  have he := zeroExtendWkp0_coordinate_ae_on D.carrier.isOpen.measurableSet v (baseIndex (m+1) 1)
  filter_upwards [he,cutoffCLM_base_apply_ae η (boundaryUpperState D U k),
    boundaryUpperState_base_ae D U k] with x hx hc hu
  exact hx.trans (hc.trans (congrArg (η x * ·) hu))

 theorem boundaryUpperZeroExtension_derivative_ae_on {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) (k : ℝ)
    (η : SmoothTest (⊤ : Opens (Space (m+1))))
    (ht : ∀ᵐ x ∂surfaceMeasure (D.carrier : Set (Space (m+1))),
      x∈tsupport (η : Space (m+1) → ℝ) → boundaryNativeTrace D U x≤k) (i : Fin (m+1)) :
    (wkpCoordinateCLM (singleDerivIndex (m+1) i) (boundaryUpperZeroExtension D U k η ht) :
      Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x ↦ η x*(if k<wkpBaseCoordinateCLM U x then
          wkpCoordinateCLM (singleDerivIndex (m+1) i) U x else 0)+
          PDE.iteratedPartialDeriv [i] η.toFun x*max (wkpBaseCoordinateCLM U x-k) 0 := by
  let v : H¹₀((D.carrier : Set (Space (m+1)))) :=
    ⟨cutoffCLM η (boundaryUpperState D U k),
      boundary_cutoff_upperState_mem_H10_of_trace_bound D U k η ht⟩
  have he := zeroExtendWkp0_coordinate_ae_on D.carrier.isOpen.measurableSet v (singleDerivIndex (m+1) i)
  filter_upwards [he,cutoffCLM_singleDeriv_apply_ae η (boundaryUpperState D U k) i,
    boundaryUpperState_derivative_ae D U k i,boundaryUpperState_base_ae D U k]
    with x hx hc hd hb
  exact hx.trans (hc.trans (congrArg₂ (·+·)
    (congrArg (η x * ·) hd)
    (congrArg (PDE.iteratedPartialDeriv [i] η.toFun x * ·) hb)))

 theorem boundaryUpperZeroExtension_coordinate_zero_off {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) (k : ℝ)
    (η : SmoothTest (⊤ : Opens (Space (m+1))))
    (ht : ∀ᵐ x ∂surfaceMeasure (D.carrier : Set (Space (m+1))),
      x∈tsupport (η : Space (m+1) → ℝ) → boundaryNativeTrace D U x≤k)
    (a : DerivIndex (m+1) 1) :
    ∀ᵐ x ∂volume,x∉(D.carrier : Set (Space (m+1))) →
      wkpCoordinateCLM a (boundaryUpperZeroExtension D U k η ht) x=0 := by
  exact zeroExtendWkp0_coordinate_ae_eq_zero D.carrier.isOpen.measurableSet _ a

 theorem norm_boundaryUpperZeroExtension {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) (k : ℝ)
    (η : SmoothTest (⊤ : Opens (Space (m+1))))
    (ht : ∀ᵐ x ∂surfaceMeasure (D.carrier : Set (Space (m+1))),
      x∈tsupport (η : Space (m+1) → ℝ) → boundaryNativeTrace D U x≤k) :
    ‖boundaryUpperZeroExtension D U k η ht‖=‖cutoffCLM η (boundaryUpperState D U k)‖ := by
  exact norm_zeroExtendWkp0 D.carrier.isOpen.measurableSet _

end WeightedCalderon.WeakProblem
