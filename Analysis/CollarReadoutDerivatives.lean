module

public import CollarReadoutZeroTrace
public import PDE.Spaces.Sobolev.GraphSpace.Operators.Cutoff

/-! Literal first weak derivatives of the genuine H10 collar-localized state.
The product rule, actual zero extension and actual physical-domain restriction
prove the formula even when the observation window crosses the boundary.
No unknown derivative, gradient representation or commutator equation is supplied.
Author: Codex AI. Reuses pinned Apache-2.0 PDEAtlas
cutoff and zero-extension coordinate identities and Mathlib AE restriction. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.SuperquadraticSource

open Filter MeasureTheory Set TopologicalSpace
open WeightedCalderon.WeakProblem
open SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cutoffReadoutH1_singleDeriv
    (D : SmoothBoundedDomain (m+1)) (V : Set (Space (m+1))) (hV : IsOpen V)
    (ψ : Friedrichs.NativeTest (m+1)) (hψ : tsupport ψ.toFun ⊆ V)
    (I : E →L[ℝ] H¹(V)) (z : E) (i : Fin (m+1)) :
    ((cutoffReadoutH1 D V hV ψ hψ I z).val (singleDerivIndex (m+1) i) :
      Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => ψ.toFun x * (I z).val (singleDerivIndex (m+1) i) x +
          PDE.iteratedPartialDeriv [i] ψ.toFun x * wkpBaseCoordinateCLM (I z) x := by
  let C := cutoffH1ToH10 hV ψ hψ (I z)
  let U := ZeroTrace.zeroExtendH10 hV.measurableSet C
  have hext := ZeroTrace.zeroExtendH10_coordinate_apply_ae
    hV.measurableSet C (singleDerivIndex (m+1) i)
  have hc := cutoffCLM_singleDeriv_apply_ae (p := (2 : ENNReal)) ψ (I z) i
  have hcv : ∀ᵐ x ∂(volume : Measure (Space (m+1))), x ∈ V →
      (C : H¹(V)).val (singleDerivIndex (m+1) i) x =
        ψ.toFun x * (I z).val (singleDerivIndex (m+1) i) x +
          PDE.iteratedPartialDeriv [i] ψ.toFun x * wkpBaseCoordinateCLM (I z) x := by
    exact (ae_restrict_iff' hV.measurableSet).mp hc
  have hm : SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))) ≤
      (volume : Measure (Space (m+1))) := Measure.restrict_le_self
  have hextΩ := hext.filter_mono (MeasureTheory.ae_mono hm)
  have hcvΩ := hcv.filter_mono (MeasureTheory.ae_mono hm)
  have hr := restrictCLM_apply_ae (n := m+1) (k := 1) (p := (2 : ENNReal))
    D.carrier.isOpen.measurableSet (subset_univ (D.carrier : Set (Space (m+1))))
    U (singleDerivIndex (m+1) i)
  filter_upwards [hr,hextΩ,hcvΩ] with x hres he hc
  change (restrictCLM D.carrier.isOpen.measurableSet
    (subset_univ (D.carrier : Set (Space (m+1)))) U).val
      (singleDerivIndex (m+1) i) x = _
  rw [hres,he]
  by_cases hxV : x ∈ V
  · rw [indicator_of_mem hxV,hc hxV]
  · have hnot : x ∉ tsupport ψ.toFun := fun hs => hxV (hψ hs)
    have hzero : ψ.toFun x = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hd : PDE.iteratedPartialDeriv [i] ψ.toFun x = 0 := by
      simp only [PDE.iteratedPartialDeriv]
      unfold PDE.partialDeriv
      rw [fderiv_of_notMem_tsupport ℝ hnot]
      simp
    rw [indicator_of_notMem hxV,hzero,hd,zero_mul,zero_mul,add_zero]

theorem cutoffReadoutH10_singleDeriv
    (D : SmoothBoundedDomain (m+1)) (V : Set (Space (m+1))) (hV : IsOpen V)
    (ψ : Friedrichs.NativeTest (m+1)) (hψ : tsupport ψ.toFun ⊆ V)
    (e : SmoothTest D.carrier →ₗ[ℝ] E) (he : DenseRange e)
    (I : E →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (z : E) (i : Fin (m+1)) :
    (((cutoffReadoutH10 D V hV ψ hψ e he I hi z :
      H¹((D.carrier : Set (Space (m+1))))).val (singleDerivIndex (m+1) i)) :
      Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => ψ.toFun x * (I z).val (singleDerivIndex (m+1) i) x +
          PDE.iteratedPartialDeriv [i] ψ.toFun x * wkpBaseCoordinateCLM (I z) x :=
  cutoffReadoutH1_singleDeriv D V hV ψ hψ I z i

end WeightedCalderon.SuperquadraticSource
end
