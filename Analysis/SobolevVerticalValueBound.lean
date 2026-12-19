module
public import VerticalPrimitiveValueBound
public import PDE.Spaces.Sobolev.Calculus.Slicing.ACL
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! Actual Sobolev vertical value control from the true weak normal derivative.
The pinned, proved ACL theorem is applied to an ACTUAL global W1,1 graph.
Actual below-plane equality to the smooth datum supplies the boundary anchor,
then actual normal derivative bounds are integrated on every positive segment.
The measure-preserving coordinate split and genuine Fubini transfer the result
back to the actual Sobolev base representative. No continuous unknown, classical
normal derivative or boundary trace certificate is an input.
Reuse: PDEAtlas Team Apache-2.0 ACL, canonical primitive and exact coordinate
volume equivalence at 5667695a5658fd715b2b0066e961f33fe056b258; Mathlib Fubini.
New assembly: Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Slices
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false

theorem coordinate_volume_ae_pullback {m : ℕ} (i : Fin (m+1))
    {P : EuclideanSpace ℝ (Fin (m+1)) → Prop} (hP : ∀ᵐ x ∂volume,P x) :
    ∀ᵐ p ∂((volume : Measure (EuclideanSpace ℝ (Fin m))).prod volume),
      P (joinCoordinate i p) := by
  have hmp : MeasurePreserving (coordinateMeasurableEquiv i).symm
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).prod volume)
      (volume : Measure (EuclideanSpace ℝ (Fin (m+1)))) := by
    simpa only [Measure.volume_eq_prod] using
      MeasurePreserving.symm (coordinateMeasurableEquiv i)
        (measurePreserving_coordinateMeasurableEquiv i)
  simpa only [coordinateMeasurableEquiv_symm_apply] using hmp.quasiMeasurePreserving.ae hP

theorem ae_coordinateACL_value_error_from_below_and_normal_bound {m : ℕ}
    (i : Fin (m+1)) (U : WkpSpaceOn (m+1) 1 1 Set.univ)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : Continuous f)
    (S : Set (EuclideanSpace ℝ (Fin m))) (M T : ℝ) (hM : 0≤M) (hT : 0<T)
    (hbelow : ∀ᵐ x ∂volume,x i<0 → wkpBaseCoordinateCLM U x=f x)
    (hcap : ∀ᵐ x ∂volume,
      (splitCoordinate i x).1∈S ∧ 0<x i ∧ x i≤T →
        |wkpCoordinateCLM (singleDerivIndex (m+1) i) U x|≤M) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin m),y∈S →
      ∀ t : ℝ,t∈Icc 0 T →
        |coordinateACLRepresentative i U y t-f (joinCoordinate i (y,0))|≤M*t := by
  have hbelowLines := Measure.ae_ae_of_ae_prod (coordinate_volume_ae_pullback i hbelow)
  have hcapLines := Measure.ae_ae_of_ae_prod (coordinate_volume_ae_pullback i hcap)
  filter_upwards [ae_coordinateSlice_acl i U,hbelowLines,hcapLines] with y hy hb hc hyS t ht
  have hfSlice : Continuous (coordinateSlice i f y) :=
    (coordinateSlice_product_continuous i hf).comp (continuous_const.prodMk continuous_id)
  have hbSlice : ∀ᵐ s ∂volume,s<0 → coordinateBaseSlice i U y s=coordinateSlice i f y s := by
    simpa only [joinCoordinate_apply_same,coordinateBaseSlice,coordinateSlice] using hb
  have hcSlice : ∀ᵐ s ∂volume,s∈Ioc 0 t → |coordinateWeakDerivativeSlice i U y s|≤M := by
    filter_upwards [hc] with s hs hsI
    apply hs
    simpa only [split_joinCoordinate,Prod.fst,joinCoordinate_apply_same] using
      And.intro hyS (And.intro hsI.1 (hsI.2.trans ht.2))
  exact lineRepresentative_value_error_of_ae_below_and_derivative_bound
    (coordinateBaseSlice i U y) (coordinateWeakDerivativeSlice i U y)
    (coordinateSlice i f y) M t hy.2.1 hfSlice hy.2.2 hbSlice hM ht.1 hcSlice

theorem actual_global_sobolev_vertical_value_bound {m : ℕ}
    (i : Fin (m+1)) (U : WkpSpaceOn (m+1) 1 1 Set.univ)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : Continuous f)
    (S : Set (EuclideanSpace ℝ (Fin m))) (hS : MeasurableSet S)
    (M T : ℝ) (hM : 0≤M) (hT : 0<T)
    (hbelow : ∀ᵐ x ∂volume,x i<0 → wkpBaseCoordinateCLM U x=f x)
    (hcap : ∀ᵐ x ∂volume,
      (splitCoordinate i x).1∈S ∧ 0<x i ∧ x i≤T →
        |wkpCoordinateCLM (singleDerivIndex (m+1) i) U x|≤M) :
    ∀ᵐ x ∂volume,
      (splitCoordinate i x).1∈S ∧ 0<x i ∧ x i≤T →
        |wkpBaseCoordinateCLM U x-f (joinCoordinate i ((splitCoordinate i x).1,0))|≤M*x i := by
  let Pred : EuclideanSpace ℝ (Fin m)×ℝ → Prop := fun p =>
    p.1∈S ∧ 0<p.2 ∧ p.2≤T →
      |wkpBaseCoordinateCLM U (joinCoordinate i p)-f (joinCoordinate i (p.1,0))|≤M*p.2
  have hJoin : Measurable (fun p : EuclideanSpace ℝ (Fin m)×ℝ => joinCoordinate i p) :=
    (coordinateContinuousLinearEquiv i).symm.continuous.measurable
  have hJoin0 : Measurable (fun p : EuclideanSpace ℝ (Fin m)×ℝ => joinCoordinate i (p.1,0)) :=
    hJoin.comp (measurable_fst.prodMk measurable_const)
  have hBound : MeasurableSet {p : EuclideanSpace ℝ (Fin m)×ℝ |
      |wkpBaseCoordinateCLM U (joinCoordinate i p)-f (joinCoordinate i (p.1,0))|≤M*p.2} :=
    by
      simpa only [Real.norm_eq_abs,Function.comp_apply,Pi.sub_apply,Pi.mul_apply] using
        measurableSet_le
          ((((Lp.stronglyMeasurable (wkpBaseCoordinateCLM U)).measurable.comp hJoin).sub
            (hf.measurable.comp hJoin0)).norm)
          (measurable_const.mul measurable_snd)
  have hPrem : MeasurableSet {p : EuclideanSpace ℝ (Fin m)×ℝ | p.1∈S ∧ 0<p.2 ∧ p.2≤T} :=
    (hS.preimage measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  have hPred : MeasurableSet {p | Pred p} := by
    convert hPrem.compl.union hBound using 1
    ext p
    simp only [Pred,Set.mem_setOf_eq,Set.mem_union,Set.mem_compl_iff,imp_iff_not_or]
  have hLines := ae_coordinateACL_value_error_from_below_and_normal_bound
    i U f hf S M T hM hT hbelow hcap
  have hAEAE : ∀ᵐ y : EuclideanSpace ℝ (Fin m),∀ᵐ t ∂volume,Pred (y,t) := by
    filter_upwards [hLines,ae_coordinateACLRepresentative_eq i U] with y hy heq
    filter_upwards [heq] with t ht hmem
    change |wkpBaseCoordinateCLM U (joinCoordinate i (y,t))-f (joinCoordinate i (y,0))|≤M*t
    rw [←show coordinateACLRepresentative i U y t=
      wkpBaseCoordinateCLM U (joinCoordinate i (y,t)) from ht]
    exact hy hmem.1 t ⟨hmem.2.1.le,hmem.2.2⟩
  have hProd := (Measure.ae_prod_iff_ae_ae hPred).mpr hAEAE
  have hPull := (measurePreserving_coordinateMeasurableEquiv i).quasiMeasurePreserving.ae hProd
  simpa only [Pred,coordinateMeasurableEquiv_apply,join_splitCoordinate,splitCoordinate_snd] using hPull

end WeightedCalderon.CriticalRegularity
