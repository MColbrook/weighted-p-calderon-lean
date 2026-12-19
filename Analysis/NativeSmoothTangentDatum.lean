module

public import ChartDatumHessianCap
public import NativeFullNormalReference
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Genuine smooth tangential datum field and its actual native weak rows.
A smooth scalar datum constructs the transverse vector field with zero
normal coordinate. Actual Frechet calculus identifies every component
of its derivative. Native weak uniqueness identifies the same values and
Hessian rows for ANY actual H2 graph with that scalar base. Thus the
normal-reference field really equals r(x)+N(x)e_normal, and its datum
position rows are actual Dr, without a supplied representative or Hessian
certificate. Codex AI; attributed smooth-to-weak
uniqueness, actual native H2 reference reconstruction and Mathlib PiLp.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

def smoothTangentDatumField {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => if i=j then 0 else PDE.partialDeriv i f x)

theorem smoothTangentDatumField_contDiff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ ∞ f) (j : Fin n) :
    ContDiff ℝ ∞ (smoothTangentDatumField f j) := by
  apply (contDiff_piLp 2).2
  intro i
  by_cases hi : i=j
  · simpa only [smoothTangentDatumField,PiLp.toLp_apply,if_pos hi] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)))
  · simpa only [smoothTangentDatumField,PiLp.toLp_apply,if_neg hi,PDE.iteratedPartialDeriv] using
      PDE.contDiff_top_iteratedPartialDeriv hf [i]

theorem smoothTangentDatumField_fderiv_coordinate {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ ∞ f) (j : Fin n)
    (x v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (fderiv ℝ (smoothTangentDatumField f j) x v) i=
      if i=j then 0 else fderiv ℝ (PDE.partialDeriv i f) x v := by
  have hr := (smoothTangentDatumField_contDiff f hf j).differentiable (by simp) x
  have hd := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp x hr.hasFDerivAt
  change HasFDerivAt (fun y => smoothTangentDatumField f j y i) _ x at hd
  by_cases hi : i=j
  · have hfun : (fun y => smoothTangentDatumField f j y i)=fun _ => (0 : ℝ) := by
      funext y
      simp only [smoothTangentDatumField,PiLp.toLp_apply,if_pos hi]
    rw [hfun] at hd
    have heq := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v)
      (hd.unique (hasFDerivAt_const (0 : ℝ) x))
    simpa only [hi,ite_true,ContinuousLinearMap.comp_apply,EuclideanSpace.proj,
      ContinuousLinearMap.zero_apply] using! heq
  · have hfun : (fun y => smoothTangentDatumField f j y i)=PDE.partialDeriv i f := by
      funext y
      simp only [smoothTangentDatumField,PiLp.toLp_apply,if_neg hi]
    rw [hfun] at hd
    have hfi : ContDiff ℝ ∞ (PDE.partialDeriv i f) := by
      simpa only [PDE.iteratedPartialDeriv] using PDE.contDiff_top_iteratedPartialDeriv hf [i]
    have heq := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v)
      (hd.unique (hfi.differentiable (by simp) x).hasFDerivAt)
    simpa only [hi,ite_false,ContinuousLinearMap.comp_apply,EuclideanSpace.proj] using! heq

theorem native_smooth_tangent_datum_rows_ae {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ ∞ f)
    (H : WkpSpaceOn n 2 2 Ω)
    (hH : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
      EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω] f)
    (j : Fin n) :
    ∀ᵐ x ∂domainMeasure n Ω,∀ l i,
      nativeTangentDatumRow H j l i x=
        (fderiv ℝ (smoothTangentDatumField f j) x (EuclideanSpace.single l 1)) i := by
  have hbase (i : Fin n) :
      (wkpBaseCoordinateCLM (partialDerivCLM i H) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n Ω] PDE.partialDeriv i f := by
    rw [native_first_field_base_eq_lower_coordinate]
    exact wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn hΩ
      (lowerOrderCLM (by omega : 1 ≤ 2) H) ((hf.of_le (by simp)).contDiffOn) hH i
  have hrow (l i : Fin n) :
      ∀ᵐ x ∂domainMeasure n Ω,nativeTangentDatumRow H j l i x=
        (fderiv ℝ (smoothTangentDatumField f j) x (EuclideanSpace.single l 1)) i := by
    by_cases hi : i=j
    · filter_upwards [Lp.coeFn_zero ℝ 2 (domainMeasure n Ω)] with x hx
      rw [smoothTangentDatumField_fderiv_coordinate f hf j x _ i,if_pos hi]
      simpa only [nativeTangentDatumRow,hi,ite_true,hx,Pi.zero_apply]
    · have hfi : ContDiff ℝ ∞ (PDE.partialDeriv i f) := by
        simpa only [PDE.iteratedPartialDeriv] using PDE.contDiff_top_iteratedPartialDeriv hf [i]
      have hh := wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn hΩ (partialDerivCLM i H)
        ((hfi.of_le (by simp)).contDiffOn) (hbase i) l
      filter_upwards [hh] with x hx
      rw [smoothTangentDatumField_fderiv_coordinate f hf j x _ i,if_neg hi]
      simpa only [nativeTangentDatumRow,hi,ite_false,PDE.partialDeriv] using hx
  exact ae_all_iff.mpr fun l => ae_all_iff.mpr (hrow l)

theorem native_smooth_full_normal_reference_base_ae {n : ℕ}
    (D : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ ∞ f)
    (W H : WkpSpaceOn n 2 2 D)
    (hH : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
      EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n D] f)
    (j : Fin n) :
    ((nativeH1NormalReferenceField D W H j).val (baseIndex n 1) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n D] fun x => smoothTangentDatumField f j x+
        wkpBaseCoordinateCLM (partialDerivCLM j (W+H)) x • EuclideanSpace.single j 1 := by
  have hbase (i : Fin n) :
      (wkpBaseCoordinateCLM (partialDerivCLM i H) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n D] PDE.partialDeriv i f := by
    rw [native_first_field_base_eq_lower_coordinate]
    exact wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn D.isOpen
      (lowerOrderCLM (by omega : 1 ≤ 2) H) ((hf.of_le (by simp)).contDiffOn) hH i
  filter_upwards [nativeH1NormalReferenceField_fullNormal_coordinate_ae D W H j (baseIndex n 1),
    ae_all_iff.mpr hbase] with x hx hb
  rw [hx]
  apply PiLp.ext
  intro i
  by_cases hi : i=j
  · subst i
    simp only [smoothTangentDatumField,PiLp.toLp_apply,ite_true,PiLp.add_apply,
      PiLp.smul_apply,smul_eq_mul,PiLp.single_apply,ite_true,zero_add,add_zero,mul_one] <;> rfl
  · simp only [smoothTangentDatumField,PiLp.toLp_apply,hi,Ne.symm hi,ite_false,PiLp.add_apply,
      PiLp.smul_apply,smul_eq_mul,PiLp.single_apply,zero_add,add_zero,mul_zero]
    exact hb i

end WeightedCalderon.CriticalRegularity
