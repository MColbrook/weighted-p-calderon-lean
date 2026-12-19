module

public import SupportedH10Sobolev
public import PDE.Spaces.Sobolev.Extension.HalfSpace.FirstOrder.Operator
public import PDE.Spaces.Sobolev.Boundary.ZeroTrace.FiniteExponent

/-! Radius-correct Sobolev gain for boundary H1 states WITHOUT zero trace.
The genuine native even reflection is a whole-space H1 graph. Its true
first weak rows are even tangentially and odd normally, giving exactly
twice the squared gradient norm. A boundary-centered ball is preserved
by the real reflection, so actual scalar support yields the genuine
supported whole-space Sobolev inequality. No reflected PDE, H10 premise
on the halfspace state, trace bound or boundary continuity is assumed.
This is the no-trace gain needed by the genuine all-H1 normal equation.
Reuse pinned PDEAtlas Team Apache-2.0 actual even/odd reflection weak
extension and exact L2 norm identities, plus the independently checked
supported-H10 scaled Sobolev proof. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.MeanScaling
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

def nativeEvenH1 {n : ℕ} [Fact (0 < n)]
    (U : WkpSpaceOn n 1 2 (HalfSpace.upper n)) :
    WkpSpaceOn n 1 2 (univ : Set (EuclideanSpace ℝ (Fin n))) :=
  SobolevSpace.Extension.GraphSpace.HalfSpace.extendCLM (n := n) (p := 2) U

theorem nativeEvenH1_base {n : ℕ} [Fact (0 < n)]
    (U : WkpSpaceOn n 1 2 (HalfSpace.upper n)) :
    wkpBaseCoordinateCLM (nativeEvenH1 U)=HalfSpace.evenExtendLp (n := n) (p := 2) (wkpBaseCoordinateCLM U) := by
  change SobolevSpace.Extension.GraphSpace.HalfSpace.extendAmbient
    (n := n) (p := 2) U.val (baseIndex n 1)=_
  simp only [SobolevSpace.Extension.GraphSpace.HalfSpace.extendAmbient_apply,
    SobolevSpace.Extension.GraphSpace.HalfSpace.extendLpAt,firstOrderRows_baseIndex,wkpBaseCoordinateCLM_apply]

theorem nativeEvenH1_gradient_norm_sq {n : ℕ} [Fact (0 < n)]
    (U : WkpSpaceOn n 1 2 (HalfSpace.upper n)) :
    ‖wkpGradientCLM (nativeEvenH1 U)‖^2=2*‖wkpGradientCLM U‖^2 := by
  have hcoord (i : Fin n) : wkpCoordinateCLM (singleDerivIndex n i) (nativeEvenH1 U)=
      if i=PDE.Common.lastIndex (n := n) then HalfSpace.oddExtendLp (n := n) (p := 2) (wkpCoordinateCLM (singleDerivIndex n i) U)
      else HalfSpace.evenExtendLp (n := n) (p := 2) (wkpCoordinateCLM (singleDerivIndex n i) U) := by
    change SobolevSpace.Extension.GraphSpace.HalfSpace.extendAmbient
      (n := n) (p := 2) U.val (singleDerivIndex n i)=_
    by_cases hi : i=PDE.Common.lastIndex (n := n) <;>
      simp only [SobolevSpace.Extension.GraphSpace.HalfSpace.extendAmbient_apply,
      SobolevSpace.Extension.GraphSpace.HalfSpace.extendLpAt,firstOrderRows_singleDerivIndex,
      wkpCoordinateCLM_apply,hi,ite_true,ite_false]
  have hz : ‖wkpGradientCLM (nativeEvenH1 U)‖^2=
      ∑ i : Fin n,‖wkpCoordinateCLM (singleDerivIndex n i) (nativeEvenH1 U)‖^2 := Lp.norm_euclideanTuple_sq _
  have hu : ‖wkpGradientCLM U‖^2=∑ i : Fin n,‖wkpCoordinateCLM (singleDerivIndex n i) U‖^2 :=
    Lp.norm_euclideanTuple_sq _
  rw [hz,hu,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hcoord]
  split_ifs
  · exact HalfSpace.norm_oddExtendLp_sq (n := n) _
  · exact HalfSpace.norm_evenExtendLp_sq (n := n) _

theorem nativeEvenH1_supported_ball {n : ℕ} [Fact (0 < n)]
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n) (R : ℝ)
    (U : WkpSpaceOn n 1 2 (HalfSpace.upper n))
    (hzero : ∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),x∉ball P R → wkpBaseCoordinateCLM U x=0) :
    ∀ᵐ x ∂volume,x∉ball P R → wkpBaseCoordinateCLM (nativeEvenH1 U) x=0 := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := (ball P R).indicator (wkpBaseCoordinateCLM U)
  have hf : (wkpBaseCoordinateCLM U : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)] f := by
    filter_upwards [hzero] with x hx
    by_cases h : x ∈ ball P R
    · exact (indicator_of_mem h _).symm
    · exact (hx h).trans (indicator_of_notMem h _).symm
  rw [nativeEvenH1_base]
  filter_upwards [HalfSpace.evenExtendLp_apply_ae_piecewise_of_ae_eq (n := n) (p := 2) (wkpBaseCoordinateCLM U) f hf]
    with x hx hxb
  rw [hx]
  have href : HalfSpace.reflect n x ∉ ball P R := by
    intro hr
    apply hxb
    have he : dist (HalfSpace.reflect n x) P=dist x P := by
      rw [dist_comm,dist_eq_norm,HalfSpace.norm_sub_reflect_eq_of_mem_boundary n x hP,
        ← dist_eq_norm,dist_comm]
    exact mem_ball.mpr (he ▸ mem_ball.mp hr)
  split_ifs <;> exact indicator_of_notMem (by assumption) _

theorem exists_halfspace_supported_H1_scaled_sobolev {n : ℕ} [Fact (0 < n)]
    {q : ENNReal} (hq2 : 2≤q)
    (hq : q≤(if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal)) :
    ∃ C : ℝ,0 < C ∧ ∀ (P : EuclideanSpace ℝ (Fin n)),P ∈ HalfSpace.boundary n →
      ∀ (R : ℝ),0 < R →∀ U : WkpSpaceOn n 1 2 (HalfSpace.upper n),
      (∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),x∉ball P R → wkpBaseCoordinateCLM U x=0) →
      MemLp (wkpBaseCoordinateCLM U) q (domainMeasure n (HalfSpace.upper n)) ∧
      normFactor n (2*R) q*(eLpNorm (wkpBaseCoordinateCLM U) q (domainMeasure n (HalfSpace.upper n))).toReal≤
        C*normFactor n (2*R) 2*((2*R)*‖wkpGradientCLM U‖) := by
  obtain ⟨C,hC,hSob⟩ := exists_supported_H10_scaled_sobolev (n := n) hq2 hq
  refine ⟨2*C,by positivity,?_⟩
  intro P hP R hR U hzero
  let Z := nativeEvenH1 U
  have hZtrace : Z ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    SobolevSpace.GraphSpace.wkpSpace_mem_Wkp0_univ (by norm_num) Z
  let Z0 : H10SpaceOn n (univ : Set (EuclideanSpace ℝ (Fin n))) := ⟨Z,hZtrace⟩
  have hZzero : ∀ᵐ x ∂domainMeasure n (univ : Set (EuclideanSpace ℝ (Fin n))),
      x∉ball P R → baseCoordCLM Z0 x=0 := by
    simpa only [domainMeasure,Measure.restrict_univ,Z0,Z] using! nativeEvenH1_supported_ball P hP R U hzero
  obtain ⟨hm,hs⟩ := hSob univ MeasurableSet.univ P R hR Z0 hZzero
  have hagree : (wkpBaseCoordinateCLM Z : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)] wkpBaseCoordinateCLM U :=
    (SobolevSpace.Extension.GraphSpace.HalfSpace.operator (n := n) (p := 2)).agree_ae U
  have hmZ : MemLp (wkpBaseCoordinateCLM Z) q (domainMeasure n (univ : Set (EuclideanSpace ℝ (Fin n)))) := by
    simpa only [Z0] using! hm
  have hsZ : normFactor n (2*R) q*(eLpNorm (wkpBaseCoordinateCLM Z) q
      (domainMeasure n (univ : Set (EuclideanSpace ℝ (Fin n))))).toReal≤
        C*normFactor n (2*R) 2*((2*R)*‖wkpGradientCLM Z‖) := by
    simpa only [Z0] using! hs
  have hmeasure : domainMeasure n (HalfSpace.upper n)≤
      domainMeasure n (univ : Set (EuclideanSpace ℝ (Fin n))) := by
    simp only [domainMeasure,Measure.restrict_univ]
    exact Measure.restrict_le_self
  have hmU : MemLp (wkpBaseCoordinateCLM U) q (domainMeasure n (HalfSpace.upper n)) :=
    (memLp_congr_ae hagree).mp (hmZ.mono_measure hmeasure)
  have hnorm : eLpNorm (wkpBaseCoordinateCLM U) q (domainMeasure n (HalfSpace.upper n))≤
      eLpNorm (wkpBaseCoordinateCLM Z) q (domainMeasure n (univ : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [← eLpNorm_congr_ae hagree]
    exact eLpNorm_mono_measure _ hmeasure
  have hreal := ENNReal.toReal_mono hmZ.eLpNorm_ne_top hnorm
  have hgrad : ‖wkpGradientCLM Z‖≤2*‖wkpGradientCLM U‖ := by
    have he := nativeEvenH1_gradient_norm_sq U
    change ‖wkpGradientCLM Z‖^2=2*‖wkpGradientCLM U‖^2 at he
    nlinarith only [he,norm_nonneg (wkpGradientCLM Z),norm_nonneg (wkpGradientCLM U),sq_nonneg ‖wkpGradientCLM U‖]
  refine ⟨hmU,?_⟩
  have hfactor := (normFactor_pos (n := n) (by positivity : 0 < 2*R) q).le
  have hfactor2 := (normFactor_pos (n := n) (by positivity : 0 < 2*R) 2).le
  calc
    _ ≤ normFactor n (2*R) q*(eLpNorm (wkpBaseCoordinateCLM Z) q
          (domainMeasure n (univ : Set (EuclideanSpace ℝ (Fin n))))).toReal :=
      mul_le_mul_of_nonneg_left hreal hfactor
    _ ≤ C*normFactor n (2*R) 2*((2*R)*‖wkpGradientCLM Z‖) := hsZ
    _ ≤ (2*C)*normFactor n (2*R) 2*((2*R)*‖wkpGradientCLM U‖) := by
      nlinarith only [mul_le_mul_of_nonneg_left hgrad (mul_nonneg (mul_nonneg hC.le hfactor2) (by positivity : 0≤2*R))]

end WeightedCalderon.CriticalRegularity
