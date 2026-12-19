module
public import NativeOddGradientBoundaryAverages
public import NativeBoundedGradientRepresentative
public import PDE.Analysis.Normed.PiLp.CompareExp
import Mathlib.Tactic

/-! TRUE local bounded weak gradients survive the actual odd H10 reflection.
A genuine full-ball native H1 state and the proved bounded-gradient Campanato
reconstruction then give a global continuous scalar representative. Actual
odd parity, open-set AE uniqueness and reflection fixed points force its
zero value on the flat face. No scalar continuity, trace value or pointwise
derivative is assumed. Mathlib/PDEAtlas and reviewed project actual reflection
and representative proofs reused with attribution. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] Classical.propDecidable

theorem actual_native_parity_local_bound
    {n : ℕ} [Fact (0 < n)] (b : Bool)
    (u : DerivLp n 2 (HalfSpace.upper n))
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n) (R N : ℝ)
    (hu : ∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),x ∈ ball P R → ‖u x‖ ≤ N) :
    ∀ᵐ x ∂volume.restrict (ball P R),‖nativeParityExtend b u x‖ ≤ N := by
  have hUV : ∀ᵐ x ∂volume,x ∈ HalfSpace.upper n → x ∈ ball P R → ‖u x‖ ≤ N := by
    exact (ae_restrict_iff' (HalfSpace.measurableSet_upper n)).mp hu
  have hRV := (HalfSpace.measurePreserving_reflect (n := n)).quasiMeasurePreserving.ae hUV
  have he := nativeParityExtend_piecewise_of_ae_eq b u (fun x => u x) Filter.EventuallyEq.rfl
  have hB : ∀ᵐ x ∂volume,x ∉ HalfSpace.boundary n :=
    compl_mem_ae_iff.mpr (HalfSpace.volume_boundary (n := n))
  filter_upwards [ae_restrict_of_ae hUV,ae_restrict_of_ae hRV,
    ae_restrict_of_ae he,ae_restrict_of_ae hB,ae_restrict_mem isOpen_ball.measurableSet]
      with x hx hxr hrep hnot hxBall
  rw [hrep]
  by_cases hxU : x ∈ HalfSpace.upper n
  · rw [if_pos hxU]
    exact hx hxU hxBall
  · rw [if_neg hxU]
    have hn : x (PDE.Common.lastIndex (n := n)) < 0 := by
      have hne : x (PDE.Common.lastIndex (n := n)) ≠ 0 := hnot
      have hle : x (PDE.Common.lastIndex (n := n)) ≤ 0 := le_of_not_gt hxU
      exact lt_of_le_of_ne hle hne
    have hrU : HalfSpace.reflect n x ∈ HalfSpace.upper n :=
      (HalfSpace.mem_upper_reflect_iff (n := n) x).mpr hn
    have hrBall : HalfSpace.reflect n x ∈ ball P R :=
      (native_reflect_mem_boundary_ball_iff P hP R x).mpr hxBall
    have hh := hxr hrU hrBall
    cases b <;> simpa only [Bool.false_eq_true,ite_false,ite_true,norm_neg] using hh

theorem actual_native_odd_local_gradient_bound
    {n : ℕ} [Fact (0 < n)] (U : H10SpaceOn n (HalfSpace.upper n))
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n) (R N : ℝ)
    (hCoord : ∀ i : Fin n,∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),
      x ∈ ball P R → ‖wkpCoordinateCLM (singleDerivIndex n i)
        (U : WkpSpaceOn n 1 2 (HalfSpace.upper n)) x‖ ≤ N) :
    ∀ᵐ x ∂volume.restrict (ball P R),‖wkpGradientCLM (nativeOddH10 U) x‖ ≤ (n : ℝ)*N := by
  have hEach (i : Fin n) :
      ∀ᵐ x ∂volume.restrict (ball P R),
        ‖wkpCoordinateCLM (singleDerivIndex n i) (nativeOddH10 U) x‖ ≤ N := by
    rw [nativeOddH10_coordinate]
    by_cases hi : i=PDE.Common.lastIndex (n := n)
    · rw [if_pos hi]
      simpa only [nativeParityExtend,ite_true] using
        actual_native_parity_local_bound true
          (wkpCoordinateCLM (singleDerivIndex n i)
            (U : WkpSpaceOn n 1 2 (HalfSpace.upper n))) P hP R N (hCoord i)
    · rw [if_neg hi]
      simpa only [nativeParityExtend,Bool.false_eq_true,ite_false] using
        actual_native_parity_local_bound false
          (wkpCoordinateCLM (singleDerivIndex n i)
            (U : WkpSpaceOn n 1 2 (HalfSpace.upper n))) P hP R N (hCoord i)
  have hRows : ∀ᵐ x ∂volume.restrict (ball P R),∀ i : Fin n,
      wkpGradientCLM (nativeOddH10 U) x i =
        wkpCoordinateCLM (singleDerivIndex n i) (nativeOddH10 U) x := by
    have hh := wkpGradientCLM_apply_ae (nativeOddH10 U)
    simp only [domainMeasure,Measure.restrict_univ] at hh
    exact ae_restrict_of_ae hh
  filter_upwards [ae_all_iff.mpr hEach,hRows] with x hx hRow
  calc
    _ ≤ ∑ i : Fin n,‖wkpGradientCLM (nativeOddH10 U) x i‖ := PiLp.norm_le_sum_norm _
    _ ≤ ∑ _i : Fin n,N := Finset.sum_le_sum fun i _ => by rw [hRow i]; exact hx i
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem exists_actual_continuous_zero_face_scalar_of_local_bounded_native_gradient
    {n : ℕ} [Fact (0 < n)] (U : H10SpaceOn n (HalfSpace.upper n))
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n)
    (R N : ℝ) (hR : 0 < R) (hN : 0 ≤ N)
    (hCoord : ∀ i : Fin n,∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),
      x ∈ ball P R → ‖wkpCoordinateCLM (singleDerivIndex n i)
        (U : WkpSpaceOn n 1 2 (HalfSpace.upper n)) x‖ ≤ N) :
    ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ≥0),
      Continuous v ∧ HolderOnWith K 1 v (ball P (R/32)) ∧
      (∀ x ∈ HalfSpace.boundary n ∩ ball P (R/32),v x=0) ∧
      v =ᵐ[domainMeasure n (HalfSpace.upper n ∩ ball P (R/32))]
        wkpBaseCoordinateCLM (U : WkpSpaceOn n 1 2 (HalfSpace.upper n)) := by
  let W := ball P R
  let Z := nativeOddH10 U
  let Zloc : H1SpaceOn n W := restrictCLM isOpen_ball.measurableSet (subset_univ _) Z
  have hcap : ∀ᵐ x ∂domainMeasure n W,‖wkpGradientCLM Zloc x‖ ≤ (n : ℝ)*N := by
    filter_upwards [actual_native_odd_local_gradient_bound U P hP R N hCoord,
      wkpGradientCLM_restrictCLM_ae isOpen_ball.measurableSet (subset_univ W) Z]
      with x hx hrep
    rwa [hrep]
  obtain ⟨v,K,hv,hHolder,hRep⟩ :=
    exists_lipschitz_representative_of_bounded_native_gradient isOpen_ball Zloc
      ((n : ℝ)*N) (by positivity) hcap P R hR Subset.rfl
  have hSmall : ball P (R/32) ⊆ W := ball_subset_ball (by linarith only [hR])
  have hRepZ : v =ᵐ[volume.restrict (ball P (R/32))] wkpBaseCoordinateCLM Z :=
    hRep.trans ((restrictCLM_apply_ae isOpen_ball.measurableSet (subset_univ W) Z (baseIndex n 1)).filter_mono
      (ae_mono (domainMeasure_le hSmall)))
  have hParity : (fun x => wkpBaseCoordinateCLM Z (HalfSpace.reflect n x))
      =ᵐ[volume] (fun x => -wkpBaseCoordinateCLM Z x) := by
    dsimp only [Z]
    rw [nativeOddH10_base]
    simpa only [nativeParityExtend,Bool.false_eq_true,ite_false] using
      nativeParityExtend_reflect_ae false
        (wkpBaseCoordinateCLM (U : WkpSpaceOn n 1 2 (HalfSpace.upper n)))
  have hPre : HalfSpace.reflect n ⁻¹' ball P (R/32)=ball P (R/32) := by
    ext x
    exact native_reflect_mem_boundary_ball_iff P hP (R/32) x
  have hMP : MeasurePreserving (HalfSpace.reflect n)
      (volume.restrict (ball P (R/32))) (volume.restrict (ball P (R/32))) := by
    simpa only [hPre] using
      (HalfSpace.measurePreserving_reflect (n := n)).restrict_preimage
        (s := ball P (R/32)) isOpen_ball.measurableSet
  have hAE : (fun x => v (HalfSpace.reflect n x))
      =ᵐ[volume.restrict (ball P (R/32))] (fun x => -v x) := by
    filter_upwards [hMP.quasiMeasurePreserving.ae hRepZ,hRepZ,ae_restrict_of_ae hParity]
      with x hx hy hp
    rw [hx,hp,hy]
  have hEq := Measure.eqOn_open_of_ae_eq (μ := volume) hAE isOpen_ball
    (hv.comp (HalfSpace.reflectLinearIsometryEquiv (n := n)).continuous).continuousOn
    hv.neg.continuousOn
  refine ⟨v,K,hv,hHolder,?_,?_⟩
  · intro x hx
    have hrx : HalfSpace.reflect n x=x := HalfSpace.reflect_eq_self_of_mem_boundary n hx.1
    have hh := hEq hx.2
    change v (HalfSpace.reflect n x) = -v x at hh
    rw [hrx] at hh
    linarith only [hh]
  · have hSub : HalfSpace.upper n ∩ ball P (R/32) ⊆ ball P (R/32) := inter_subset_right
    have hRepSmall := hRepZ.filter_mono (ae_mono (domainMeasure_le hSub))
    have hOdd := ae_restrict_of_ae (s := HalfSpace.upper n ∩ ball P (R/32))
      (nativeOddH10_base_piecewise_ae U)
    filter_upwards [hRepSmall,hOdd,
      ae_restrict_mem ((HalfSpace.isOpen_upper n).inter isOpen_ball).measurableSet]
      with x hx hOddx hDom
    rw [hx,hOddx,if_pos hDom.1]

end WeightedCalderon.CriticalRegularity
