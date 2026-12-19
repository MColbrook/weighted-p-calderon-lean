module
public import NativeOddLocalBoundedGradient
public import NativeContinuousGradientClassicalScalar
public import HolderDerivativeComposition
import Mathlib.Tactic

/-! An ACTUAL native H10 state's continuous closed-halfball weak-gradient rows
construct a genuine scalar representative: true odd reflection and bounded
weak-gradient reconstruction give scalar continuity and zero face value;
actual weak-to-classical mollification gives C1 and its literal derivative.
Real Tietze extensions are only auxiliary coordinate fields. Holder estimates
on the smaller true closure are inherited by exact equality of those fields.
No scalar representative, classical derivative or trace value is supplied.
Mathlib/PDEAtlas and reviewed project proofs attributed; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_C1_zero_face_scalar_of_closed_native_gradient
    {n : ℕ} [Fact (0 < n)] (U : H10SpaceOn n (HalfSpace.upper n))
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n)
    {R : ℝ} (hR : 0 < R) (a C : ℝ≥0)
    (G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hGCont : ∀ i,ContinuousOn (G i) (closure (HalfSpace.upper n ∩ ball P R)))
    (hGAE : ∀ i,G i =ᵐ[domainMeasure n (HalfSpace.upper n ∩ ball P R)]
      wkpCoordinateCLM (singleDerivIndex n i) (U : WkpSpaceOn n 1 2 (HalfSpace.upper n)))
    (hGHolder : ∀ i,HolderOnWith C a (G i) (closure (HalfSpace.upper n ∩ ball P R))) :
    ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ)
      (Gext : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ≥0),
      Continuous v ∧ (∀ i,Continuous (Gext i)) ∧
      HolderOnWith K 1 v (ball P (R/32)) ∧
      ContDiffOn ℝ 1 v (HalfSpace.upper n ∩ ball P (R/32)) ∧
      (∀ x ∈ HalfSpace.boundary n ∩ ball P (R/32),v x=0) ∧
      (v =ᵐ[domainMeasure n (HalfSpace.upper n ∩ ball P (R/32))]
        wkpBaseCoordinateCLM (U : WkpSpaceOn n 1 2 (HalfSpace.upper n))) ∧
      (∀ i,Gext i =ᵐ[domainMeasure n (HalfSpace.upper n ∩ ball P (R/32))]
        wkpCoordinateCLM (singleDerivIndex n i) (U : WkpSpaceOn n 1 2 (HalfSpace.upper n))) ∧
      (∀ x ∈ HalfSpace.upper n ∩ ball P (R/32),
        HasFDerivAt v (innerSL ℝ (WithLp.toLp 2 (fun i => Gext i x))) x) ∧
      ∀ i,HolderOnWith C a (Gext i) (closure (HalfSpace.upper n ∩ ball P (R/32))) := by
  classical
  let S := HalfSpace.upper n ∩ ball P R
  let T := HalfSpace.upper n ∩ ball P (R/32)
  have hCompact : IsCompact (closure S) :=
    (isCompact_closedBall P R).of_isClosed_subset isClosed_closure
      (closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall)
  have hBounds (i : Fin n) : ∃ Ni : ℝ,∀ x ∈ closure S,‖G i x‖ ≤ Ni :=
    hCompact.exists_bound_of_continuousOn (hGCont i)
  choose Ni hNi using hBounds
  let N : ℝ := ∑ i : Fin n,|Ni i|
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBound (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ S) :
      ‖G i x‖ ≤ N := by
    exact (hNi i x (subset_closure hx)).trans
      ((le_abs_self (Ni i)).trans
        (Finset.single_le_sum (f := fun j : Fin n => |Ni j|)
          (fun j (_ : j ∈ Finset.univ) => abs_nonneg _) (Finset.mem_univ i)))
  have hRestrict : (domainMeasure n (HalfSpace.upper n)).restrict (ball P R)=domainMeasure n S := by
    change (volume.restrict (HalfSpace.upper n)).restrict (ball P R)=volume.restrict S
    rw [Measure.restrict_restrict isOpen_ball.measurableSet]
    congr 1
    exact inter_comm _ _
  have hCoord (i : Fin n) : ∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),
      x ∈ ball P R → ‖wkpCoordinateCLM (singleDerivIndex n i)
        (U : WkpSpaceOn n 1 2 (HalfSpace.upper n)) x‖ ≤ N := by
    have hEq : ∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),x ∈ ball P R →
        G i x=wkpCoordinateCLM (singleDerivIndex n i)
          (U : WkpSpaceOn n 1 2 (HalfSpace.upper n)) x := by
      apply (ae_restrict_iff' isOpen_ball.measurableSet).mp
      rw [hRestrict]
      exact hGAE i
    filter_upwards [hEq,ae_restrict_mem (HalfSpace.measurableSet_upper n)] with x hx hxU hxBall
    rw [←hx hxBall]
    exact hBound i x ⟨hxU,hxBall⟩
  obtain ⟨v,K,hv,hvHolder,hvFace,hvAE⟩ :=
    exists_actual_continuous_zero_face_scalar_of_local_bounded_native_gradient
      U P hP R N hR hN hCoord
  have hExt (i : Fin n) :
      ∃ Gi : EuclideanSpace ℝ (Fin n) → ℝ,Continuous Gi ∧ EqOn Gi (G i) (closure S) :=
    exists_actual_continuous_real_extension (closure S) isClosed_closure (G i) (hGCont i)
  choose Gext hGextCont hGextEq using hExt
  have hTS : T ⊆ S := by
    intro x hx
    exact ⟨hx.1,(ball_subset_ball (by linarith only [hR] : R/32 ≤ R)) hx.2⟩
  have hClosure : closure T ⊆ closure S := closure_mono hTS
  have hT : IsOpen T := (HalfSpace.isOpen_upper n).inter isOpen_ball
  have hTUpper : T ⊆ HalfSpace.upper n := inter_subset_left
  let Uloc : H1SpaceOn n T := restrictCLM hT.measurableSet hTUpper
    (U : WkpSpaceOn n 1 2 (HalfSpace.upper n))
  have hGextAE (i : Fin n) : Gext i =ᵐ[domainMeasure n T]
      wkpCoordinateCLM (singleDerivIndex n i)
        (U : WkpSpaceOn n 1 2 (HalfSpace.upper n)) := by
    have hEq : Gext i =ᵐ[domainMeasure n T] G i :=
      (ae_restrict_mem hT.measurableSet).mono (fun x hx =>
        hGextEq i (subset_closure (hTS hx)))
    exact hEq.trans ((hGAE i).filter_mono (ae_mono (domainMeasure_le hTS)))
  have hvNative : v =ᵐ[domainMeasure n T] wkpBaseCoordinateCLM Uloc :=
    hvAE.trans (restrictCLM_apply_ae hT.measurableSet hTUpper
      (U : WkpSpaceOn n 1 2 (HalfSpace.upper n)) (baseIndex n 1)).symm
  have hGradNative (i : Fin n) : Gext i =ᵐ[domainMeasure n T]
      wkpCoordinateCLM (singleDerivIndex n i) Uloc :=
    (hGextAE i).trans (restrictCLM_apply_ae hT.measurableSet hTUpper
      (U : WkpSpaceOn n 1 2 (HalfSpace.upper n)) (singleDerivIndex n i)).symm
  have hClassical := actual_native_scalar_classical_of_continuous_representatives
    hT Uloc v Gext hv hGextCont hvNative hGradNative
  refine ⟨v,Gext,K,hv,hGextCont,hvHolder,hClassical.1,hvFace,hvAE,hGextAE,hClassical.2,?_⟩
  intro i
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  rw [hGextEq i (hClosure hx),hGextEq i (hClosure hy)]
  simpa only [dist_eq_norm] using (hGHolder i).dist_le (hClosure hx) (hClosure hy)

end WeightedCalderon.CriticalRegularity
