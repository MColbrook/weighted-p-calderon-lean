module

public import NativeReferencePositionPrimitive

/-! Constructed native H1 STATE primitives for a genuine smooth joint reference
flux. The interval integral and both of its actual weak rows are proved
from compact joint localization and the pinned native Nemytskii chain.
No output graph, derivative, trace, curl or energy estimate is supplied.
This direct joint-flux interface will be used at the actually constructed
lower-clamped normal state. Higher smooth derivatives construct witnesses;
no uniform H1 norm or Lipschitz constant is inferred.
Reuse attributed primitive calculus and genuine native Banach chain.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_native_H1_joint_reference_state_primitive {d n : ℕ}
    (D : Opens (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin n)×ℝ→EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ ∞ G)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (M : ℝ)
    (Y : W^{1,2}(D; EuclideanSpace ℝ (Fin n))) (N : WkpSpaceOn d 1 2 D) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (P : Fin n→WkpSpaceOn d 1 2 D),
      IsOpen V ∧ K⊆V ∧
      (∀ᵐ x ∂domainMeasure d D,
        Y.val (baseIndex d 1) x∈V → |N.val (baseIndex d 1) x|<M →
        (∀ i,wkpBaseCoordinateCLM (P i) x=
          normalReferencePrimitive G (Y.val (baseIndex d 1) x,N.val (baseIndex d 1) x) i) ∧
        ∀ i j,wkpCoordinateCLM (singleDerivIndex d j) (P i) x=
          normalReferencePositionPrimitive G (Y.val (singleDerivIndex d j) x)
            (Y.val (baseIndex d 1) x,N.val (baseIndex d 1) x) i+
          N.val (singleDerivIndex d j) x*
            G (Y.val (baseIndex d 1) x,N.val (baseIndex d 1) x) i) := by
  have hzero : normalReferencePrimitive G (0,0)=0 := by
    simp only [normalReferencePrimitive,intervalIntegral.integral_same]
  obtain ⟨V,J,C,hV,hKV,_hVU,hJ,_hJc,hLip,hJ0,heq,hd⟩ :=
    exists_actual_compact_joint_flux_localization K univ hK isOpen_univ (subset_univ K)
      (normalReferencePrimitive G)
      ((contDiff_infty_normalReferencePrimitive G hG).of_le (by simp)).contDiffOn hzero M
  let NB : W^{1,2}(D; ℝ) := VectorValued.scalarEquiv.symm N
  let W := nativeH1PairField D Y NB
  obtain ⟨P,hP,hDP⟩ :=
    exists_native_H1_zero_preserving_flux_of_Banach_H1 D J hJ C hLip hJ0 W
  refine ⟨V,P,hV,hKV,?_⟩
  have hw0 := nativeH1PairField_coordinate_ae D Y NB (baseIndex d 1)
  have hwj := ae_all_iff.mpr fun j : Fin d =>
    nativeH1PairField_coordinate_ae D Y NB (singleDerivIndex d j)
  filter_upwards [hP,hDP,hw0,hwj] with x hx hdx hw hwj
  intro hy hs
  change W.val (baseIndex d 1) x=
    (Y.val (baseIndex d 1) x,N.val (baseIndex d 1) x) at hw
  constructor
  · intro i
    have hi := hx i
    rw [hw,heq _ hy _ (by simpa only [Real.norm_eq_abs] using hs.le)] at hi
    exact hi
  · intro i j
    have hwj' := hwj j
    change W.val (singleDerivIndex d j) x=
      (Y.val (singleDerivIndex d j) x,N.val (singleDerivIndex d j) x) at hwj'
    have hi := hdx i j
    rw [hw,hwj',hd _ hy _ (by simpa only [Real.norm_eq_abs] using hs)] at hi
    rw [clm_product_vector_scalar_apply,
      fderiv_normalReferencePrimitive_state G (hG.of_le (by simp))] at hi
    simpa only [normalReferencePositionPrimitive,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using hi

end WeightedCalderon.CriticalRegularity
