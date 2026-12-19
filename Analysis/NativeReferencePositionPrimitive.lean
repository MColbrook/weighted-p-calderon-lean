module

public import SmoothReferencePositionPrimitive
public import NativeNormalReferencePrimitive

/-! Constructed native H1 POSITION primitives and their genuine curl.
For every smooth reference flux, compact position core and finite state
ball, actual joint localization and the proved native chain construct
all H1 position-primitive components. Actual mixed-row Schwarz symmetry
then gives their curl on the true coordinate core. No H1 output, chain,
curl or energy certificate is supplied. Coordinate identification of an
arbitrary native position map is retained explicitly; actual source maps
supply it separately. No cap-uniform norm or boundary modulus is claimed.
Reuse attributed actual compact localization/native Banach chain and
pinned Schwarz/parameter integration. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_native_H1_reference_position_primitives {d n : ℕ}
    (D : Opens (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin n)×ℝ→EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ ∞ G)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (M : ℝ)
    (Y : W^{1,2}(D; EuclideanSpace ℝ (Fin n))) (N : WkpSpaceOn d 1 2 D) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin n)))
      (R : Fin n→Fin n→WkpSpaceOn d 1 2 D),
      IsOpen V ∧ K⊆V ∧
      (∀ᵐ x ∂domainMeasure d D,
        Y.val (baseIndex d 1) x∈V → |N.val (baseIndex d 1) x|<M →
        (∀ i l,wkpBaseCoordinateCLM (R i l) x=
          normalReferencePositionPrimitive G (EuclideanSpace.single l 1)
            (Y.val (baseIndex d 1) x,N.val (baseIndex d 1) x) i) ∧
        ∀ i l j,wkpCoordinateCLM (singleDerivIndex d j) (R i l) x=
          (fderiv ℝ (normalReferencePositionPrimitive G (EuclideanSpace.single l 1))
            (Y.val (baseIndex d 1) x,N.val (baseIndex d 1) x)
              (Y.val (singleDerivIndex d j) x,0)) i+
          N.val (singleDerivIndex d j) x*
            (fderiv ℝ G (Y.val (baseIndex d 1) x,N.val (baseIndex d 1) x)
              (EuclideanSpace.single l 1,0)) i) := by
  have hex (l : Fin n) := exists_actual_compact_joint_flux_localization
    K univ hK isOpen_univ (subset_univ K)
    (normalReferencePositionPrimitive G (EuclideanSpace.single l 1))
    ((contDiff_infty_normalReferencePositionPrimitive G hG _).of_le (by simp)).contDiffOn
    (normalReferencePositionPrimitive_zero_state G hG _ 0) M
  choose V J C hV hKV _hVU hJ _hJc hLip hJ0 heq hd using hex
  let V0 := ⋂ l : Fin n,V l
  have hV0 : IsOpen V0 := isOpen_iInter_of_finite hV
  have hKV0 : K⊆V0 := fun y hy => mem_iInter.mpr fun l => hKV l hy
  let NB : W^{1,2}(D; ℝ) := VectorValued.scalarEquiv.symm N
  let P := nativeH1PairField D Y NB
  have hout (l : Fin n) :=
    exists_native_H1_zero_preserving_flux_of_Banach_H1 D (J l) (hJ l) (C l)
      (hLip l) (hJ0 l) P
  choose Q hQ hDQ using hout
  refine ⟨V0,fun i l => Q l i,hV0,hKV0,?_⟩
  have hp0 := nativeH1PairField_coordinate_ae D Y NB (baseIndex d 1)
  have hpj := ae_all_iff.mpr fun j : Fin d =>
    nativeH1PairField_coordinate_ae D Y NB (singleDerivIndex d j)
  filter_upwards [ae_all_iff.mpr hQ,ae_all_iff.mpr hDQ,hp0,hpj] with x hx hdx hp hpj
  intro hy hs
  change P.val (baseIndex d 1) x=
    (Y.val (baseIndex d 1) x,N.val (baseIndex d 1) x) at hp
  have hyV (l : Fin n) : Y.val (baseIndex d 1) x∈V l := mem_iInter.mp hy l
  constructor
  · intro i l
    have hi := hx l i
    rw [hp,heq l _ (hyV l) _ (by simpa only [Real.norm_eq_abs] using hs.le)] at hi
    exact hi
  · intro i l j
    have hpj' := hpj j
    change P.val (singleDerivIndex d j) x=
      (Y.val (singleDerivIndex d j) x,N.val (singleDerivIndex d j) x) at hpj'
    have hi := hdx l i j
    rw [hp,hpj',hd l _ (hyV l) _ (by simpa only [Real.norm_eq_abs] using hs)] at hi
    rw [clm_product_vector_scalar_apply,
      fderiv_normalReferencePositionPrimitive_state G hG] at hi
    simpa only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using hi

theorem exists_actual_native_H1_reference_position_curl {n : ℕ}
    (D : Opens (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n)×ℝ→EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ ∞ G)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (M : ℝ)
    (Y : W^{1,2}(D; EuclideanSpace ℝ (Fin n))) (N : WkpSpaceOn n 1 2 D) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin n)))
      (R : Fin n→Fin n→WkpSpaceOn n 1 2 D),
      IsOpen V ∧ K⊆V ∧
      (∀ᵐ x ∂domainMeasure n D,
        Y.val (baseIndex n 1) x∈V → |N.val (baseIndex n 1) x|<M →
        (∀ j,Y.val (singleDerivIndex n j) x=EuclideanSpace.single j 1) →
        ∀ i a b,
          wkpCoordinateCLM (singleDerivIndex n b) (R i a) x-
            wkpCoordinateCLM (singleDerivIndex n a) (R i b) x=
          N.val (singleDerivIndex n b) x*
            (fderiv ℝ G (Y.val (baseIndex n 1) x,N.val (baseIndex n 1) x)
              (EuclideanSpace.single a 1,0)) i-
          N.val (singleDerivIndex n a) x*
            (fderiv ℝ G (Y.val (baseIndex n 1) x,N.val (baseIndex n 1) x)
              (EuclideanSpace.single b 1,0)) i) := by
  obtain ⟨V,R,hV,hKV,hR⟩ :=
    exists_actual_native_H1_reference_position_primitives D G hG K hK M Y N
  refine ⟨V,R,hV,hKV,?_⟩
  filter_upwards [hR] with x hx
  intro hy hs hbasis i a b
  obtain ⟨_hbase,hrow⟩ := hx hy hs
  rw [hrow i a b,hrow i b a,hbasis b,hbasis a]
  have hsym := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i)
    (fderiv_normalReferencePositionPrimitive_position_symm G hG
      (Y.val (baseIndex n 1) x) (EuclideanSpace.single a 1)
      (EuclideanSpace.single b 1) (N.val (baseIndex n 1) x))
  linarith only [hsym]

end WeightedCalderon.CriticalRegularity
