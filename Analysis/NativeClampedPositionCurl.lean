module

public import NativeReferencePositionPrimitive
public import HalfspaceClampedBelowState

/-! Genuine lower-level native position primitives, including the indicator curl.
The normal state min(N,k) is CONSTRUCTED in H1. Every output H1 component
comes from actual smooth primitives and the native chain. Actual weak
level-gradient zero, true mixed-row symmetry and coordinate identities
derive the literal lower-set curl; no truncated primitive, chain, curl,
boundary value or numerical energy certificate is assumed.
Coordinate/core and finite state-window conditions remain explicit.
Reuse attributed actual clamped-state/native primitive/Schwarz proofs.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_native_H1_lower_reference_position_curl {m : ℕ}
    (G : EuclideanSpace ℝ (Fin (m+1))×ℝ→EuclideanSpace ℝ (Fin (m+1)))
    (hG : ContDiff ℝ ∞ G)
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (M : ℝ)
    (Y : W^{1,2}((⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ : Opens (EuclideanSpace ℝ (Fin (m+1)))); EuclideanSpace ℝ (Fin (m+1))))
    (N : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : ℝ) (hk : 0≤k) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin (m+1))))
      (R : Fin (m+1)→Fin (m+1)→WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))),
      IsOpen V ∧ K⊆V ∧
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        Y.val (baseIndex (m+1) 1) x∈V →
        |min (N.val (baseIndex (m+1) 1) x) k|<M →
        (∀ i l,wkpBaseCoordinateCLM (R i l) x=
          normalReferencePositionPrimitive G (EuclideanSpace.single l 1)
            (Y.val (baseIndex (m+1) 1) x,min (N.val (baseIndex (m+1) 1) x) k) i) ∧
        ((∀ j,Y.val (singleDerivIndex (m+1) j) x=EuclideanSpace.single j 1) →
          ∀ i a b,
            wkpCoordinateCLM (singleDerivIndex (m+1) b) (R i a) x-
              wkpCoordinateCLM (singleDerivIndex (m+1) a) (R i b) x=
            if N.val (baseIndex (m+1) 1) x<k then
              N.val (singleDerivIndex (m+1) b) x*
                (fderiv ℝ G (Y.val (baseIndex (m+1) 1) x,N.val (baseIndex (m+1) 1) x)
                  (EuclideanSpace.single a 1,0)) i-
              N.val (singleDerivIndex (m+1) a) x*
                (fderiv ℝ G (Y.val (baseIndex (m+1) 1) x,N.val (baseIndex (m+1) 1) x)
                  (EuclideanSpace.single b 1,0)) i
            else 0)) := by
  let Nc := halfspaceClampedBelowState k hk N
  obtain ⟨V,R,hV,hKV,hR⟩ :=
    exists_actual_native_H1_reference_position_primitives
      (⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ : Opens (EuclideanSpace ℝ (Fin (m+1)))) G hG K hK M Y Nc
  refine ⟨V,R,hV,hKV,?_⟩
  have hNc0 := halfspaceClampedBelowState_base_ae k hk N
  have hNcj := ae_all_iff.mpr fun j : Fin (m+1) =>
    halfspaceClampedBelowState_derivative_ae k hk N j
  filter_upwards [hR,hNc0,hNcj] with x hx hb hd
  intro hy hs
  change Nc.val (baseIndex (m+1) 1) x=min (N.val (baseIndex (m+1) 1) x) k at hb
  have hd' (j : Fin (m+1)) :
      Nc.val (singleDerivIndex (m+1) j) x=
        if N.val (baseIndex (m+1) 1) x<k then
          N.val (singleDerivIndex (m+1) j) x else 0 := hd j
  obtain ⟨hbase,hrow⟩ := hx hy (by rw [hb];exact hs)
  constructor
  · intro i l
    simpa only [hb] using! hbase i l
  · intro hbasis i a b
    have hsym := congrArg (fun v : EuclideanSpace ℝ (Fin (m+1)) => v i)
      (fderiv_normalReferencePositionPrimitive_position_symm G hG
        (Y.val (baseIndex (m+1) 1) x) (EuclideanSpace.single a 1)
        (EuclideanSpace.single b 1) (Nc.val (baseIndex (m+1) 1) x))
    have hcurl :
        wkpCoordinateCLM (singleDerivIndex (m+1) b) (R i a) x-
          wkpCoordinateCLM (singleDerivIndex (m+1) a) (R i b) x=
        Nc.val (singleDerivIndex (m+1) b) x*
          (fderiv ℝ G (Y.val (baseIndex (m+1) 1) x,Nc.val (baseIndex (m+1) 1) x)
            (EuclideanSpace.single a 1,0)) i-
        Nc.val (singleDerivIndex (m+1) a) x*
          (fderiv ℝ G (Y.val (baseIndex (m+1) 1) x,Nc.val (baseIndex (m+1) 1) x)
            (EuclideanSpace.single b 1,0)) i := by
      rw [hrow i a b,hrow i b a,hbasis b,hbasis a]
      linarith only [hsym]
    rw [hd' a,hd' b,hb] at hcurl
    by_cases h : N.val (baseIndex (m+1) 1) x<k
    · simpa only [ite_eq_left h,min_eq_left h.le] using! hcurl
    · simpa only [ite_eq_right h,zero_mul,sub_self] using! hcurl

end WeightedCalderon.CriticalRegularity
