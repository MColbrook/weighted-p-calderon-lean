module

public import NativeReferenceStatePrimitive
public import NativeClampedPositionCurl
public import HalfspaceClampedStrip

/-! Actual positive-strip reference primitive fields on the infinite halfspace.
The localized two-level clamp and lower strip tail are genuine H1 graphs.
Actual smooth joint-flux composition constructs all state/position primitives.
Their true native chain and curl are confined to lo<=N<k, so no positive-band
ellipticity is extended through the zero-level region. The coordinate and unit
cutoff core remains explicit. No truncation, chain, curl, trace or PDE energy
certificate is supplied. This adapts the previously attributed
NativeLowerReferenceChain proof to the actual HalfspaceClampedStrip state.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_native_strip_reference_primitive_fields {m : ℕ}
    (G : EuclideanSpace ℝ (Fin (m+1))×ℝ→EuclideanSpace ℝ (Fin (m+1)))
    (hG : ContDiff ℝ ∞ G)
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (M : ℝ)
    (Y : W^{1,2}((⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ :
      Opens (EuclideanSpace ℝ (Fin (m+1)))); EuclideanSpace ℝ (Fin (m+1))))
    (N : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (lo k : ℝ) (hlo : 0≤lo) (hk : 0≤k) (hlok : lo≤k)
    (θ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin (m+1))))
      (P : Fin (m+1)→WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
      (T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
      (R : Fin (m+1)→Fin (m+1)→WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))),
      IsOpen V ∧ K⊆V ∧
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        Y.val (baseIndex (m+1) 1) x∈V →
        |min (max (N.val (baseIndex (m+1) 1) x) lo) k|<M →
        θ.toFun x=1 → (∀ j,PDE.partialDeriv j θ.toFun x=0) →
        (∀ j,Y.val (singleDerivIndex (m+1) j) x=EuclideanSpace.single j 1) →
        (wkpBaseCoordinateCLM T x=k-min (max (N.val (baseIndex (m+1) 1) x) lo) k) ∧
        (∀ j,wkpCoordinateCLM (singleDerivIndex (m+1) j) T x=
          if lo≤N.val (baseIndex (m+1) 1) x ∧ N.val (baseIndex (m+1) 1) x<k then
            -N.val (singleDerivIndex (m+1) j) x else 0) ∧
        (∀ i,wkpBaseCoordinateCLM (P i) x=
          normalReferencePrimitive G
            (Y.val (baseIndex (m+1) 1) x,min (max (N.val (baseIndex (m+1) 1) x) lo) k) i) ∧
        (∀ i l,wkpBaseCoordinateCLM (R i l) x=
          normalReferencePositionPrimitive G (EuclideanSpace.single l 1)
            (Y.val (baseIndex (m+1) 1) x,min (max (N.val (baseIndex (m+1) 1) x) lo) k) i) ∧
        (∀ i j,G (Y.val (baseIndex (m+1) 1) x,N.val (baseIndex (m+1) 1) x) i*
          wkpCoordinateCLM (singleDerivIndex (m+1) j) T x=
            wkpBaseCoordinateCLM (R i j) x-
              wkpCoordinateCLM (singleDerivIndex (m+1) j) (P i) x) ∧
        (∀ i a b,wkpCoordinateCLM (singleDerivIndex (m+1) b) (R i a) x-
            wkpCoordinateCLM (singleDerivIndex (m+1) a) (R i b) x=
          if lo≤N.val (baseIndex (m+1) 1) x ∧ N.val (baseIndex (m+1) 1) x<k then
            N.val (singleDerivIndex (m+1) b) x*
              (fderiv ℝ G (Y.val (baseIndex (m+1) 1) x,N.val (baseIndex (m+1) 1) x)
                (EuclideanSpace.single a 1,0)) i-
            N.val (singleDerivIndex (m+1) a) x*
              (fderiv ℝ G (Y.val (baseIndex (m+1) 1) x,N.val (baseIndex (m+1) 1) x)
                (EuclideanSpace.single b 1,0)) i
          else 0)) := by
  let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
    ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
  let Nc := halfspaceLocalizedStripClamp θ N lo k hlo hk
  obtain ⟨Vp,P,hVp,hKVp,hP⟩ :=
    exists_actual_native_H1_joint_reference_state_primitive D G hG K hK M Y Nc
  obtain ⟨Vr,R,hVr,hKVr,hR⟩ :=
    exists_actual_native_H1_reference_position_primitives D G hG K hK M Y Nc
  let T := halfspaceLocalizedLowerStrip θ N lo k hlo hk
  refine ⟨Vp∩Vr,P,T,R,hVp.inter hVr,fun y hy => ⟨hKVp hy,hKVr hy⟩,?_⟩
  filter_upwards [hP,hR,halfspaceLocalizedStrip_core_ae θ N lo k hlo hk hlok]
    with x hxP hxR hstrip
  intro hy hs hθ hdθ hbasis
  rcases hstrip hθ hdθ with ⟨hb,ht,hrows⟩
  change Nc.val (baseIndex (m+1) 1) x=min (max (N.val (baseIndex (m+1) 1) x) lo) k at hb
  have hd' (j : Fin (m+1)) :
      Nc.val (singleDerivIndex (m+1) j) x=
      if lo≤N.val (baseIndex (m+1) 1) x ∧ N.val (baseIndex (m+1) 1) x<k then
        N.val (singleDerivIndex (m+1) j) x else 0 := (hrows j).1
  obtain ⟨hPb,hPr⟩ := hxP hy.1 (by rw [hb];exact hs)
  obtain ⟨hRb,hRr⟩ := hxR hy.2 (by rw [hb];exact hs)
  have hTd (j : Fin (m+1)) :
      wkpCoordinateCLM (singleDerivIndex (m+1) j) T x=
        if lo≤N.val (baseIndex (m+1) 1) x ∧ N.val (baseIndex (m+1) 1) x<k then
          -N.val (singleDerivIndex (m+1) j) x else 0 := (hrows j).2
  refine ⟨?_,hTd,?_,?_,?_,?_⟩
  · exact ht
  · intro i
    simpa only [hb] using! hPb i
  · intro i l
    simpa only [hb] using! hRb i l
  · intro i j
    have hh := hPr i j
    rw [hbasis j,←hRb i j,hd' j,hb] at hh
    rw [hTd j]
    by_cases hn : lo≤N.val (baseIndex (m+1) 1) x ∧ N.val (baseIndex (m+1) 1) x<k
    · simp only [hn,true_and,ite_true,max_eq_left hn.1,min_eq_left hn.2.le] at hh ⊢
      have hh' : wkpCoordinateCLM (Ω := HalfSpace.upper (m+1))
          (singleDerivIndex (m+1) j) (P i) x=
            wkpBaseCoordinateCLM (Ω := HalfSpace.upper (m+1)) (R i j) x+
              N.val (singleDerivIndex (m+1) j) x*
                G (Y.val (baseIndex (m+1) 1) x,N.val (baseIndex (m+1) 1) x) i := by
        simpa only using! hh
      rw [hh']
      ring
    · simp only [hn,ite_false,zero_mul,add_zero,mul_zero] at hh ⊢
      exact (sub_eq_zero.mpr hh.symm).symm
  · intro i a b
    have hsym := congrArg (fun z : EuclideanSpace ℝ (Fin (m+1)) => z i)
      (fderiv_normalReferencePositionPrimitive_position_symm G hG
        (Y.val (baseIndex (m+1) 1) x) (EuclideanSpace.single a 1)
        (EuclideanSpace.single b 1) (Nc.val (baseIndex (m+1) 1) x))
    have hc :
        wkpCoordinateCLM (singleDerivIndex (m+1) b) (R i a) x-
          wkpCoordinateCLM (singleDerivIndex (m+1) a) (R i b) x=
        Nc.val (singleDerivIndex (m+1) b) x*
          (fderiv ℝ G (Y.val (baseIndex (m+1) 1) x,Nc.val (baseIndex (m+1) 1) x)
            (EuclideanSpace.single a 1,0)) i-
        Nc.val (singleDerivIndex (m+1) a) x*
          (fderiv ℝ G (Y.val (baseIndex (m+1) 1) x,Nc.val (baseIndex (m+1) 1) x)
            (EuclideanSpace.single b 1,0)) i := by
      rw [hRr i a b,hRr i b a,hbasis b,hbasis a]
      linarith only [hsym]
    rw [hd' a,hd' b,hb] at hc
    by_cases hn : lo≤N.val (baseIndex (m+1) 1) x ∧ N.val (baseIndex (m+1) 1) x<k
    · simpa only [hn,true_and,ite_true,max_eq_left hn.1,min_eq_left hn.2.le] using! hc
    · simpa only [hn,ite_false,zero_mul,sub_self] using! hc

end WeightedCalderon.CriticalRegularity
