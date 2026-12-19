module

public import NativeStripReferenceFields
public import NativeReferenceLevelFields

/-! Genuine level-subtracted primitives for the actual positive two-level strip.
Both the compactly localized strip clamp and the fixed level have actual H1
primitive graphs. Subtracting them preserves the true primitive chain and
position curl, now only on lo<=N<k. The resulting values are the literal
oriented integrals from k to the true clamped state, and BOTH potentials
vanish above k on the actual coordinate/cutoff core. No chain, truncation,
trace-support, ellipticity or numerical energy certificate is supplied.
Explicit adaptation of the attributed NativeLevelSubtractedReference proof
using the genuinely constructed halfspace two-level state.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 21000000
set_option backward.isDefEq.respectTransparency false

private theorem subtract_coordinate_ae {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (U V : WkpSpaceOn n 1 2 D) (a : DerivIndex n 1) :
    (wkpCoordinateCLM a (U-V) : EuclideanSpace ℝ (Fin n)→ℝ)=ᵐ[domainMeasure n D]
      fun x => wkpCoordinateCLM a U x-wkpCoordinateCLM a V x := by
  rw [map_sub]
  simpa only [Pi.sub_apply] using! Lp.coeFn_sub (wkpCoordinateCLM a U) (wkpCoordinateCLM a V)

theorem exists_actual_native_strip_subtracted_reference_fields {m : ℕ}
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
        |min (max (N.val (baseIndex (m+1) 1) x) lo) k|<M → |k|<M →
        θ.toFun x=1 → (∀ j,PDE.partialDeriv j θ.toFun x=0) →
        (∀ j,Y.val (singleDerivIndex (m+1) j) x=EuclideanSpace.single j 1) →
        (∀ i,wkpBaseCoordinateCLM (P i) x=
          normalReferencePrimitive G
            (Y.val (baseIndex (m+1) 1) x,min (max (N.val (baseIndex (m+1) 1) x) lo) k) i-
          normalReferencePrimitive G (Y.val (baseIndex (m+1) 1) x,k) i) ∧
        (∀ i l,wkpBaseCoordinateCLM (R i l) x=
          normalReferencePositionPrimitive G (EuclideanSpace.single l 1)
            (Y.val (baseIndex (m+1) 1) x,min (max (N.val (baseIndex (m+1) 1) x) lo) k) i-
          normalReferencePositionPrimitive G (EuclideanSpace.single l 1)
            (Y.val (baseIndex (m+1) 1) x,k) i) ∧
        wkpBaseCoordinateCLM T x=k-min (max (N.val (baseIndex (m+1) 1) x) lo) k ∧
        (∀ j,wkpCoordinateCLM (singleDerivIndex (m+1) j) T x=
          if lo≤N.val (baseIndex (m+1) 1) x ∧ N.val (baseIndex (m+1) 1) x<k then -N.val (singleDerivIndex (m+1) j) x else 0) ∧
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
          else 0) ∧
        (k≤N.val (baseIndex (m+1) 1) x →
          ∀ i,wkpBaseCoordinateCLM (P i) x=0 ∧
            ∀ l,wkpBaseCoordinateCLM (R i l) x=0)) := by
  obtain ⟨Vl,Pl,T,Rl,hVl,hKVl,hLower⟩ :=
    exists_actual_native_strip_reference_primitive_fields G hG K hK M Y N lo k hlo hk hlok θ
  obtain ⟨Vk,Pk,Rk,hVk,hKVk,hLevel⟩ :=
    exists_actual_native_reference_level_fields G hG K hK M Y k θ
  let P := fun i => Pl i-Pk i
  let R := fun i l => Rl i l-Rk i l
  refine ⟨Vl∩Vk,P,T,R,hVl.inter hVk,fun y hy => ⟨hKVl hy,hKVk hy⟩,?_⟩
  have hPsub := ae_all_iff.mpr fun i : Fin (m+1) =>
    ae_all_iff.mpr fun a : DerivIndex (m+1) 1 => subtract_coordinate_ae (Pl i) (Pk i) a
  have hRsub := ae_all_iff.mpr fun i : Fin (m+1) =>
    ae_all_iff.mpr fun l : Fin (m+1) =>
      ae_all_iff.mpr fun a : DerivIndex (m+1) 1 => subtract_coordinate_ae (Rl i l) (Rk i l) a
  filter_upwards [hLower,hLevel,hPsub,hRsub] with x hxL hxK hp hr
  intro hy hs hkM hθ hdθ hbasis
  rcases hxL hy.1 hs hθ hdθ hbasis with ⟨hT,hDT,hPl,hRl,hchain,hcurl⟩
  rcases hxK hy.2 hkM hθ hdθ hbasis with ⟨hPk,hRk,hDk,hCurlK⟩
  have hp0 (i : Fin (m+1)) :
      wkpBaseCoordinateCLM (P i) x=wkpBaseCoordinateCLM (Pl i) x-wkpBaseCoordinateCLM (Pk i) x := by
    simpa only [P,wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply] using! hp i (baseIndex (m+1) 1)
  have hr0 (i l : Fin (m+1)) :
      wkpBaseCoordinateCLM (R i l) x=
        wkpBaseCoordinateCLM (Rl i l) x-wkpBaseCoordinateCLM (Rk i l) x := by
    simpa only [R,wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply] using! hr i l (baseIndex (m+1) 1)
  have hpd (i j : Fin (m+1)) :
      wkpCoordinateCLM (singleDerivIndex (m+1) j) (P i) x=
        wkpCoordinateCLM (singleDerivIndex (m+1) j) (Pl i) x-
          wkpCoordinateCLM (singleDerivIndex (m+1) j) (Pk i) x := hp i (singleDerivIndex (m+1) j)
  have hrd (i l j : Fin (m+1)) :
      wkpCoordinateCLM (singleDerivIndex (m+1) j) (R i l) x=
        wkpCoordinateCLM (singleDerivIndex (m+1) j) (Rl i l) x-
          wkpCoordinateCLM (singleDerivIndex (m+1) j) (Rk i l) x := hr i l (singleDerivIndex (m+1) j)
  refine ⟨?_,?_,hT,hDT,?_,?_,?_⟩
  · intro i
    rw [hp0,hPl,hPk]
  · intro i l
    rw [hr0,hRl,hRk]
  · intro i j
    rw [hr0,hpd,hDk]
    linarith only [hchain i j]
  · intro i a b
    rw [hrd,hrd]
    linarith only [hcurl i a b,hCurlK i a b]
  · intro hn i
    constructor
    · rw [hp0,hPl,hPk,max_eq_left (hlok.trans hn),min_eq_right hn,sub_self]
    · intro l
      rw [hr0,hRl,hRk,max_eq_left (hlok.trans hn),min_eq_right hn,sub_self]

end WeightedCalderon.CriticalRegularity
