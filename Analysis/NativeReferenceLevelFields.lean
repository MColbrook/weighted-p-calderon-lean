module

public import NativeReferenceStatePrimitive
public import HalfspaceLevelCutoff

/-! Actual primitive fields at a FIXED lower level on the infinite halfspace.
The level is multiplied by an actual compact smooth native graph BEFORE
composition; a bare nonzero constant is never asserted L2. Genuine weak
rows construct the state and position primitive fields. On the actual
unit/coordinate core their state derivative vanishes, so DP_k=R_k and the
position curl is zero by true mixed symmetry. These will be subtracted
from the lower-clamped primitives to make both boundary potentials vanish
off the actual lower set. No chain, curl, trace or energy certificate is
supplied. Reuse attributed native compact graph and primitive construction.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false

private theorem compact_level_coordinate_ae {m : ℕ}
    (θ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (k : ℝ) (a : DerivIndex (m+1) 1) :
    (wkpCoordinateCLM a (k • globalTestFunctionToUpperH1Linear m ⟨θ,subset_univ _⟩) :
      EuclideanSpace ℝ (Fin (m+1))→ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => k*PDE.iteratedPartialDeriv a.toList θ.toFun x := by
  rw [map_smul]
  filter_upwards [halfspace_globalTest_coordinate_ae θ a,
    Lp.coeFn_smul k (wkpCoordinateCLM a
      (globalTestFunctionToUpperH1Linear m ⟨θ,subset_univ _⟩))] with x ht hs
  rw [hs,Pi.smul_apply,smul_eq_mul,ht]

theorem exists_actual_native_reference_level_fields {m : ℕ}
    (G : EuclideanSpace ℝ (Fin (m+1))×ℝ→EuclideanSpace ℝ (Fin (m+1)))
    (hG : ContDiff ℝ ∞ G)
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (M : ℝ)
    (Y : W^{1,2}((⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ :
      Opens (EuclideanSpace ℝ (Fin (m+1)))); EuclideanSpace ℝ (Fin (m+1))))
    (k : ℝ) (θ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin (m+1))))
      (P : Fin (m+1)→WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
      (R : Fin (m+1)→Fin (m+1)→WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))),
      IsOpen V ∧ K⊆V ∧
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        Y.val (baseIndex (m+1) 1) x∈V → |k|<M →
        θ.toFun x=1 → (∀ j,PDE.partialDeriv j θ.toFun x=0) →
        (∀ j,Y.val (singleDerivIndex (m+1) j) x=EuclideanSpace.single j 1) →
        (∀ i,wkpBaseCoordinateCLM (P i) x=
          normalReferencePrimitive G (Y.val (baseIndex (m+1) 1) x,k) i) ∧
        (∀ i l,wkpBaseCoordinateCLM (R i l) x=
          normalReferencePositionPrimitive G (EuclideanSpace.single l 1)
            (Y.val (baseIndex (m+1) 1) x,k) i) ∧
        (∀ i j,wkpCoordinateCLM (singleDerivIndex (m+1) j) (P i) x=
          wkpBaseCoordinateCLM (R i j) x) ∧
        (∀ i a b,wkpCoordinateCLM (singleDerivIndex (m+1) b) (R i a) x-
          wkpCoordinateCLM (singleDerivIndex (m+1) a) (R i b) x=0)) := by
  let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
    ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
  let Nk := k • globalTestFunctionToUpperH1Linear m ⟨θ,subset_univ _⟩
  obtain ⟨Vp,P,hVp,hKVp,hP⟩ :=
    exists_actual_native_H1_joint_reference_state_primitive D G hG K hK M Y Nk
  obtain ⟨Vr,R,hVr,hKVr,hR⟩ :=
    exists_actual_native_H1_reference_position_primitives D G hG K hK M Y Nk
  refine ⟨Vp∩Vr,P,R,hVp.inter hVr,fun y hy => ⟨hKVp hy,hKVr hy⟩,?_⟩
  have hN0 := compact_level_coordinate_ae θ k (baseIndex (m+1) 1)
  have hNj := ae_all_iff.mpr fun j : Fin (m+1) =>
    compact_level_coordinate_ae θ k (singleDerivIndex (m+1) j)
  filter_upwards [hP,hR,hN0,hNj] with x hxP hxR hb hd
  intro hy hkM hθ hdθ hbasis
  have hb' : Nk.val (baseIndex (m+1) 1) x=k*θ.toFun x := by
    simpa only [Nk,baseIndex_toList,PDE.iteratedPartialDeriv,wkpCoordinateCLM_apply] using! hb
  rw [hθ,mul_one] at hb'
  have hn (j : Fin (m+1)) : Nk.val (singleDerivIndex (m+1) j) x=0 := by
    have hh := hd j
    have hh' : Nk.val (singleDerivIndex (m+1) j) x=k*PDE.partialDeriv j θ.toFun x := by
      simpa only [Nk,singleDerivIndex_toList,PDE.iteratedPartialDeriv,wkpCoordinateCLM_apply] using! hh
    rw [hdθ j,mul_zero] at hh'
    exact hh'
  obtain ⟨hPb,hPr⟩ := hxP hy.1 (by rw [hb'];exact hkM)
  obtain ⟨hRb,hRr⟩ := hxR hy.2 (by rw [hb'];exact hkM)
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    simpa only [hb'] using! hPb i
  · intro i l
    simpa only [hb'] using! hRb i l
  · intro i j
    have hh := hPr i j
    rw [hbasis j,←hRb i j,hn j] at hh
    simpa only [zero_mul,add_zero] using! hh
  · intro i a b
    have hsym := congrArg (fun z : EuclideanSpace ℝ (Fin (m+1)) => z i)
      (fderiv_normalReferencePositionPrimitive_position_symm G hG
        (Y.val (baseIndex (m+1) 1) x) (EuclideanSpace.single a 1)
        (EuclideanSpace.single b 1) (Nk.val (baseIndex (m+1) 1) x))
    have hc :
        wkpCoordinateCLM (Ω := D) (singleDerivIndex (m+1) b) (R i a) x-
          wkpCoordinateCLM (Ω := D) (singleDerivIndex (m+1) a) (R i b) x=0 := by
      rw [hRr i a b,hRr i b a,hbasis b,hbasis a,hn b,hn a,
        zero_mul,zero_mul,add_zero,add_zero]
      linarith only [hsym]
    simpa only using! hc

end WeightedCalderon.CriticalRegularity
