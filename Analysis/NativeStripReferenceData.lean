module

public import NativeStripSubtractedReference

/-! A single actual native two-level reference construction.
The data object stores the genuine H1 graphs and their proved literal values,
weak strip rows, primitive chain and position curl. Its public constructor
DISCHARGES every field from the actual proved truncation/Nemytskii calculus.
No data/chain/trace-support certificate is taken as an input. This bundles
one construction so later boundary identities and trace support use the
SAME graphs rather than unrelated existential choices.
Codex AI; attributed reuse of the previous construction.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false

structure NativeStripReferenceData {m : ℕ}
    (G : EuclideanSpace ℝ (Fin (m+1))×ℝ→EuclideanSpace ℝ (Fin (m+1)))
    (hG : ContDiff ℝ ∞ G)
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (M : ℝ)
    (Y : W^{1,2}((⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ :
      Opens (EuclideanSpace ℝ (Fin (m+1)))); EuclideanSpace ℝ (Fin (m+1))))
    (N : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (lo k : ℝ) (hlo : 0≤lo) (hk : 0≤k) (hlok : lo≤k)
    (θ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) where
  V : Set (EuclideanSpace ℝ (Fin (m+1)))
  P : Fin (m+1)→WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))
  T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))
  R : Fin (m+1)→Fin (m+1)→WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))
  isOpen : IsOpen V
  subset : K⊆V
  core : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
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
            ∀ l,wkpBaseCoordinateCLM (R i l) x=0)

def actualNativeStripReferenceData {m : ℕ}
    (G : EuclideanSpace ℝ (Fin (m+1))×ℝ→EuclideanSpace ℝ (Fin (m+1)))
    (hG : ContDiff ℝ ∞ G)
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (M : ℝ)
    (Y : W^{1,2}((⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ :
      Opens (EuclideanSpace ℝ (Fin (m+1)))); EuclideanSpace ℝ (Fin (m+1))))
    (N : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (lo k : ℝ) (hlo : 0≤lo) (hk : 0≤k) (hlok : lo≤k)
    (θ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) :
    NativeStripReferenceData G hG K hK M Y N lo k hlo hk hlok θ :=
  Classical.choice (by
    obtain ⟨V,P,T,R,hV,hKV,hcore⟩ :=
      exists_actual_native_strip_subtracted_reference_fields G hG K hK M Y N lo k hlo hk hlok θ
    exact ⟨⟨V,P,T,R,hV,hKV,hcore⟩⟩)

end WeightedCalderon.CriticalRegularity
