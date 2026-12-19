module

public import NativeReferencePositionRows
public import NativeCappedStripReferenceCore

/-! Actual source constructs every strip/curl/primitive row on its real core.
From the true source-native flux system and genuine smooth datum, ONE
source reference and ONE native strip data object are constructed. Actual
window coordinates, weak datum uniqueness and raw Frechet calculus
discharge EVERY row used by the normal strip energy identity. There is
no primitive-chain/curl/Hessian/trace/energy certificate premise.
The input source system is itself genuinely constructed from the physical
weak state by SourceFullNormalRows. This leaf adds no numerical energy,
boundary oscillation or closure regularity claim.
Codex AI; attributed actual source/native calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 28000000
set_option backward.isDefEq.respectTransparency false

theorem actual_source_native_strip_rows {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (b f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f)
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (hV : IsOpen V) (hKV : K ⊆ V)
    (θ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hθ : EqOn (fun x => θ x) (fun _ => 1) V)
    (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (hH : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f)
    (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1)))
    (CJ : ℝ≥0) (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hsys : NativeFullNormalSystemOn E p ε L b K θ W H J CJ Q S A B GQ GS)
    (lo k M0 M : ℝ) (hlo : 0 ≤ lo) (hk : 0 ≤ k) (hlok : lo ≤ k) (hkM : k ≤ M0) (hMM : M0 < M)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hηK : ∀ x,η.toFun x ≠ 0 → x ∈ K) :
    let D : Opens (EuclideanSpace ℝ (Fin (m+1))) := ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
    let r := smoothTangentDatumField f (Fin.last m)
    let hr := smoothTangentDatumField_contDiff f hf (Fin.last m)
    let Y := nativeWindowCoordinates D θ
    let N := partialDerivCLM (Fin.last m) (W+H)
    let d := actualNativeCappedStripReferenceData E hE hEi p ε L hε hL b hb r hr
      (Fin.last m) K hK hKt M Y N lo k hlo hk hlok θ;
    ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 →
      (∀ l,wkpCoordinateCLM (singleDerivIndex (m+1) l) d.native.T x=
        if lo ≤ wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < k then
          -wkpCoordinateCLM (singleDerivIndex (m+1) l) N x else 0) ∧
      (∀ i,wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (d.native.R i i) x-
        wkpCoordinateCLM (singleDerivIndex (m+1) i) (d.native.R i (Fin.last m)) x=
        if lo ≤ wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < k then
          wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) N x*
            nativeFullReferencePositionRow B H GS (Fin.last m) i i x-
          wkpCoordinateCLM (singleDerivIndex (m+1) i) N x*
            nativeFullReferencePositionRow B H GS (Fin.last m) i (Fin.last m) x else 0) ∧
      ∀ i l,wkpBaseCoordinateCLM (S i) x*wkpCoordinateCLM (singleDerivIndex (m+1) l) d.native.T x=
        wkpBaseCoordinateCLM (d.native.R i l) x-
          wkpCoordinateCLM (singleDerivIndex (m+1) l) (d.native.P i) x := by
  let D : Opens (EuclideanSpace ℝ (Fin (m+1))) := ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
  let r := smoothTangentDatumField f (Fin.last m)
  let hr := smoothTangentDatumField_contDiff f hf (Fin.last m)
  let Y := nativeWindowCoordinates D θ
  let N := partialDerivCLM (Fin.last m) (W+H)
  let d := actualNativeCappedStripReferenceData E hE hEi p ε L hε hL b hb r hr
    (Fin.last m) K hK hKt M Y N lo k hlo hk hlok θ
  have hraw := actual_native_capped_strip_reference_core E hE hEi p ε L hε hL b hb r hr
    (Fin.last m) K hK hKt M Y N lo k hlo hk hlok θ M0 hMM hkM
  have hpos := native_source_reference_position_rows_eq_raw_ae E hE hEi p ε L hε hL b f hb hf
    K hKt θ W H hH J CJ Q S A B GQ GS hsys
  have hRef := native_smooth_full_normal_reference_base_ae D f hf W H hH (Fin.last m)
  obtain ⟨_hJ,_hJc,_hLip,_hJ0,_hrows,_hglobal,htrue,_hLaw⟩ := hsys
  filter_upwards [hraw,hpos,hRef,htrue,
    nativeWindowCoordinates_actual_core_rows D θ V hV hθ] with x hc hp href ht hy
  intro hηx
  have hx := hηK x hηx
  rcases hy (hKV hx) with ⟨hY,hDY⟩
  have hθx : θ.toFun x=1 := hθ (hKV hx)
  have hDθ : ∀ l,PDE.partialDeriv l θ.toFun x=0 := by
    intro l
    have he : θ.toFun =ᶠ[nhds x] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (hV.mem_nhds (hKV hx)) (fun y hy => hθ hy)
    change fderiv ℝ θ.toFun x (EuclideanSpace.single l 1)=0
    have hdf : fderiv ℝ θ.toFun x=0 :=
      he.fderiv_eq.trans (hasFDerivAt_const (1 : ℝ) x).fderiv
    exact congrArg (fun L : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] ℝ =>
      L (EuclideanSpace.single l 1)) hdf
  have hYX : Y.val (baseIndex (m+1) 1) x=x := hY
  have hYK : Y.val (baseIndex (m+1) 1) x ∈ K := by rw [hYX];exact hx
  rcases hc hYK hθx hDθ hDY with ⟨_hP,_hR,_hT,hDT,hchain,hcurl⟩
  have hS := (ht hx).2.1
  change (nativeH1NormalReferenceField D W H (Fin.last m)).val (baseIndex (m+1) 1) x=
    r x+wkpBaseCoordinateCLM N x • EuclideanSpace.single (Fin.last m) 1 at href
  rw [href] at hS
  refine ⟨hDT,?_,?_⟩
  · intro i
    have hh := hcurl i i (Fin.last m)
    rw [hYX] at hh
    have hpi := hp hx i i
    have hpn := hp hx i (Fin.last m)
    dsimp only [r,N,wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply] at hpi hpn hh
    rw [← hpi,← hpn] at hh
    exact hh
  · intro i l
    have hh := hchain i l
    rw [hYX] at hh
    have hsi := hS i
    dsimp only [r,N,wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply] at hsi hh
    rw [← hsi] at hh
    exact hh

end WeightedCalderon.CriticalRegularity
