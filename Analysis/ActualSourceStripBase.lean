module

public import NativeCappedStripReferenceCore
public import NativeSmoothTangentDatum
public import NativeWindowCoordinates

/-! Literal base value of the SAME constructed source-native strip on K.
Actual window coordinates, the true cutoff-one germ and the real compact
reference extension give k-min(max(N,lo),k) on the whole source core,
including cutoff topological supports. No tail-height/value certificate
or numerical estimate is supplied.
Codex AI; attributed actual source/window construction.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

theorem actual_source_native_strip_base_ae {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (b f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f)
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (hV : IsOpen V) (hKV : K ⊆ V)
    (θ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hθ : EqOn (fun x => θ x) (fun _ => 1) V)
    (N : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (lo k M0 M : ℝ) (hlo : 0 ≤ lo) (hk : 0 ≤ k) (hlok : lo ≤ k)
    (hkM : k ≤ M0) (hMM : M0 < M) :
    let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
      ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
    let r := smoothTangentDatumField f (Fin.last m)
    let hr := smoothTangentDatumField_contDiff f hf (Fin.last m)
    let Y := nativeWindowCoordinates D θ
    let d := actualNativeCappedStripReferenceData E hE hEi p ε L hε hL b hb r hr
      (Fin.last m) K hK hKt M Y N lo k hlo hk hlok θ;
    ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ K →
      wkpBaseCoordinateCLM d.native.T x=
        k-min (max (wkpBaseCoordinateCLM N x) lo) k := by
  intro D r hr Y d
  have hraw := actual_native_capped_strip_reference_core E hE hEi p ε L hε hL b hb r hr
    (Fin.last m) K hK hKt M Y N lo k hlo hk hlok θ M0 hMM hkM
  filter_upwards [hraw,nativeWindowCoordinates_actual_core_rows D θ V hV hθ] with x hc hy
  intro hx
  rcases hy (hKV hx) with ⟨hY,hDY⟩
  have hθx : θ.toFun x=1 := hθ (hKV hx)
  have hDθ : ∀ l,PDE.partialDeriv l θ.toFun x=0 := by
    intro l
    have he : θ.toFun =ᶠ[nhds x] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (hV.mem_nhds (hKV hx)) (fun y hy => hθ hy)
    have hdf : fderiv ℝ θ.toFun x=0 :=
      he.fderiv_eq.trans (hasFDerivAt_const (1 : ℝ) x).fderiv
    change fderiv ℝ θ.toFun x (EuclideanSpace.single l 1)=0
    exact congrArg (fun L : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] ℝ =>
      L (EuclideanSpace.single l 1)) hdf
  have hYK : Y.val (baseIndex (m+1) 1) x∈K := by rw [hY];exact hx
  rcases hc hYK hθx hDθ hDY with ⟨_hP,_hR,hT,_hDT,_hchain,_hcurl⟩
  exact hT

end WeightedCalderon.CriticalRegularity
