module

public import NativeStripReferenceData
public import SmoothCappedNormalReferenceFlux

/-! ONE actually constructed native strip data object for the raw capped source.
The globally smooth joint reference is genuinely produced from the raw
smooth chart target, datum and compact window. Its values and actual
Frechet rows agree on the source core. The SAME actual two-level native
data object is then constructed from it. Neither a smooth extension,
primitive data, derivative match nor trace-support certificate is supplied.
Codex AI; attributed smooth/local native construction.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

structure NativeCappedStripReferenceData {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (p ε L : ℝ) (hε : 0<ε) (hL : 0<L)
    (b : EuclideanSpace ℝ (Fin (m+1))→ℝ) (hb : ContDiff ℝ ∞ b)
    (r : EuclideanSpace ℝ (Fin (m+1))→EuclideanSpace ℝ (Fin (m+1)))
    (hr : ContDiff ℝ ∞ r) (j : Fin (m+1))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K⊆E.target)
    (M : ℝ)
    (Y : W^{1,2}((⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ :
      Opens (EuclideanSpace ℝ (Fin (m+1)))); EuclideanSpace ℝ (Fin (m+1))))
    (N : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (lo k : ℝ) (hlo : 0≤lo) (hk : 0≤k) (hlok : lo≤k)
    (θ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) where
  V0 : Set (EuclideanSpace ℝ (Fin (m+1)))
  G : EuclideanSpace ℝ (Fin (m+1))×ℝ→EuclideanSpace ℝ (Fin (m+1))
  isOpen : IsOpen V0
  subset : K⊆V0
  target : V0⊆E.target
  smooth : ContDiff ℝ ∞ G
  value : ∀ y∈V0,∀ s : ℝ,|s|≤M →
    G (y,s)=cappedUnshiftedChartFlux E p ε L b (y,r y+s • EuclideanSpace.single j 1)
  derivative : ∀ y∈V0,∀ s : ℝ,|s|<M →
    fderiv ℝ G (y,s)=
      fderiv ℝ (normalReferenceFlux (cappedUnshiftedChartFlux E p ε L b) r j) (y,s)
  native : NativeStripReferenceData G smooth K hK M Y N lo k hlo hk hlok θ

def actualNativeCappedStripReferenceData {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (p ε L : ℝ) (hε : 0<ε) (hL : 0<L)
    (b : EuclideanSpace ℝ (Fin (m+1))→ℝ) (hb : ContDiff ℝ ∞ b)
    (r : EuclideanSpace ℝ (Fin (m+1))→EuclideanSpace ℝ (Fin (m+1)))
    (hr : ContDiff ℝ ∞ r) (j : Fin (m+1))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K⊆E.target)
    (M : ℝ)
    (Y : W^{1,2}((⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ :
      Opens (EuclideanSpace ℝ (Fin (m+1)))); EuclideanSpace ℝ (Fin (m+1))))
    (N : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (lo k : ℝ) (hlo : 0≤lo) (hk : 0≤k) (hlok : lo≤k)
    (θ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) :
    NativeCappedStripReferenceData E hE hEi p ε L hε hL b hb r hr j K hK hKt M Y N lo k hlo hk hlok θ :=
  Classical.choice (by
    obtain ⟨V0,G,hV0,hKV0,hV0t,hG,hvalue,hderivative⟩ :=
      exists_actual_smooth_capped_normal_reference_flux E hE hEi p ε L hε hL b hb r hr j K hK hKt M
    let native := actualNativeStripReferenceData G hG K hK M Y N lo k hlo hk hlok θ
    exact ⟨⟨V0,G,hV0,hKV0,hV0t,hG,hvalue,hderivative,native⟩⟩)

end WeightedCalderon.CriticalRegularity
