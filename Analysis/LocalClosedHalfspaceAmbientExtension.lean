module
public import CompactHalfspaceAmbientExtension
public import SourceExtension
import Mathlib.Tactic
/-! ONE true smooth ambient scalar extension near an entire compact subset
of a local closed-halfspace window. The original scalar is required smooth
only within that local closed set. A genuine full-space compact cutoff is
constructed; projection of its actual compact support bounds ALL normal-jet
supports. The proved OpenAICalderon smooth jet realization then gives ONE
infinite-order extension. A post-cutoff makes the output genuinely compact
and supported in the original window. No per-order choices, global-halfspace
regularity or jet-support certificate is supplied.
Reuse: OpenAICalderon ClosedHalfSpaceExtension
(BSD-3-Clause), actual project compact cutoff and Mathlib locality (Apache-2.0).
New relative localization/assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set Filter CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem contDiffOn_order_zero_off_closed_of_local
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : ℕ∞) (S U K : Set E) (hU : IsOpen U) (hK : IsClosed K) (hKU : K⊆U)
    (f : E → F) (hf : ContDiffOn ℝ d f (S∩U)) (hz : ∀ x∉K,f x=0) :
    ContDiffOn ℝ d f S := by
  intro x hx
  by_cases hxU : x∈U
  · exact (contDiffWithinAt_inter (hU.mem_nhds hxU)).mp (hf x ⟨hx,hxU⟩)
  · have hxK : x∉K := fun h => hxU (hKU h)
    have he : f =ᶠ[nhds x] fun _ => (0 : F) := by
      filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
      exact hz y hy
    exact ((contDiffAt_const : ContDiffAt ℝ d (fun _ : E => (0 : F)) x).congr_of_eventuallyEq he).contDiffWithinAt

theorem exists_compact_smooth_extension_near_local_halfspace
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (K U : Set (P×ℝ)) (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U)
    (f : P×ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (lowerHalfSpace P∩U)) :
    ∃ V : Set (P×ℝ),IsOpen V ∧ K⊆V ∧ V⊆U ∧
      ∃ F : P×ℝ → ℝ,ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
        tsupport F⊆U ∧ EqOn F f (V∩lowerHalfSpace P) := by
  obtain ⟨χ,V,hχ,hχc,hχU,hV,hKV,hVU,hχone,_hχrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact K U hK hU hKU
  let G (q : P×ℝ) := χ q*f q
  have hZero (q : P×ℝ) (hq : q∉tsupport χ) : G q=0 := by
    dsimp only [G]
    rw [image_eq_zero_of_notMem_tsupport hq,zero_mul]
  have hG : ContDiffOn ℝ ∞ G (lowerHalfSpace P) :=
    contDiffOn_order_zero_off_closed_of_local (⊤ : ℕ∞) (lowerHalfSpace P) U (tsupport χ)
      hU (isClosed_tsupport _) hχU G (hχ.contDiffOn.mul hf) hZero
  let a (k : ℕ) (p : P) :=
    iteratedFDerivWithin ℝ k G (lowerHalfSpace P) (p,0) (fun _ => (0,1))
  have hProj : IsCompact (Prod.fst '' tsupport χ) := hχc.image continuous_fst
  have hSupp (k : ℕ) : HasCompactSupport (a k) := by
    apply hProj.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hProj.isClosed
    intro p hp
    by_contra hout
    have hPair : (p,(0 : ℝ))∉tsupport χ :=
      fun h => hout ⟨(p,0),h,rfl⟩
    have heq : G =ᶠ[nhds (p,(0 : ℝ))] fun _ => 0 := by
      have hχzero := notMem_tsupport_iff_eventuallyEq.mp hPair
      filter_upwards [hχzero] with q hq
      change χ q*f q=0
      change χ q=0 at hq
      rw [hq,zero_mul]
    have hw : G =ᶠ[nhdsWithin (p,(0 : ℝ)) (lowerHalfSpace P)] fun _ => 0 :=
      heq.filter_mono nhdsWithin_le_nhds
    have hd := hw.iteratedFDerivWithin_eq (𝕜 := ℝ) heq.eq_of_nhds k
    have hz : a k p=0 := by
      dsimp only [a]
      rw [hd]
      simp
    exact hp hz
  obtain ⟨F,hF,hFG⟩ := exists_contDiff_extension_lowerHalfSpace hG hSupp
  refine ⟨V,hV,hKV,hVU,(fun q => χ q*F q),hχ.mul hF,hχc.mul_right,
    tsupport_mul_subset_left.trans hχU,?_⟩
  intro q hq
  change χ q*F q=f q
  rw [hχone hq.1,one_mul,hFG hq.2]
  change χ q*f q=f q
  rw [hχone hq.1,one_mul]

end WeightedCalderon.InterfaceGluing
