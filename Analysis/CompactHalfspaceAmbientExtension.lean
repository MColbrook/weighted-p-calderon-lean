module
public import Proof.CalderonN.ClosedHalfSpaceExtension
public import Proof.CalderonN.CompactSmoothExtension
import Mathlib.Tactic
/-! ONE ambient smooth extension near a compact part of a closed halfspace.
Boundary-jet support is CONSTRUCTED by an actual parameter cutoff; no per-order
extension choices or compact-jet certificate is supplied.
Reuse: OpenAICalderon genuine smooth jet realization/closed-halfspace extension
and compact smooth cutoff (BSD-3-Clause), Mathlib germ calculus (Apache-2.0).
New assembly: Codex AI; auxiliary to manuscript4.2/6.2. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set Filter CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_smooth_extension_of_parameter_cutoff
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (χ : P → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (f : P × ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (lowerHalfSpace P)) :
    ∃ F : P × ℝ → ℝ,ContDiff ℝ ∞ F ∧
      EqOn F (fun q => χ q.1*f q) (lowerHalfSpace P) := by
  let G (q : P × ℝ) := χ q.1*f q
  have hG : ContDiffOn ℝ ∞ G (lowerHalfSpace P) :=
    ((hχ.comp contDiff_fst).contDiffOn).mul hf
  have hZero (p : P) (hp : p ∉ tsupport χ) :
      G =ᶠ[𝓝 (p,(0 : ℝ))] fun _ => 0 := by
    have hχzero := notMem_tsupport_iff_eventuallyEq.mp hp
    filter_upwards [hχzero.comp_tendsto continuous_fst.continuousAt] with q hq
    change χ q.1*f q=0
    change χ q.1 = 0 at hq
    rw [hq,zero_mul]
  let a (k : ℕ) (p : P) :=
    iteratedFDerivWithin ℝ k G (lowerHalfSpace P) (p,0) (fun _ => (0,1))
  have hSupp (k : ℕ) : HasCompactSupport (a k) := by
    apply hχc.isCompact.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport χ)
    intro p hp
    by_contra hout
    have heq := hZero p hout
    have hw : G =ᶠ[𝓝[lowerHalfSpace P] (p,(0 : ℝ))] fun _ => 0 :=
      heq.filter_mono nhdsWithin_le_nhds
    have hd := hw.iteratedFDerivWithin_eq (𝕜 := ℝ) heq.eq_of_nhds k
    have hz : a k p=0 := by
      dsimp only [a]
      rw [hd]
      simp
    exact hp hz
  exact exists_contDiff_extension_lowerHalfSpace hG hSupp

theorem exists_ambient_smooth_extension_near_compact_halfspace
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (K : Set P) (hK : IsCompact K) (f : P × ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ f (lowerHalfSpace P)) :
    ∃ W : Set P,IsOpen W ∧ K ⊆ W ∧
      ∃ F : P × ℝ → ℝ,ContDiff ℝ ∞ F ∧ EqOn F f (W ×ˢ Iic 0) := by
  obtain ⟨χ,hχ,hχc,W,hW,hKW,_hWU,hχone⟩ :=
    exists_contDiff_extension_near_compact (U := (univ : Set P))
      isOpen_univ hK (subset_univ K) (f := fun _ : P => (1 : ℝ)) contDiffOn_const
  obtain ⟨F,hF,hFG⟩ := exists_smooth_extension_of_parameter_cutoff χ hχ hχc f hf
  refine ⟨W,hW,hKW,F,hF,?_⟩
  intro q hq
  rw [hFG (show q ∈ lowerHalfSpace P from ⟨mem_univ _,hq.2⟩)]
  change χ q.1*f q=f q
  rw [hχone hq.1,one_mul]

end WeightedCalderon.InterfaceGluing
