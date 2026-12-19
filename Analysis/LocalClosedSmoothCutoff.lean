module
public import CompactHalfspaceAmbientExtension
public import SourceExtension
import Mathlib.Tactic
/-! Local closed-domain smoothness can be cut off and extended by ONE ambient
smooth function near a compact boundary patch. The input need be smooth only
within the intersection of the halfspace with its ACTUAL open chart patch.
Reuse: the germ cutoff argument of SourceExtension (Codex AI), Mathlib
Apache-2.0 neighborhood calculus, EllipticPDE's actual compact cutoff and the
pinned BSD-3-Clause OpenAICalderon closed-halfspace extension.
New assembly: Codex AI; physical chart/collar applications remain separate. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set Filter CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem contDiffOn_cutoff_smul_of_open_patch
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S O : Set E) (hO : IsOpen O) (χ : E → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχO : tsupport χ ⊆ O)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f (S ∩ O)) :
    ContDiffOn ℝ ∞ (fun x => χ x • f x) S := by
  intro x hx
  by_cases hxo : x ∈ O
  · have hfS : ContDiffWithinAt ℝ ∞ f S x :=
      (hf x ⟨hx,hxo⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hO.mem_nhds hxo)))
    simpa only [Pi.smul_apply] using! hχ.contDiffWithinAt.smul hfS
  · have hxχ : x ∉ tsupport χ := fun hs => hxo (hχO hs)
    have hχzero := notMem_tsupport_iff_eventuallyEq.mp hxχ
    have hZero : (fun y => χ y • f y) =ᶠ[𝓝 x] fun _ => (0 : F) := by
      filter_upwards [hχzero] with y hy
      change χ y=0 at hy
      change χ y • f y=0
      rw [hy,zero_smul]
    have hc : ContDiffAt ℝ ∞ (fun _ : E => (0 : F)) x := contDiffAt_const
    exact (hc.congr_of_eventuallyEq hZero).contDiffWithinAt

theorem exists_ambient_smooth_extension_near_compact_local_halfspace
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (K : Set P) (hK : IsCompact K) (O : Set (P × ℝ)) (hO : IsOpen O)
    (hKO : K ×ˢ ({0} : Set ℝ) ⊆ O)
    (f : P × ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ f (lowerHalfSpace P ∩ O)) :
    ∃ V : Set (P × ℝ),IsOpen V ∧ K ×ˢ ({0} : Set ℝ) ⊆ V ∧ V ⊆ O ∧
      ∃ F : P × ℝ → ℝ,ContDiff ℝ ∞ F ∧ EqOn F f (V ∩ lowerHalfSpace P) := by
  obtain ⟨χ,V₀,hχ,_hχc,hχO,hV₀,hKV₀,hV₀O,hχone,_hχrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      (K ×ˢ ({0} : Set ℝ)) O (hK.prod isCompact_singleton) hO hKO
  let G (q : P × ℝ) := χ q*f q
  have hG : ContDiffOn ℝ ∞ G (lowerHalfSpace P) := by
    simpa only [G,smul_eq_mul] using!
      contDiffOn_cutoff_smul_of_open_patch (lowerHalfSpace P) O hO χ hχ hχO f hf
  obtain ⟨W,hW,hKW,F,hF,hFG⟩ :=
    exists_ambient_smooth_extension_near_compact_halfspace K hK G hG
  refine ⟨(W ×ˢ univ) ∩ V₀,(hW.prod isOpen_univ).inter hV₀,
    (fun q hq => ⟨⟨hKW hq.1,mem_univ _⟩,hKV₀ hq⟩),
    (fun q hq => hV₀O hq.2),F,hF,?_⟩
  intro q hq
  rw [hFG (show q ∈ W ×ˢ Iic 0 from ⟨hq.1.1.1,hq.2.2⟩)]
  change χ q*f q=f q
  rw [hχone hq.1.2,one_mul]

end WeightedCalderon.InterfaceGluing
