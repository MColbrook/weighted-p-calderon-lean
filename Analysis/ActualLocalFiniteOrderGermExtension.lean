module
public import ActualZeroPreservingCompactSmoothExtension
public import Mathlib.Geometry.Manifold.PartitionOfUnity
/-! A genuine finite-order germ has a compact ambient extension of the SAME
finite order. Only finite k is used: no fixed smooth neighborhood is inferred
from ContDiffAt infinity. The true scalar cutoff preserves the full germ, so
all actual derivatives there agree. This is an attributed finite-order
adaptation of the OpenAICalderon BSD-3/project compact cutoff proof and Mathlib
finite local ContDiff theorem; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem exists_actual_compact_finite_order_extension_of_germ
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (f : E → F) (x0 : E) (hf : ContDiffAt ℝ (k : ℕ∞ω) f x0) :
    ∃ g : E → F, ContDiff ℝ (k : ℕ∞ω) g ∧ HasCompactSupport g ∧ g =ᶠ[𝓝 x0] f := by
  obtain ⟨O,hO,hxO,hfO⟩ := hf.contDiffOn' le_rfl (by simp)
  have hfO' : ContDiffOn ℝ (k : ℕ∞ω) f O := by simpa only [insert_eq_of_mem (mem_univ x0),univ_inter] using hfO
  have hKO : ({x0} : Set E) ⊆ O := singleton_subset_iff.mpr hxO
  obtain ⟨W,hW,hKW,hWO,hWK⟩ := exists_open_between_and_isCompact_closure isCompact_singleton hO hKO
  obtain ⟨V,hV,hKV,hVW,_⟩ := exists_open_between_and_isCompact_closure isCompact_singleton hW hKW
  obtain ⟨χ,hχ,_,hSupp,hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hW isClosed_closure hVW
  let g (x : E) := χ x • f x
  have hOff (x : E) (hx : x ∉ W) : g x=0 := by
    have hz : χ x=0 := by
      by_contra hn
      exact hx (by rw [←hSupp];exact hn)
    simp only [g,hz,zero_smul]
  have hg : ContDiff ℝ (k : ℕ∞ω) g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ O
    · exact (hχ.of_le (by simp)).contDiffAt.smul (hfO'.contDiffAt (hO.mem_nhds hx))
    · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      have hC : x ∉ closure W := fun hxW => hx (hWO hxW)
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hC] with y hy
      exact hOff y (fun h => hy (subset_closure h))
  have hgc : HasCompactSupport g := by
    apply hWK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra hn
    exact hx (hOff x (fun h => hn (subset_closure h)))
  refine ⟨g,hg,hgc,?_⟩
  filter_upwards [hV.mem_nhds (hKV (mem_singleton x0))] with y hy
  have he := (hOne y).mp (subset_closure hy)
  change χ y • f y=f y
  rw [he,one_smul]

end WeightedCalderon.CriticalRegularity
