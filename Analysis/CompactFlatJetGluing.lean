module
public import HalfspaceSmoothJetJoin
public import SourceExtension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic
/-! A parameter cutoff turns actual locally vanishing one-sided jets into
global flat jets, then produces ONE genuine ambient smooth zero extension.
The full jet hypotheses are retained; no glued-smoothness certificate is used.
Reuse: the preceding closed-cover Taylor gluing, Mathlib's proved Leibniz
norm bound/germ calculus, and EllipticPDE's compact cutoffs (Apache-2.0).
New assembly: Codex AI, for the common metric collar of manuscript4.2. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set Filter CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem iteratedFDerivWithin_cutoff_flat_eq_zero
    (O : Set P) (χ : P → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχO : tsupport χ ⊆ O)
    (f : P × ℝ → F) (hf : ContDiffOn ℝ ∞ f (lowerHalfSpace P))
    (hFlat : ∀ (k : ℕ) (p : P),p ∈ O →
      iteratedFDerivWithin ℝ k f (lowerHalfSpace P) (p,0)=0) :
    ∀ (k : ℕ) (p : P),
      iteratedFDerivWithin ℝ k (fun q => χ q.1 • f q)
        (lowerHalfSpace P) (p,0)=0 := by
  intro k p
  by_cases hp : p ∈ tsupport χ
  · have hz (i : ℕ) := hFlat i p (hχO hp)
    have hb := norm_iteratedFDerivWithin_smul_le
      (hχ.comp contDiff_fst).contDiffOn hf uniqueDiffOn_lowerHalfSpace
      (show (p,(0 : ℝ)) ∈ lowerHalfSpace P from ⟨mem_univ _,le_rfl⟩)
      (n := k) (by simp)
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [hz,norm_zero,mul_zero,Finset.sum_const_zero] using! hb
  · have hχzero := notMem_tsupport_iff_eventuallyEq.mp hp
    have hgerm : (fun q : P × ℝ => χ q.1 • f q) =ᶠ[𝓝 (p,(0 : ℝ))]
        fun _ => (0 : F) := by
      filter_upwards [hχzero.comp_tendsto continuous_fst.continuousAt] with q hq
      change χ q.1=0 at hq
      rw [hq,zero_smul]
    have hw := hgerm.filter_mono
      (nhdsWithin_le_nhds : 𝓝[lowerHalfSpace P] (p,(0 : ℝ)) ≤ 𝓝 (p,0))
    rw [hw.iteratedFDerivWithin_eq (𝕜 := ℝ) hgerm.eq_of_nhds k]
    simp

theorem contDiff_cutoff_flat_halfspace_join
    (O : Set P) (χ : P → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχO : tsupport χ ⊆ O)
    (f : P × ℝ → F) (hf : ContDiffOn ℝ ∞ f (lowerHalfSpace P))
    (hFlat : ∀ (k : ℕ) (p : P),p ∈ O →
      iteratedFDerivWithin ℝ k f (lowerHalfSpace P) (p,0)=0) :
    ContDiff ℝ ∞
      (smoothJetJoin (fun q => χ q.1 • f q) (fun _ => (0 : F))) := by
  refine contDiff_smoothJetJoin (fun q => χ q.1 • f q) (fun _ => 0) ?_ contDiffOn_const ?_
  · simpa only [Function.comp_apply,Pi.smul_apply] using! ((hχ.comp contDiff_fst).contDiffOn).smul hf
  intro k p
  rw [iteratedFDerivWithin_cutoff_flat_eq_zero O χ hχ hχO f hf hFlat k p]
  simp

end WeightedCalderon.InterfaceGluing
