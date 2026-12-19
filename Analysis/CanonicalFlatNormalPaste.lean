module
public import PureNormalBoundaryJets
public import SourceExtension
import Mathlib.Tactic

/-! The canonical, pointwise piecewise paste is smooth at a flat interface from
actual equality of pure normal jets on an open face patch. The exterior branch
is the original smooth field; no existential exterior extension is selected.
Reuse: independently checked PureNormalBoundaryJets and CompactFlatJetGluing,
the pinned BSD-3-Clause OpenAICalderon Taylor symmetry argument, Mathlib
(Apache-2.0), and EllipticPDE compact cutoffs (Apache-2.0).
New assembly: Codex AI. A genuine jet agreement premise
is explicit. This file does not derive that premise from nonlinear DATA. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set Filter CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiffAt_smoothJetJoin_of_normal_jets_on
    (O : Set P) (hO : IsOpen O) (f g : P × ℝ → F)
    (hf : ContDiffOn ℝ ∞ f (lowerHalfSpace P))
    (hg : ContDiff ℝ ∞ g)
    (hNormal : ∀ (k : ℕ) (p : P), p ∈ O →
      iteratedFDerivWithin ℝ k f (lowerHalfSpace P) (p,0) (fun _ => (0,1)) =
        iteratedFDerivWithin ℝ k g (lowerHalfSpace P) (p,0) (fun _ => (0,1)))
    (p : P) (hp : p ∈ O) :
    ContDiffAt ℝ ∞ (smoothJetJoin f g) (p,0) := by
  classical
  have hgS : ContDiffOn ℝ ∞ g (lowerHalfSpace P) := hg.contDiffOn
  have hAll := iteratedFDerivWithin_eq_of_normal_jets_eq_on O hO f g hf
    hgS hNormal
  have hSub (k : ℕ) (y : P) :
      iteratedFDerivWithin ℝ k (f-g) (lowerHalfSpace P) (y,0) =
        iteratedFDerivWithin ℝ k f (lowerHalfSpace P) (y,0) -
          iteratedFDerivWithin ℝ k g (lowerHalfSpace P) (y,0) :=
    iteratedFDerivWithin_sub_apply
      ((hf.contDiffWithinAt ⟨mem_univ _,le_rfl⟩).of_le (by simp))
      ((hgS.contDiffWithinAt ⟨mem_univ _,le_rfl⟩).of_le (by simp))
      uniqueDiffOn_lowerHalfSpace ⟨mem_univ _,le_rfl⟩
  have hFlat (k : ℕ) (y : P) (hy : y ∈ O) :
      iteratedFDerivWithin ℝ k (f-g) (lowerHalfSpace P) (y,0) = 0 := by
    rw [hSub, hAll k y hy, sub_self]
  obtain ⟨χ,V,hχ,_hχc,hχO,hV,hpV,_hVO,hχone,_hRange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      ({p} : Set P) O isCompact_singleton hO (singleton_subset_iff.mpr hp)
  have hχp : p ∈ V := hpV (mem_singleton p)
  have hSmooth : ContDiff ℝ ∞
      (fun q : P × ℝ => smoothJetJoin (fun z => χ z.1 • (f-g) z)
        (fun _ => (0 : F)) q + g q) :=
    (contDiff_cutoff_flat_halfspace_join O χ hχ hχO (f-g)
      (hf.sub hgS) hFlat).add hg
  have hGerm : smoothJetJoin f g =ᶠ[𝓝 (p,(0 : ℝ))]
      (fun q : P × ℝ => smoothJetJoin (fun z => χ z.1 • (f-g) z)
        (fun _ => (0 : F)) q + g q) := by
    filter_upwards [(hV.preimage continuous_fst).mem_nhds hχp] with q hq
    have hχq : χ q.1 = 1 := hχone hq
    by_cases hs : q ∈ lowerHalfSpace P
    · simp only [smoothJetJoin,Set.piecewise_eq_of_mem _ _ _ hs,
        hχq,one_smul,Pi.sub_apply,sub_add_cancel]
    · simp only [smoothJetJoin,Set.piecewise_eq_of_notMem _ _ _ hs,zero_add]
  exact hSmooth.contDiffAt.congr_of_eventuallyEq hGerm

end WeightedCalderon.InterfaceGluing
