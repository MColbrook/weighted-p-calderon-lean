module
public import CanonicalFlatNormalPaste
public import LocalClosedSmoothCutoff
import Mathlib.Tactic

/-! Local smoothness of the canonical pointwise paste from actual normal jets.
The branches need be smooth only on their actual open coordinate patch. A
compact cutoff, constructed in the proof, reduces to the checked flat paste.
Reuse: CanonicalFlatNormalPaste, LocalClosedSmoothCutoff, Mathlib Apache-2.0,
EllipticPDE compact cutoffs Apache-2.0, and the attributed OpenAICalderon
BSD-3-Clause Taylor symmetry argument. Assembly: Codex AI.
Genuine native normal-jet equality remains an explicit hypothesis. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set Filter CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiffAt_smoothJetJoin_of_local_normal_jets
    (S : Set (P × ℝ)) (hS : IsOpen S)
    (O : Set P) (hO : IsOpen O) (f g : P × ℝ → F)
    (hf : ContDiffOn ℝ ∞ f (lowerHalfSpace P ∩ S))
    (hg : ContDiffOn ℝ ∞ g S)
    (hNormal : ∀ (k : ℕ) (y : P), y ∈ O →
      iteratedFDerivWithin ℝ k f (lowerHalfSpace P) (y,0) (fun _ => (0,1)) =
        iteratedFDerivWithin ℝ k g (lowerHalfSpace P) (y,0) (fun _ => (0,1)))
    (p : P) (hp : p ∈ O) (hpS : (p,(0 : ℝ)) ∈ S) :
    ContDiffAt ℝ ∞ (smoothJetJoin f g) (p,0) := by
  classical
  obtain ⟨χ,V,hχ,_hχc,hχS,hV,hpV,_hVS,hχone,_hRange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      ({(p,(0 : ℝ))} : Set (P × ℝ)) S isCompact_singleton hS
      (singleton_subset_iff.mpr hpS)
  let pad (a : P × ℝ → F) := fun q => χ q • a q
  have hPadF : ContDiffOn ℝ ∞ (pad f) (lowerHalfSpace P) :=
    contDiffOn_cutoff_smul_of_open_patch (lowerHalfSpace P) S hS χ hχ hχS f hf
  have hgU : ContDiffOn ℝ ∞ g ((univ : Set (P × ℝ)) ∩ S) :=
    hg.mono (inter_subset_right)
  have hPadG : ContDiff ℝ ∞ (pad g) :=
    contDiffOn_univ.mp
      (contDiffOn_cutoff_smul_of_open_patch univ S hS χ hχ hχS g hgU)
  let O' : Set P := O ∩ (fun y : P => (y,(0 : ℝ))) ⁻¹' V
  have hO' : IsOpen O' :=
    hO.inter (hV.preimage (continuous_id.prodMk continuous_const))
  have hp' : p ∈ O' := ⟨hp,hpV (mem_singleton _)⟩
  have hPadEq (a : P × ℝ → F) : EqOn (pad a) a V := by
    intro q hq
    change χ q • a q = a q
    rw [hχone hq,one_smul]
  have hPadJets (a : P × ℝ → F) (k : ℕ) (y : P) (hy : y ∈ O') :
      iteratedFDerivWithin ℝ k (pad a) (lowerHalfSpace P) (y,0) =
        iteratedFDerivWithin ℝ k a (lowerHalfSpace P) (y,0) := by
    have hGerm : pad a =ᶠ[𝓝 (y,(0 : ℝ))] a := by
      filter_upwards [hV.mem_nhds hy.2] with q hq
      exact hPadEq a hq
    exact (hGerm.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq
      (𝕜 := ℝ) (hPadEq a hy.2) k
  have hPadNormal (k : ℕ) (y : P) (hy : y ∈ O') :
      iteratedFDerivWithin ℝ k (pad f) (lowerHalfSpace P) (y,0)
          (fun _ => (0,1)) =
        iteratedFDerivWithin ℝ k (pad g) (lowerHalfSpace P) (y,0)
          (fun _ => (0,1)) := by
    rw [hPadJets f k y hy,hPadJets g k y hy]
    exact hNormal k y hy.1
  have hSmooth : ContDiffAt ℝ ∞ (smoothJetJoin (pad f) (pad g)) (p,0) :=
    contDiffAt_smoothJetJoin_of_normal_jets_on O' hO' (pad f) (pad g)
      hPadF hPadG hPadNormal p hp'
  have hGerm : smoothJetJoin f g =ᶠ[𝓝 (p,(0 : ℝ))]
      smoothJetJoin (pad f) (pad g) := by
    filter_upwards [hV.mem_nhds hp'.2] with q hq
    by_cases hs : q ∈ lowerHalfSpace P
    · simp only [smoothJetJoin,Set.piecewise_eq_of_mem _ _ _ hs,hPadEq f hq]
    · simp only [smoothJetJoin,Set.piecewise_eq_of_notMem _ _ _ hs,hPadEq g hq]
  exact hSmooth.congr_of_eventuallyEq hGerm

end WeightedCalderon.InterfaceGluing
