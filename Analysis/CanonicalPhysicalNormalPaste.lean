module
public import LocalCanonicalFlatNormalPaste
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic

/-! A canonical physical pointwise paste is smooth at an actual interface
point. The proof pulls this SAME function back through a genuine smooth
partial homeomorphism, applies the proved local normal-jet paste, and uses the
actual smooth inverse. No desired glued-smoothness certificate or ambient
extension is supplied. The two coordinate compositions need be smooth only on
the actual open source patch. Pure native normal-jet agreement is explicit.
Reuse: the preceding attributed flat-jet paste and pinned Mathlib Apache-2.0
local calculus/homeomorphisms. Assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set Filter CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def physicalNormalPaste (Ω : Set E) (inside outside : E → F) : E → F := by
  classical
  exact Ω.piecewise inside outside

theorem contDiffAt_physicalNormalPaste_of_actual_chart_normal_jets
    (Ω : Set E) (inside outside : E → F)
    (e : OpenPartialHomeomorph (P × ℝ) E)
    (hInverse : ContDiffOn ℝ ∞ e.symm e.target)
    (S : Set (P × ℝ)) (hS : IsOpen S) (hSe : S ⊆ e.source)
    (hOutside : ContDiffOn ℝ ∞ (outside ∘ e) S)
    (hInside : ContDiffOn ℝ ∞ (inside ∘ e) S)
    (hSide : ∀ q ∈ e.source, e q ∈ Ω ↔ 0 < q.2)
    (O : Set P) (hO : IsOpen O)
    (hNormal : ∀ (k : ℕ) (y : P), y ∈ O →
      iteratedFDerivWithin ℝ k (outside ∘ e) (lowerHalfSpace P) (y,0)
          (fun _ => (0,1)) =
        iteratedFDerivWithin ℝ k (inside ∘ e) (lowerHalfSpace P) (y,0)
          (fun _ => (0,1)))
    (p : P) (hp : p ∈ O) (hpS : (p,(0 : ℝ)) ∈ S) :
    ContDiffAt ℝ ∞ (physicalNormalPaste Ω inside outside) (e (p,0)) := by
  classical
  let J := smoothJetJoin (outside ∘ e) (inside ∘ e)
  have hpE : (p,(0 : ℝ)) ∈ e.source := hSe hpS
  have hzT : e (p,(0 : ℝ)) ∈ e.target := e.map_source hpE
  have hJ : ContDiffAt ℝ ∞ J (p,0) :=
    contDiffAt_smoothJetJoin_of_local_normal_jets S hS O hO
      (outside ∘ e) (inside ∘ e) (hOutside.mono inter_subset_right)
      hInside hNormal p hp hpS
  have hJ' : ContDiffAt ℝ ∞ J (e.symm (e (p,0))) := by
    rw [e.left_inv hpE]
    exact hJ
  have hc : ContDiffAt ℝ ∞ (fun z => J (e.symm z)) (e (p,0)) :=
    hJ'.comp (e (p,0)) (hInverse.contDiffAt (e.open_target.mem_nhds hzT))
  have hGerm : physicalNormalPaste Ω inside outside =ᶠ[𝓝 (e (p,0))]
      fun z => J (e.symm z) := by
    filter_upwards [e.open_target.mem_nhds hzT] with z hz
    have hqE : e.symm z ∈ e.source := e.symm.map_source hz
    have hSideZ : z ∈ Ω ↔ 0 < (e.symm z).2 := by
      simpa only [e.right_inv hz] using hSide (e.symm z) hqE
    change Ω.piecewise inside outside z =
      (lowerHalfSpace P).piecewise (outside ∘ e) (inside ∘ e) (e.symm z)
    by_cases hs : e.symm z ∈ lowerHalfSpace P
    · have hn : z ∉ Ω := fun hzΩ => (not_lt_of_ge hs.2) (hSideZ.mp hzΩ)
      rw [Set.piecewise_eq_of_notMem _ _ _ hn,
        Set.piecewise_eq_of_mem _ _ _ hs]
      exact (congrArg outside (e.right_inv hz)).symm
    · have hPos : 0 < (e.symm z).2 := by
        apply lt_of_not_ge
        exact fun hn => hs ⟨mem_univ _,hn⟩
      rw [Set.piecewise_eq_of_mem _ _ _ (hSideZ.mpr hPos),
        Set.piecewise_eq_of_notMem _ _ _ hs]
      exact (congrArg inside (e.right_inv hz)).symm
  exact hc.congr_of_eventuallyEq hGerm

end WeightedCalderon.InterfaceGluing
