module
public import PhysicalChartTestExtension

/-! Actual joint parameter smoothness of compactly supported physical chart
trials. A genuine local smooth inverse suffices: on its target the true
composition is smooth; off the compact physical image there is an actual zero
neighbourhood for EVERY parameter. No globally smooth total inverse or
smoothness certificate for the zero extension is assumed.
Codex AI; attributed physical zero-extension and
Mathlib local smoothness/compact image proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem physicalChartZeroExtension_joint_contDiff
    (Ψ : OpenPartialHomeomorph (Space n) (Space n))
    (hΨi : ContDiffOn ℝ ∞ Ψ.symm Ψ.target)
    (v : P × Space n → F) (hv : ContDiff ℝ ∞ v)
    (L : Set (Space n)) (hL : IsCompact L) (hLO : L⊆Ψ.source)
    (hv0 : ∀ p x,x∉L → v (p,x)=0) :
    ContDiff ℝ ∞ (fun q : P × Space n =>
      physicalChartZeroExtension Ψ (fun x => v (q.1,x)) q.2) := by
  let K := Ψ '' L
  have hK : IsCompact K := hL.image_of_continuousOn (Ψ.continuousOn.mono hLO)
  have hKT : K⊆Ψ.target := by
    rintro x ⟨z,hz,rfl⟩
    exact Ψ.map_source (hLO hz)
  let U := (univ : Set P) ×ˢ Ψ.target
  have hU : IsOpen U := isOpen_univ.prod Ψ.open_target
  have hLocal : ContDiffOn ℝ ∞
      (fun q : P × Space n =>
        physicalChartZeroExtension Ψ (fun x => v (q.1,x)) q.2) U := by
    have hMap : ContDiffOn ℝ ∞
        (fun q : P × Space n => (q.1,Ψ.symm q.2)) U :=
      contDiffOn_fst.prodMk
        (hΨi.comp contDiffOn_snd (fun _ h => h.2))
    apply (hv.comp_contDiffOn hMap).congr
    intro q hq
    exact indicator_of_mem hq.2 (fun x => v (q.1,Ψ.symm x))
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hx : q.2∈K
  · exact hLocal.contDiffAt (hU.mem_nhds ⟨mem_univ _,hKT hx⟩)
  · have hZero : (fun z : P × Space n =>
        physicalChartZeroExtension Ψ (fun x => v (z.1,x)) z.2)
        =ᶠ[nhds q] fun _ => (0 : F) := by
      filter_upwards [(hK.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hx]
        with z hz
      exact physicalChartZeroExtension_zero_off_image Ψ
        (fun x => v (z.1,x)) L (hv0 z.1) z.2 hz
    exact contDiffAt_const.congr_of_eventuallyEq hZero

theorem physicalChartZeroExtension_common_compact_support
    (Ψ : OpenPartialHomeomorph (Space n) (Space n))
    (v : P × Space n → F)
    (L : Set (Space n)) (hL : IsCompact L) (hLO : L⊆Ψ.source)
    (hv0 : ∀ p x,x∉L → v (p,x)=0) :
    IsCompact (Ψ '' L) ∧
      ∀ p,tsupport (physicalChartZeroExtension Ψ (fun x => v (p,x))) ⊆ Ψ '' L := by
  have hK := hL.image_of_continuousOn (Ψ.continuousOn.mono hLO)
  refine ⟨hK,?_⟩
  intro p
  apply closure_minimal ?_ hK.isClosed
  intro x hx
  by_contra h
  exact hx (physicalChartZeroExtension_zero_off_image Ψ
    (fun x => v (p,x)) L (hv0 p) x h)

end WeightedCalderon.GreenSource
