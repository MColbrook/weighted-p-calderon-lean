module

public import RegularReadingFrames

/-! Arbitrarily small separated noncritical windows from actual open-set
continuity, with compact closures and genuine positive norm bands.
No weighted reading or dimension-three metric premise is involved.
New elementary geometry proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {n : ℕ}

 theorem exists_noncritical_window_in
    (R : Set (Space n)) (hR : IsOpen R) (a : Space n → Space n)
    (ha : ContinuousOn a R) (hane : ∀ z ∈ R, a z ≠ 0)
    (O : Set (Space n)) (hO : IsOpen O) (y : Space n) (hyR : y ∈ R) (hyO : y ∈ O) :
    ∃ (δ : ℝ) (U : Set (Space n)), IsOpen U ∧ 0 < δ ∧ y ∈ U ∧
      IsCompact (closure U) ∧ closure U ⊆ R ∩ O ∧ ∀ z ∈ U, δ ≤ ‖a z‖ := by
  let δ := ‖a y‖/2
  have hnorm : 0 < ‖a y‖ := norm_pos_iff.mpr (hane y hyR)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let B := R ∩ (fun z => ‖a z‖) ⁻¹' Ioi δ
  have hB : IsOpen B := ha.norm.isOpen_inter_preimage hR isOpen_Ioi
  have hyB : y ∈ B := by
    refine ⟨hyR,?_⟩
    change ‖a y‖/2 < ‖a y‖
    linarith
  obtain ⟨U,hU,hyU,hUB,hUc⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton (hB.inter hO) (singleton_subset_iff.mpr ⟨hyB,hyO⟩)
  refine ⟨δ,U,hU,hδ,hyU (mem_singleton y),hUc,?_,?_⟩
  · intro z hz
    exact ⟨(hUB hz).1.1,(hUB hz).2⟩
  · intro z hz
    exact ((hUB (subset_closure hz)).1.2).le

 theorem exists_disjoint_noncritical_windows
    (R : Set (Space n)) (hR : IsOpen R) (a : Space n → Space n)
    (ha : ContinuousOn a R) (hane : ∀ z ∈ R, a z ≠ 0)
    (x y : Space n) (hx : x ∈ R) (hy : y ∈ R) (hne : x ≠ y) :
    ∃ (δU δV : ℝ) (U V : Set (Space n)), IsOpen U ∧ IsOpen V ∧
      0 < δU ∧ 0 < δV ∧ y ∈ U ∧ x ∈ V ∧
      IsCompact (closure U) ∧ IsCompact (closure V) ∧
      closure U ⊆ R ∧ closure V ⊆ R ∧ Disjoint (closure U) (closure V) ∧
      (∀ z ∈ U, δU ≤ ‖a z‖) ∧ ∀ z ∈ V, δV ≤ ‖a z‖ := by
  obtain ⟨O,hyO,hO,P,hxP,hP,hsep⟩ := exists_open_nhds_disjoint_closure hne.symm
  obtain ⟨δU,U,hU,hδU,hyU,hUc,hURO,hbandU⟩ :=
    exists_noncritical_window_in R hR a ha hane O hO y hy hyO
  obtain ⟨δV,V,hV,hδV,hxV,hVc,hVRP,hbandV⟩ :=
    exists_noncritical_window_in R hR a ha hane P hP x hx hxP
  have hUV : Disjoint (closure U) (closure V) := hsep.mono
    (fun z hz => subset_closure (hURO hz).2) (fun z hz => subset_closure (hVRP hz).2)
  exact ⟨δU,δV,U,V,hU,hV,hδU,hδV,hyU,hxV,hUc,hVc,
    fun z hz => (hURO hz).1,fun z hz => (hVRP hz).1,hUV,hbandU,hbandV⟩

end WeightedCalderon.GreenSource
end
