module

public import HalfspaceCutoffTrace
public import Mathlib.Topology.Compactness.Compact

/-!
# Uniform AE bounds from actual compactly covered local windows

A finite subcover is selected BEFORE the function/state. Only finitely
many local AE bounds are synchronized for each state; no uncountable
intersection of exceptional sets or continuity of the field is assumed.
This generic compactness lemma does not supply any local PDE bound.
Author: Codex AI; reuse Mathlib actual compact finite
subcovers, finite sums and finite AE intersections.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter

set_option autoImplicit false
set_option maxHeartbeats 2500000

 theorem exists_uniform_ae_bound_of_compact_windows
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X)
    (K : Set X) (hK : IsCompact K) (O : K → Set X)
    (hO : ∀ p,IsOpen (O p)) (hmem : ∀ p : K,p.val ∈ O p)
    (C : K → ℝ) (hC : ∀ p,0 < C p) :
    ∃ M : ℝ,0 < M ∧ ∀ f : X → ℝ,
      (∀ᵐ x ∂μ,x ∉ K → f x=0) →
      (∀ p : K,∀ᵐ x ∂μ,x ∈ O p → |f x|≤C p) →
      ∀ᵐ x ∂μ,|f x|≤M := by
  classical
  have hcover : K ⊆ ⋃ p : K,O p := by
    intro x hx
    exact mem_iUnion.2 ⟨⟨x,hx⟩,hmem ⟨x,hx⟩⟩
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover O hO hcover
  let M : ℝ := 1+∑ p ∈ t,C p
  have hM : 0 < M := by
    dsimp [M]
    have hs : 0 ≤ ∑ p ∈ t,C p := Finset.sum_nonneg fun p _ => (hC p).le
    linarith
  refine ⟨M,hM,?_⟩
  intro f hzero hlocal
  have hfinite : ∀ᵐ x ∂μ,∀ p : t,x ∈ O p.val → |f x|≤C p.val :=
    ae_all_iff.2 (fun p : t => hlocal p.val)
  filter_upwards [hzero,hfinite] with x hz hl
  by_cases hx : x ∈ K
  · have hxcover := ht hx
    simp only [mem_iUnion] at hxcover
    obtain ⟨p,hpt,hxp⟩ := hxcover
    have hb : C p ≤ M := by
      have hs : C p ≤ ∑ q ∈ t,C q := Finset.single_le_sum (fun q _ => (hC q).le) hpt
      dsimp [M]
      linarith
    exact (hl ⟨p,hpt⟩ hxp).trans hb
  · rw [hz hx,abs_zero]
    exact hM.le

end WeightedCalderon.CriticalRegularity
