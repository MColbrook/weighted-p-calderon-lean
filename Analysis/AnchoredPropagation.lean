/-
Copyright (c) 2026 Cătălin I. Cârstea and Lauri Oksanen.
Released under the BSD 3-Clause License; see ports/LICENSE.OpenAICalderon.
Adapted from Proof/CalderonPatch/LocalToGlobalPoincare.lean at immutable
OpenAICalderon commit 606ebcb3305a1780744151f8455e6ab81243e8fc.
Adaptation by Codex AI: the ambient region need
not be compact and the ambient measure need not be finite. Only compact
subsets are estimated, using finite-measure local neighborhoods.
-/
module

public import AnchoredOverlap

/-! Connected propagation of actual anchored squared-integral estimates.
This measure/topology lemma displays local mean inequalities as hypotheses;
the actual ball Poincare theorem and exterior-zero condition will supply
them for the weighted PDE. No source-specific anchored estimate is assumed
by the conclusion. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon.AnchoredPropagation

open MeasureTheory Filter Set

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
  [μ.IsOpenPosMeasure]

 theorem exists_compact_integral_sq_bound_of_local_mean
    {U A K : Set X} (hconn : IsPreconnected U)
    (P : (X → ℝ) → Prop) (E : (X → ℝ) → ℝ)
    (hE : ∀ u, P u → 0 ≤ E u)
    (hInt : ∀ u, P u → AEMeasurable u μ ∧ Integrable (fun x => (u x)^2) μ)
    (hLocal : ∀ p ∈ U, ∃ V : Set X, p ∈ V ∧ IsOpen V ∧ μ V ≠ ⊤ ∧ V ⊆ U ∧
      ∃ C : ℝ, ∀ u, P u → ∃ c : ℝ, (∫ x in V, (u x - c)^2 ∂μ) ≤ C * E u)
    (hA : IsOpen A) (hAfinite : μ A ≠ ⊤) (hAnonempty : A.Nonempty) (hAU : A ⊆ U)
    (C₀ : ℝ) (hAnchor : ∀ u, P u → (∫ x in A, (u x)^2 ∂μ) ≤ C₀ * E u)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, P u → (∫ x in K, (u x)^2 ∂μ) ≤ C * E u := by
  classical
  let Good (V : Set X) := ∃ C : ℝ, ∀ u, P u → (∫ x in V, (u x)^2 ∂μ) ≤ C * E u
  let S := {V : Set X // IsOpen V ∧ μ V ≠ ⊤ ∧ V ⊆ U ∧ Good V}
  let G := ⋃ V : S, (V : Set X)
  have hG : IsOpen G := isOpen_iUnion (fun V : S => V.2.1)
  have hAG : A ⊆ G := fun x hx =>
    mem_iUnion.mpr ⟨⟨A, hA, hAfinite, hAU, ⟨C₀, hAnchor⟩⟩, hx⟩
  have hBad : IsOpen (U \ G) := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    intro p hp
    obtain ⟨V, hpV, hV, hVfinite, hVU, C, hC⟩ := hLocal p hp.1
    refine ⟨V, ?_, hV, hpV⟩
    intro q hqV
    refine ⟨hVU hqV, ?_⟩
    intro hqG
    obtain ⟨W, hqW⟩ := mem_iUnion.mp hqG
    obtain ⟨C', hC'⟩ := W.2.2.2.2
    have hOverlap : 0 < μ (V ∩ (W : Set X)) :=
      (hV.inter W.2.1).measure_pos μ ⟨q, hqV, hqW⟩
    obtain ⟨B, hB⟩ := AnchoredOverlap.integral_sq_le_of_positive_overlap
      hV.measurableSet W.2.1.measurableSet hVfinite W.2.2.1 hOverlap C C'
    have hGood : Good V := by
      refine ⟨B, fun u hu => ?_⟩
      obtain ⟨c, hc⟩ := hC u hu
      exact hB u (E u) c (hInt u hu).1 (hInt u hu).2 hc (hC' u hu)
    exact hp.2 (mem_iUnion.mpr ⟨⟨V, hV, hVfinite, hVU, hGood⟩, hpV⟩)
  have hAll : U ⊆ G := by
    have hcover : U ⊆ G ∪ (U \ G) := by
      intro x hx
      by_cases hxG : x ∈ G
      · exact Or.inl hxG
      · exact Or.inr ⟨hx, hxG⟩
    have hmeet : (U ∩ G).Nonempty := by
      obtain ⟨x, hx⟩ := hAnonempty
      exact ⟨x, hAU hx, hAG hx⟩
    exact IsPreconnected.subset_left_of_subset_union hG hBad
      (disjoint_left.mpr (fun x hxG hxBad => hxBad.2 hxG)) hcover hmeet hconn
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun V : S => (V : Set X))
    (fun V => V.2.1) (fun x hx => hAll (hKU hx))
  choose C hC using (fun V : S => V.2.2.2.2)
  let B := 1 + ∑ V ∈ s, |C V|
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, fun u hu => ?_⟩
  let f (x : X) := (u x)^2
  let fLocal (V : S) := (V : Set X).indicator f
  have hf : Integrable f μ := (hInt u hu).2
  have hI (V : S) : Integrable (fLocal V) μ := hf.indicator V.2.1.measurableSet
  have hCover (x : X) : K.indicator f x ≤ ∑ V ∈ s, fLocal V x := by
    by_cases hx : x ∈ K
    · obtain ⟨V, hVs, hxV⟩ := mem_iUnion₂.mp (hs hx)
      rw [indicator_of_mem hx, ← indicator_of_mem hxV f]
      exact Finset.single_le_sum (fun W _ => indicator_nonneg (fun _ _ => sq_nonneg _) _) hVs
    · rw [indicator_of_notMem hx]
      exact Finset.sum_nonneg (fun V _ => indicator_nonneg (fun _ _ => sq_nonneg _) _)
  have hSum : (∑ V ∈ s, C V * E u) ≤ (∑ V ∈ s, |C V|) * E u := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun V _ => mul_le_mul_of_nonneg_right (le_abs_self _) (hE u hu))
  calc
    _ = ∫ x, K.indicator f x ∂μ := (integral_indicator hK.isClosed.measurableSet).symm
    _ ≤ ∫ x, ∑ V ∈ s, fLocal V x ∂μ :=
      integral_mono (hf.indicator hK.isClosed.measurableSet)
        (integrable_finsetSum _ (fun V _ => hI V)) hCover
    _ = ∑ V ∈ s, ∫ x in (V : Set X), f x ∂μ := by
      rw [integral_finsetSum _ (fun V _ => hI V)]
      exact Finset.sum_congr rfl (fun V _ => integral_indicator V.2.1.measurableSet)
    _ ≤ ∑ V ∈ s, C V * E u := Finset.sum_le_sum (fun V _ => hC V u hu)
    _ ≤ (∑ V ∈ s, |C V|) * E u := hSum
    _ ≤ B * E u := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (hE u hu)

end WeightedCalderon.AnchoredPropagation

end
