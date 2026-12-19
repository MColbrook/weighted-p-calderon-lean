/-
Copyright (c) 2026 Cătălin I. Cârstea and Lauri Oksanen.
Released under BSD 3-Clause; see ports/LICENSE.OpenAICalderon.
The finite-cover integral argument reuses the attributed adaptation in
AnchoredPropagation, originating in OpenAICalderon commit
606ebcb3305a1780744151f8455e6ab81243e8fc.
New exterior-component union bridge: Codex AI.
-/
module

public import AnchoredCompactEstimate
public import AccessibleRegularWindows

/-! The union of all actual exterior-anchored regular components is open.
Every compact subset, even if it meets several components, has the genuine
uniform anchored value estimate for all compact zero-trace smooth tests.
A finite actual cover combines the previously proved component bounds.
No bound or accessibility equivalence is assumed as a structure field. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.Accessibility

open MeasureTheory Filter Set Metric
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient

variable {n : ℕ}

 def exteriorAccessible (Ω : Set (Space n)) (a : Space n → Space n) : Set (Space n) :=
  {x | ∃ x₀ : Space n, x₀ ∉ closure Ω ∧ x ∈ accessibleFrom Ω a x₀}

 theorem exteriorAccessible_isOpen (Ω : Set (Space n)) (a : Space n → Space n) :
    IsOpen (exteriorAccessible Ω a) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨x₀,hx₀,hx⟩
  exact ⟨accessibleFrom Ω a x₀, fun y hy => ⟨x₀,hx₀,hy⟩,
    accessibleFrom_isOpen Ω a x₀,hx⟩

 theorem exteriorAccessible_subset_regularNeighborhood
    (Ω : Set (Space n)) (a : Space n → Space n) :
    exteriorAccessible Ω a ⊆ regularNeighborhood Ω a := by
  rintro x ⟨x₀,_hx₀,hx⟩
  exact accessibleFrom_subset Ω a x₀ hx

 theorem exists_compact_exterior_accessible_window
    (Ω : Set (Space n)) (a : Space n → Space n)
    (K : Set (Space n)) (hK : IsCompact K) (hKU : K ⊆ exteriorAccessible Ω a) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ V : Set (Space n), IsOpen V ∧ K ⊆ V ∧
      IsCompact (closure V) ∧ closure V ⊆ exteriorAccessible Ω a ∧
      ∀ y ∈ Ω ∩ V, δ ≤ ‖a y‖ := by
  obtain ⟨δ,hδ,O,hO,hKO,hband⟩ := exists_uniform_regular_band_neighborhood Ω a K hK
    (hKU.trans (exteriorAccessible_subset_regularNeighborhood Ω a))
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK
    ((exteriorAccessible_isOpen Ω a).inter hO) (fun x hx => ⟨hKU hx,hKO hx⟩)
  have hcl : closure (interior L) ⊆ L := closure_minimal interior_subset hL.isClosed
  refine ⟨δ,hδ,interior L,isOpen_interior,hKL,
    hL.of_isClosed_subset isClosed_closure hcl, fun x hx => (hLU (hcl hx)).1, ?_⟩
  intro y hy
  exact hband y ⟨hy.1,(hLU (interior_subset hy.2)).2⟩

 theorem exists_exterior_accessible_compact_test_bound
    {m : ℕ} (D : SmoothBoundedDomain (m + 1)) (p c C N : ℝ)
    (hp : 2 < p) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 < N)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγlo : ∀ x ∈ D.carrier, c ≤ γ x) (hγhi : ∀ x ∈ D.carrier, γ x ≤ C)
    (hahi : ∀ x ∈ D.carrier, ‖a x‖ ≤ N)
    (K : Set (Space (m + 1))) (hK : IsCompact K)
    (hKU : K ⊆ exteriorAccessible D.carrier a) :
    ∃ B : ℝ, 0 < B ∧ ∀ φ : SmoothTest D.carrier,
      (∫ x in K, (φ x)^2) ≤ B * ∫ x, ‖tensorSqrt p (γ x) (a x)
        (gradient (φ : Space (m + 1) → ℝ) x)‖^2 ∂domainMeasure D.carrier := by
  classical
  let E (φ : SmoothTest D.carrier) :=
    ∫ x, ‖tensorSqrt p (γ x) (a x) (gradient (φ : Space (m + 1) → ℝ) x)‖^2 ∂domainMeasure D.carrier
  let S := {L : Set (Space (m + 1)) // IsCompact L ∧
    ∃ B : ℝ, 0 < B ∧ ∀ φ : SmoothTest D.carrier, (∫ x in L, (φ x)^2) ≤ B * E φ}
  have hcover : K ⊆ ⋃ L : S, interior L.val := by
    intro x hx
    obtain ⟨x₀,hx₀,hxU⟩ := hKU hx
    obtain ⟨L,hL,hxL,hLU⟩ := exists_compact_between isCompact_singleton
      (accessibleFrom_isOpen D.carrier a x₀) (singleton_subset_iff.mpr hxU)
    obtain ⟨B,hB,hbound⟩ := AnchoredBall.exists_anchored_compact_test_bound
      D p c C N hp hc hC hN γ a hγm ham hγlo hγhi hahi x₀ hx₀ L hL hLU
    exact mem_iUnion.mpr ⟨⟨L,hL,B,hB,hbound⟩,hxL (mem_singleton x)⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun L : S => interior L.val)
    (fun _ => isOpen_interior) hcover
  choose B hB hbound using (fun L : S => L.property.2)
  let C₀ := 1 + ∑ L ∈ s, B L
  have hC₀ : 0 < C₀ := by
    have hs : 0 ≤ ∑ L ∈ s, B L := Finset.sum_nonneg (fun L _ => (hB L).le)
    dsimp [C₀]
    linarith
  refine ⟨C₀,hC₀,fun φ => ?_⟩
  let f (x : Space (m + 1)) := (φ x)^2
  let g (L : S) := L.val.indicator f
  have hm : MemLp (φ : Space (m + 1) → ℝ) 2 volume :=
    φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hf : Integrable f volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm φ.continuous.aestronglyMeasurable).mp hm
  have hg (L : S) : Integrable (g L) volume := hf.indicator L.property.1.measurableSet
  have hpoint (x : Space (m + 1)) : K.indicator f x ≤ ∑ L ∈ s, g L x := by
    by_cases hx : x ∈ K
    · obtain ⟨L,hLs,hxL⟩ := mem_iUnion₂.mp (hs hx)
      rw [indicator_of_mem hx, ← indicator_of_mem (interior_subset hxL) f]
      exact Finset.single_le_sum (fun W _ => indicator_nonneg (fun _ _ => sq_nonneg _) _) hLs
    · rw [indicator_of_notMem hx]
      exact Finset.sum_nonneg (fun W _ => indicator_nonneg (fun _ _ => sq_nonneg _) _)
  calc
    _ = ∫ x, K.indicator f x := (integral_indicator hK.measurableSet).symm
    _ ≤ ∫ x, ∑ L ∈ s, g L x := integral_mono (hf.indicator hK.measurableSet)
      (integrable_finsetSum _ (fun L _ => hg L)) hpoint
    _ = ∑ L ∈ s, ∫ x in L.val, f x := by
      rw [integral_finsetSum _ (fun L _ => hg L)]
      exact Finset.sum_congr rfl (fun L _ => integral_indicator L.property.1.measurableSet)
    _ ≤ ∑ L ∈ s, B L * E φ := Finset.sum_le_sum (fun L _ => hbound L φ)
    _ = (∑ L ∈ s, B L) * E φ := (Finset.sum_mul ..).symm
    _ ≤ C₀ * E φ := mul_le_mul_of_nonneg_right (by dsimp [C₀]; linarith)
      (integral_nonneg (fun _ => sq_nonneg _))

end WeightedCalderon.Accessibility

end
