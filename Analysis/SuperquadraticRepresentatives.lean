module

public import SuperquadraticLocalH1
public import SmoothRestrictionCompatibility
public import AccessibleRegularWindows

/-! Canonical actual local H1 representatives of every vector in the
superquadratic weighted completion on exterior-accessible regular
components. Compact observation windows, noncritical bands, restriction
bounds and continuous extensions are all constructed. Restriction maps
from different windows agree on their literal overlap by density.
New bridge: Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped InnerProductSpace ENNReal Sobolev Topology
open SobolevSpace.GraphSpace

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

variable (D : SmoothBoundedDomain (m + 1)) (c C N : ℝ)
    (hp : 2 < p) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 < N)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (hγlo : ∀ x ∈ D.carrier, c ≤ γ x) (hγhi : ∀ x ∈ D.carrier, γ x ≤ C)
    (hahi : ∀ x ∈ D.carrier, ‖a x‖ ≤ N)
    (x₀ : Space (m + 1)) (hx₀ : x₀ ∉ closure (D.carrier : Set (Space (m + 1))))

local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m + 1)))) (Ω := (D.carrier : Set (Space (m + 1))))
  C hp hC γ a hγm hγnonneg hγC ha
local notation "e" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha

include hc hN ham hγlo hγhi hahi hx₀ in
 theorem exists_compact_localH1Representative
    (K : Set (Space (m + 1))) (hK : IsCompact K)
    (hKU : K ⊆ accessibleFrom D.carrier a x₀) :
    ∃ V : Set (Space (m + 1)), ∃ hV : IsOpen V,
      K ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ accessibleFrom D.carrier a x₀ ∧
      ∃ I : (M).toSubmodule →L[ℝ] H¹(V),
        (∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ) ∧
        ∃ B : ℝ, 0 < B ∧ ∀ z, ‖I z‖ ≤ B * ‖z‖ := by
  obtain ⟨δ,hδ,V,hV,hKV,hVc,hVU,hwindow⟩ :=
    exists_compact_regular_window D.carrier a x₀ K hK hKU
  refine ⟨V,hV,hKV,hVc,hVU,
    localH1Representative D C hp hC γ a hγm hγnonneg hγC ha V hV, ?_, ?_⟩
  · intro φ
    exact localH1Representative_on_test D c C N δ hp hc hC hN hδ γ a hγm ham
      hγnonneg hγC ha hγlo hγhi hahi x₀ hx₀ V hV hVc hVU hwindow φ
  · exact exists_localH1Representative_norm_bound D c C N δ hp hc hC hN hδ γ a hγm ham
      hγnonneg hγC ha hγlo hγhi hahi x₀ hx₀ V hV hVc hVU hwindow

 theorem representatives_agree_on_overlap
    (V W : Set (Space (m + 1))) (hV : IsOpen V) (hW : IsOpen W)
    (I : (M).toSubmodule →L[ℝ] H¹(V)) (J : (M).toSubmodule →L[ℝ] H¹(W))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (hj : ∀ φ : SmoothTest D.carrier, J (e φ) = testRestriction D W hW φ) :
    (restrictCLM (hV.inter hW).measurableSet (inter_subset_left : V ∩ W ⊆ V)).comp I =
      (restrictCLM (hV.inter hW).measurableSet (inter_subset_right : V ∩ W ⊆ W)).comp J := by
  apply DFunLike.coe_injective
  apply (testEmbedding_denseRange D C hp hC γ a hγm hγnonneg hγC ha).equalizer
    (((restrictCLM (hV.inter hW).measurableSet inter_subset_left).comp I).continuous)
    (((restrictCLM (hV.inter hW).measurableSet inter_subset_right).comp J).continuous)
  funext φ
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, hi, hj]
  rw [testRestriction_restrict D V (V ∩ W) hV (hV.inter hW) inter_subset_left,
    testRestriction_restrict D W (V ∩ W) hW (hV.inter hW) inter_subset_right]

 theorem representative_unique
    (V : Set (Space (m + 1))) (hV : IsOpen V)
    (I J : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (hj : ∀ φ : SmoothTest D.carrier, J (e φ) = testRestriction D V hV φ) : I = J := by
  apply DFunLike.coe_injective
  apply (testEmbedding_denseRange D C hp hC γ a hγm hγnonneg hγC ha).equalizer I.continuous J.continuous
  funext φ
  exact (hi φ).trans (hj φ).symm

end WeightedCalderon.SuperquadraticSource

end
