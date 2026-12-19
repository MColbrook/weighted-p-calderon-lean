module

public import BoundaryJoinedSmooth
public import RegularReadingFrames
public import SmoothSourceCoherence
public import LinearizedSmoothRegularity
public import LocalTensorEquation
public import CompatibleSmoothGluing
public import PDE.Analysis.MeasureTheory.LocalRepresentative

/-! Actual localization of a weighted form state's scalar observations.
Agreement with every true local H1 observation containing a fixed compact
source support implies agreement with every true local H1 observation on
the full boundary-joined regular union. Real compact frames containing both
the source support and each observation point are constructed. Dense-core
restriction equality and a genuine countable subcover prove the AE gluing.
No global H1 representative, common gradient band or gluing certificate.
Author: Codex AI. The countable AE gluing pattern is
adapted with attribution from BoundaryJoinedSmooth by Codex AI;
reuses actual frame/dense-overlap foundations and pinned Mathlib/PDEAtlas. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient ContDiff
open SobolevSpace.GraphSpace

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (c C N : ℝ)
    (hp : 2 < p) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (hγlo : ∀ x ∈ D.carrier, c ≤ γ x) (hγhi : ∀ x ∈ D.carrier, γ x ≤ C)
    (hahi : ∀ x ∈ D.carrier, ‖a x‖ ≤ N)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (Γ : Set (Space (m+1))) (hΓ : Γ ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hΓne : ∀ b ∈ Γ, a b ≠ 0)

local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  C hp hC γ a hγm hγnonneg hγC ha
local notation "e" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha
local notation "Source" => Lp ℝ 2 (domainMeasure D.carrier)
local notation "Rstar" => boundaryJoinedRegular D.carrier a Γ


include hc hN ham hγlo hγhi hahi haCont hΓ hΓne in
 theorem boundaryJoined_observation_localization
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (z : (M).toSubmodule) (v : Space (m+1) → ℝ)
    (hlocal : ∀ W : Set (Space (m+1)), ∀ hW : IsOpen W,
      K ⊆ W → W ⊆ Rstar →
      ∀ J : (M).toSubmodule →L[ℝ] H¹(W),
        (∀ φ : SmoothTest D.carrier, J (e φ) = testRestriction D W hW φ) →
        v =ᵐ[SobolevSpace.domainMeasure (m+1) W]
          (wkpBaseCoordinateCLM (J z) : Space (m+1) → ℝ))
    (V : Set (Space (m+1))) (hV : IsOpen V) (hVR : V ⊆ Rstar)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ) :
    v =ᵐ[SobolevSpace.domainMeasure (m+1) V]
      (wkpBaseCoordinateCLM (I z) : Space (m+1) → ℝ) := by
  classical
  have hframes (q : Rstar) :
      ∃ W : Set (Space (m+1)), ∃ hW : IsOpen W,
        K ⊆ W ∧ (q : Space (m+1)) ∈ W ∧ W ⊆ Rstar ∧
        ∃ J : (M).toSubmodule →L[ℝ] H¹(W),
          ∀ φ : SmoothTest D.carrier, J (e φ) = testRestriction D W hW φ := by
    obtain ⟨W,hW,hKW,_hWc,hWR,J,hj,_hb⟩ :=
      exists_boundaryJoined_representative D c C N hp hc hC hN γ a hγm ham
        hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
        (K ∪ {q.val}) (hK.union isCompact_singleton)
        (union_subset hKR (singleton_subset_iff.mpr q.property))
    exact ⟨W,hW,fun x hx ↦ hKW (Or.inl hx),hKW (Or.inr (mem_singleton q.val)),
      fun x hx ↦ hWR (subset_closure hx),J,hj⟩
  choose W hW hKW hqW hWR J hj using hframes
  have hcov : V ⊆ ⋃ q : Rstar, V ∩ W q := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hVR hx⟩,hx,hqW ⟨x,hVR hx⟩⟩
  obtain ⟨s,hs,hscov⟩ :=
    (HereditarilyLindelofSpace.isLindelof V).elim_countable_subcover
      (fun q : Rstar ↦ V ∩ W q) (fun q ↦ hV.inter (hW q)) hcov
  apply ae_restrict_of_ae_restrict_of_subset hscov
  apply (ae_eq_restrict_biUnion_iff (fun q : Rstar ↦ V ∩ W q) hs v
    (wkpBaseCoordinateCLM (I z) : Space (m+1) → ℝ)).mpr
  intro q _hq
  have hread := hlocal (W q) (hW q) (hKW q) (hWR q) (J q) (hj q)
  have hread' : v =ᵐ[SobolevSpace.domainMeasure (m+1) (V ∩ W q)]
      (wkpBaseCoordinateCLM (J q z) : Space (m+1) → ℝ) :=
    ae_mono (domainMeasure_le inter_subset_right) hread
  have hIJ := observation_base_agree_on_overlap D C hp hC γ a hγm hγnonneg hγC ha
    V (W q) hV (hW q) I (J q) hi (hj q) z
  exact hread'.trans hIJ.symm

end WeightedCalderon.SuperquadraticSource
end
