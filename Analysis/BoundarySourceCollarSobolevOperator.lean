module

public import BoundarySourceCollarSmoothClosure
public import SupportedL2SourceSpace
public import PDE.Analysis.Normed.Operator.InjectiveLift
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
public import PDE.Spaces.Sobolev.GraphSpace.Topology.Completeness

/-! A genuinely bounded source-to-Sobolev operator for the actual canonical
weighted inverse localized away from its compact source. All finite Sobolev
membership is proved by the real collar bootstrap. The pinned PDEAtlas
injective Banach lift (Apache-2.0, commit
5667695a5658fd715b2b0066e961f33fe056b258) and the true supported-L2
closed subspace derive continuity and one operator norm before every source.
No Sobolev norm estimate, regularity witness or desired inverse is supplied.
Genuine smooth SPD collar coefficient agreement remains explicit.
New assembly: Codex AI; actual canonical source operator
reused with attribution to Codex AI. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient
open SobolevSpace.GraphSpace

set_option maxHeartbeats 2400000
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

local notation "he" => testEmbedding_denseRange D C hp hC γ a hγm hγnonneg hγC ha
local notation "T" => actualBoundarySourceOperator D c C N hp hc hC hN γ a hγm ham
  hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne

theorem actualBoundarySource_exists_collar_sobolev_operator
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (hGmatch : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ V))
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (hKV : Disjoint K V) (q : ℕ)
    (ρ : Friedrichs.NativeTest (m+1)) (hρ : tsupport ρ.toFun ⊆ V) :
    ∃ L : SourceBanach.supportedL2Subspace (domainMeasure D.carrier) K →L[ℝ]
        W^{q,2}((D.carrier : Set (Space (m+1)))),
      (∀ F, wkpBaseCoordinateCLM (L F) =
        baseCoordCLM
          (cutoffReadoutH10 D V hV ρ hρ e he I hi
            (T K hK hKR (F : Source)))) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ F, ‖L F‖ ≤ B * ‖F‖ := by
  let B0 : SourceBanach.supportedL2Subspace (domainMeasure D.carrier) K →L[ℝ]
      DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) :=
    (baseCoordCLM.comp (cutoffReadoutH10 D V hV ρ hρ e he I hi)).comp
      ((T K hK hKR).comp
        (SourceBanach.supportedL2Subspace (domainMeasure D.carrier) K).subtypeL)
  obtain ⟨L,hL⟩ := ContinuousLinearMap.exists_lift_of_injective
    (wkpBaseCoordinateCLM (m := q) (p := 2)
      (Ω := (D.carrier : Set (Space (m+1))))) B0
    (wkpBaseCoordinateCLM_injective D.carrier.isOpen) (fun F => by
      exact actualBoundarySource_collar_all_orders D c C N hp hc hC hN γ a
        hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
        V hV I hi G hG hGmatch K hK hKR F.val
        (SourceBanach.supportedL2Subspace_support (domainMeasure D.carrier)
          hK.measurableSet F) hKV q ρ hρ)
  refine ⟨L,?_,‖L‖+1,by positivity,?_⟩
  · intro F
    exact DFunLike.congr_fun hL F
  · intro F
    exact (L.le_opNorm F).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)) (norm_nonneg F))

end WeightedCalderon.SuperquadraticSource
end
