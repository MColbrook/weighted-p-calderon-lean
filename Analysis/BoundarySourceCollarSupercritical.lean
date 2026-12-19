module

public import BoundarySourceCollarSobolevOperator
public import SupercriticalSobolevLift
public import GlobalTensorSobolevData

/-! Actual canonical compact-source weighted inverse has one bounded
supercritical Sobolev source operator at each finite order. All true
higher membership, source support and C2 atlas are derived; no
supercritical regularity or quantitative estimate certificate is supplied.
The original smooth SPD collar coefficient input remains explicit.
New assembly Codex AI; canonical inverse reused
with attribution to Codex AI, actual Sobolev ladder
and injective Banach lift reused from pinned Apache-2.0 PDEAtlas. -/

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

local instance : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
local instance : Fact (1 ≤ ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))) := ⟨by
  apply ENNReal.one_le_ofReal.mpr
  exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩

theorem actualBoundarySource_exists_collar_supercritical_operator
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (hGmatch : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ V))
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (hKV : Disjoint K V) (k : ℕ)
    (ρ : Friedrichs.NativeTest (m+1)) (hρ : tsupport ρ.toFun ⊆ V) :
    ∃ L : SourceBanach.supportedL2Subspace (domainMeasure D.carrier) K →L[ℝ]
        W^{k+1,ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))}((D.carrier : Set (Space (m+1)))),
      (∀ F, baseRepresentative (L F)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          (baseCoordCLM
            (cutoffReadoutH10 D V hV ρ hρ e he I hi
              (T K hK hKR (F : Source))) : Space (m+1) → ℝ)) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ F, ‖L F‖ ≤ B * ‖F‖ := by
  let B0 : SourceBanach.supportedL2Subspace (domainMeasure D.carrier) K →L[ℝ]
      DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) :=
    (baseCoordCLM.comp (cutoffReadoutH10 D V hV ρ hρ e he I hi)).comp
      ((T K hK hKR).comp
        (SourceBanach.supportedL2Subspace (domainMeasure D.carrier) K).subtypeL)
  obtain ⟨atlas,_hchart,_hinv⟩ :=
    (ConductivityMetric.source_domain_all_order_graph_boundary D 2).exists_higherOrderBoundaryAtlas
      0 D.carrier.isOpen D.bounded
  exact SobolevLift.exists_supercritical_sobolev_source_operator
    D.carrier.isOpen atlas k B0 (fun F => by
      exact actualBoundarySource_collar_all_orders D c C N hp hc hC hN γ a
        hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
        V hV I hi G hG hGmatch K hK hKR F.val
        (SourceBanach.supportedL2Subspace_support (domainMeasure D.carrier)
          hK.measurableSet F) hKV (k+(m+1)+1) ρ hρ)

end WeightedCalderon.SuperquadraticSource
end
