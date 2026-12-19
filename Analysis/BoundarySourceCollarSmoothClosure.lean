module

public import WeightedCollarSmoothClosure
public import BoundaryJoinedCanonical

/-! Every finite Sobolev order and one true C-infinity-ON-CLOSURE representative
of the DIRECT collar localization of the actual canonical compact-source
weighted inverse T_K. Source support disjoint from the collar discharges
local homogeneity, and the constructed operator discharges the variational
identity. No higher regularity, smooth reconstruction, global H1 reading
or desired PDE certificate is an input. Genuine smooth SPD coefficient
agreement remains explicit; no ambient C-infinity extension or arbitrary
nonlinear gradient regularity is inferred. New assembly by Codex AI
Codex AI, reusing the attributed canonical source operator by
Codex AI and pinned PDEAtlas actual linear boundary calculus. -/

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


theorem actualBoundarySource_collar_all_orders
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (hGmatch : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ V))
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : Source) (hF : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (hKV : Disjoint K V) (q : ℕ)
    (ρ : Friedrichs.NativeTest (m+1)) (hρ : tsupport ρ.toFun ⊆ V) :
    ∃ U : W^{q,2}((D.carrier : Set (Space (m+1)))),
      wkpBaseCoordinateCLM U =
        baseCoordCLM
          (cutoffReadoutH10 D V hV ρ hρ e he I hi (T K hK hKR F)) := by
  have hFV : ∀ᵐ x ∂domainMeasure D.carrier, x ∈ V → F x = 0 := by
    filter_upwards [hF] with x hx hxV
    exact hx (fun hxK => Set.disjoint_left.mp hKV hxK hxV)
  exact collar_all_orders_of_source_zero D C hp hC γ a hγm hγnonneg hγC ha
    V hV I hi G hG hGmatch F (T K hK hKR F)
    (actualBoundarySourceOperator_tested D c C N hp hc hC hN γ a hγm ham
      hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR F hF)
    hFV q ρ hρ

theorem actualBoundarySource_collar_smooth_on_closure
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (hGmatch : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ V))
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : Source) (hF : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (hKV : Disjoint K V)
    (ρ : Friedrichs.NativeTest (m+1)) (hρ : tsupport ρ.toFun ⊆ V) :
    ∃ v : Space (m+1) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) v (closure (D.carrier : Set (Space (m+1)))) ∧
      v =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        (baseCoordCLM
          (cutoffReadoutH10 D V hV ρ hρ e he I hi (T K hK hKR F)) :
            Space (m+1) → ℝ) := by
  have hFV : ∀ᵐ x ∂domainMeasure D.carrier, x ∈ V → F x = 0 := by
    filter_upwards [hF] with x hx hxV
    exact hx (fun hxK => Set.disjoint_left.mp hKV hxK hxV)
  exact collar_smooth_on_closure_of_source_zero D C hp hC γ a hγm hγnonneg hγC ha
    V hV I hi G hG hGmatch F (T K hK hKR F)
    (actualBoundarySourceOperator_tested D c C N hp hc hC hN γ a hγm ham
      hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR F hF)
    hFV ρ hρ

end WeightedCalderon.SuperquadraticSource
