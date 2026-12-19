module

public import WeightedCollarAllOrders
public import PDE.Elliptic.Regularity.Global.SmoothBoundary
public import WeightedCollarCommutator
public import GlobalTensorH2
public import HigherCutoffActualState
public import CutoffZeroLoad
public import LocalSmoothTensorAgreement
public import GlobalTensorSobolevData
public import CutoffCommutatorDensity
public import CollarReadoutNestedCutoff
public import CutoffTestDensity
public import SuperquadraticRegularEquation
public import LinearizedTestEquation

/-! One genuine C-infinity-ON-CLOSURE representative of the actual homogeneous
collar-localized weighted state. All finite Sobolev orders are derived by
the preceding nested-cutoff induction; the proved operational Morrey and
derivative-coherence theorem reconstructs the single representative. No
all-order regularity or classical-reconstruction premise is supplied. This
does not assert an ambient C-infinity extension across the physical boundary.
The genuine smooth SPD coefficient data and source vanishing are explicit.
Author: Codex AI; pinned Apache-2.0 PDEAtlas boundary
Morrey/coherence and Mathlib AE uniqueness are reused with attribution. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.SuperquadraticSource

open Filter MeasureTheory Set TopologicalSpace
open WeightedCalderon.WeakProblem
open SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology InnerProductSpace Gradient

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))

local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  C hp hC γ a hγm hγnonneg hγC ha
local notation "e" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha
local notation "he" => testEmbedding_denseRange D C hp hC γ a hγm hγnonneg hγC ha

theorem collar_smooth_on_closure_of_source_zero
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (hGmatch : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ V))
    (F : Lp ℝ 2 (domainMeasure D.carrier)) (r : (M).toSubmodule)
    (hr : ∀ φ : SmoothTest D.carrier,
      ⟪r,e φ⟫_ℝ = ∫ x, F x * φ x ∂domainMeasure D.carrier)
    (hF : ∀ᵐ x ∂domainMeasure D.carrier, x ∈ V → F x = 0)
    (ρ : Friedrichs.NativeTest (m+1)) (hρ : tsupport ρ.toFun ⊆ V) :
    ∃ v : Space (m+1) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) v (closure (D.carrier : Set (Space (m+1)))) ∧
      v =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        (baseCoordCLM (cutoffReadoutH10 D V hV ρ hρ e he I hi r) :
          Space (m+1) → ℝ) := by
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  obtain ⟨atlas,_hchart,_hinv⟩ :=
    (ConductivityMetric.source_domain_all_order_graph_boundary D 2).exists_higherOrderBoundaryAtlas 0 D.carrier.isOpen D.bounded
  apply SobolevSpace.GraphSpace.BoundaryRegularity.exists_smoothRepresentativeOnClosure_of_all_orders D.carrier.isOpen
      (baseCoordCLM (cutoffReadoutH10 D V hV ρ hρ e he I hi r) :
        Space (m+1) → ℝ) ?_
      (SobolevSpace.GraphSpace.BoundaryRegularity.hasClassicalRepresentativesOnClosure atlas)
  intro q
  obtain ⟨U,hU⟩ := collar_all_orders_of_source_zero
    D C hp hC γ a hγm hγnonneg hγC ha V hV I hi G hG hGmatch F r hr hF q ρ hρ
  exact ⟨U,Filter.EventuallyEq.of_eq
    (congrArg (fun f : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) =>
      (f : Space (m+1) → ℝ)) hU)⟩

end WeightedCalderon.SuperquadraticSource
end
