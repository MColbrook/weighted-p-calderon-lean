module

public import CollarReadoutZeroTrace

/-! Actual zero-trace collar localization of the manuscript's genuine
superquadratic weighted-gradient completion. The local H1 readout and its
test identity are constructed by the proved anchored regular-window estimates.
Dense-test zero trace is proved by CollarReadoutZeroTrace. No global H1 state,
uniform lower tensor bound on the whole domain or trace certificate is supplied.
The displayed local band/accessibility data are genuine geometric hypotheses;
the separate raw boundary-collar construction will discharge them.
Author: Codex AI; prior PDEAtlas/Mathlib attribution retained. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.SuperquadraticSource

open Filter MeasureTheory Set TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (c C N δ : ℝ)
    (hp : 2 < p) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 < N) (hδ : 0 < δ)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (hγlo : ∀ x ∈ D.carrier, c ≤ γ x) (hγhi : ∀ x ∈ D.carrier, γ x ≤ C)
    (hahi : ∀ x ∈ D.carrier, ‖a x‖ ≤ N)
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVU : closure V ⊆ exteriorAccessible D.carrier a)
    (hwindow : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V, δ ≤ ‖a x‖)
    (ψ : Friedrichs.NativeTest (m+1)) (hψ : tsupport ψ.toFun ⊆ V)

local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  C hp hC γ a hγm hγnonneg hγC ha
local notation "e" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha
local notation "I" => localH1Representative D C hp hC γ a hγm hγnonneg hγC ha V hV

def weightedCollarCutoffH10 : (M).toSubmodule →L[ℝ]
    H¹₀((D.carrier : Set (Space (m+1)))) :=
  cutoffReadoutH10 D V hV ψ hψ e
    (testEmbedding_denseRange D C hp hC γ a hγm hγnonneg hγC ha) I
    (union_localH1Representative_on_test
      D c C N δ hp hc hC hN hδ γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi
      V hV hVc hVU hwindow)

local notation "T" => weightedCollarCutoffH10
  D c C N δ hp hc hC hN hδ γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi
  V hV hVc hVU hwindow ψ hψ

theorem weightedCollarCutoffH10_base (z : (M).toSubmodule) :
    (wkpBaseCoordinateCLM (T z : H¹((D.carrier : Set (Space (m+1))))) :
      Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => ψ.toFun x * wkpBaseCoordinateCLM (I z) x :=
  cutoffReadoutH10_base D V hV ψ hψ e
    (testEmbedding_denseRange D C hp hC γ a hγm hγnonneg hγC ha) I
    (union_localH1Representative_on_test
      D c C N δ hp hc hC hN hδ γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi
      V hV hVc hVU hwindow) z

theorem weightedCollarCutoffH10_on_test (φ : SmoothTest D.carrier) :
    T (e φ) = testFunctionToH10 (cutoffPhysicalTest D ψ φ) := by
  apply Subtype.ext
  exact cutoffReadoutH1_on_test D V hV ψ hψ e I
    (union_localH1Representative_on_test
      D c C N δ hp hc hC hN hδ γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi
      V hV hVc hVU hwindow) φ

theorem weightedCollarCutoffH10_norm_le (z : (M).toSubmodule) :
    ‖T z‖ ≤ ‖cutoffReadoutH1 D V hV ψ hψ I‖ * ‖z‖ :=
  cutoffReadoutH10_norm_le D V hV ψ hψ e
    (testEmbedding_denseRange D C hp hC γ a hγm hγnonneg hγC ha) I
    (union_localH1Representative_on_test
      D c C N δ hp hc hC hN hδ γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi
      V hV hVc hVU hwindow) z

end WeightedCalderon.SuperquadraticSource
end
