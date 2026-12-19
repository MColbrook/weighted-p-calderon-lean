module

public import WeightedCollarHigherStep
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

/-! Every finite Sobolev order of the actual homogeneous collar-localized
weighted state is DERIVED by genuine nested-cutoff induction. The previous
higher representative is not an input to this final theorem. Actual source
vanishing on the collar, actual local reading/test identity and genuine smooth
SPD coefficient agreement are the explicit data. No all-order regularity,
forcing-membership or PDE bridge is assumed. The nonlinear boundary coefficient
bootstrap remains separate. Author: Codex AI; attributed
PDEAtlas weak products/boundary regularity and Mathlib finite graph calculus
are reused through the proved step. -/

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

theorem collar_all_orders_of_source_zero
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
    (q : ℕ) (ρ : Friedrichs.NativeTest (m+1)) (hρ : tsupport ρ.toFun ⊆ V) :
    ∃ U : W^{q,2}((D.carrier : Set (Space (m+1)))),
      wkpBaseCoordinateCLM U =
        baseCoordCLM (cutoffReadoutH10 D V hV ρ hρ e he I hi r) := by
  have hall : ∀ j : ℕ, ∀ (ρ : Friedrichs.NativeTest (m+1))
      (hρ : tsupport ρ.toFun ⊆ V),
      ∃ U : W^{j+1,2}((D.carrier : Set (Space (m+1)))),
        wkpBaseCoordinateCLM U =
          baseCoordCLM (cutoffReadoutH10 D V hV ρ hρ e he I hi r) := by
    intro j
    induction j with
    | zero =>
        intro σ hσ
        exact ⟨(cutoffReadoutH10 D V hV σ hσ e he I hi r).val,rfl⟩
    | succ j ih =>
        intro σ hσ
        obtain ⟨χ,W,hχ,hχc,hχV,hW,hσW,hWV,hχone,_hχrange⟩ :=
          Extension.exists_cutoff_one_near_compact
            (tsupport σ.toFun) V σ.hasCompactSupport hV hσ
        let ζ : Friedrichs.NativeTest (m+1) := ⟨χ,hχ,hχc,subset_univ _⟩
        have hζ : tsupport ζ.toFun ⊆ V := hχV
        have hζone : EqOn ζ.toFun (fun _ => 1) W := hχone
        by_cases hj : j = 0
        · subst j
          have hGmatchW : EqOn G
              (fun x i j => LinearizedLocal.coefficient p γ a i j x)
              ((D.carrier : Set (Space (m+1))) ∩ W) :=
            fun x hx => hGmatch ⟨hx.1,hWV hx.2⟩
          obtain ⟨α,g,hEll,hg,hs,hweak⟩ :=
            exists_weighted_collar_commutator D C hp hC γ a hγm hγnonneg hγC ha
              V hV ζ hζ I hi W hW hWV hζone G hG hGmatchW F r hr σ hσW
          exact ConductivityMetric.globalSmoothTensor_exists_H2 D G hG g _ hweak
        · obtain ⟨U,hU⟩ := ih ζ hζ
          exact collar_higher_order_step D C hp hC γ a hγm hγnonneg hγC ha
            V hV I hi G hG hGmatch F r hr hF
            ζ hζ W hW hWV hζone j (Nat.pos_of_ne_zero hj) U hU σ hσW
  cases q with
  | zero =>
      let u := cutoffReadoutH10 D V hV ρ hρ e he I hi r
      refine ⟨lowerOrderCLM (n := m+1) (k := 0) (m := 1) (p := 2)
        (Ω := (D.carrier : Set (Space (m+1)))) (by omega) u.val,?_⟩
      rw [wkpBaseCoordinateCLM_lowerOrderCLM]
      rfl
  | succ q => exact hall q ρ hρ

end WeightedCalderon.SuperquadraticSource
end
