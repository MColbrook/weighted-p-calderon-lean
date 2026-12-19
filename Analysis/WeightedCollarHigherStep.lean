module

public import CollarSourceCutoffTests
public import HigherCutoffActualState
public import CutoffZeroLoad
public import LocalSmoothTensorAgreement
public import GlobalTensorSobolevData
public import CutoffCommutatorDensity
public import CollarReadoutNestedCutoff
public import CutoffTestDensity
public import SuperquadraticRegularEquation
public import LinearizedTestEquation

/-! One genuine boundary bootstrap step for the actual localized weighted state.
The previous higher representative is an explicit induction input; the next
forcing graph, full cutoff weak equation and next Sobolev order are derived
using actual weak products and the finite linear boundary theorem. A source
that vanishes on the collar has zero action on every cutoff test. No global
PDE outside the collar is assumed. The coefficient extension remains actual
smooth SPD data, not a conclusion inferred from continuous Du.
Author: Codex AI, reusing the attributed PDEAtlas and
actual weighted-source/cutoff foundations. -/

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

theorem collar_higher_order_step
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
    (ζ : Friedrichs.NativeTest (m+1)) (hζ : tsupport ζ.toFun ⊆ V)
    (W : Set (Space (m+1))) (hW : IsOpen W) (hWV : W ⊆ V)
    (hζone : EqOn ζ.toFun (fun _ => 1) W)
    (k : ℕ) (hk : 0 < k)
    (U : W^{k+1,2}((D.carrier : Set (Space (m+1)))))
    (hU : wkpBaseCoordinateCLM U =
      baseCoordCLM (cutoffReadoutH10 D V hV ζ hζ e he I hi r))
    (ρ : Friedrichs.NativeTest (m+1)) (hρ : tsupport ρ.toFun ⊆ W) :
    ∃ Y : W^{k+2,2}((D.carrier : Set (Space (m+1)))),
      wkpBaseCoordinateCLM Y =
        baseCoordCLM (cutoffReadoutH10 D V hV ρ (hρ.trans hWV) e he I hi r) := by
  let A := ConductivityMetric.globalSmoothTensorGraph D G hG (k+1)
  let u := cutoffReadoutH10 D V hV ζ hζ e he I hi r
  let B : Fin (m+1) → Fin (m+1) →
      DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))) :=
    fun i j => wkpBaseCoordinateCLM (A i j)
  have hB : ∀ i j, ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))), x ∈ W →
        B i j x = LinearizedLocal.coefficient p γ a i j x := by
    intro i j
    exact (ConductivityMetric.globalSmoothTensorGraph_local_DJ_ae
      D G hG p γ a V hGmatch (k+1) i j).mono (fun x hx hxW => hx (hWV hxW))
  have hFzero :
      ((0 : W^{k,2}((D.carrier : Set (Space (m+1))))) :
        WkpAmbientOn (m+1) k 2 (D.carrier : Set (Space (m+1))))
          (baseIndex (m+1) k) =
        (0 : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))) := by
    change wkpBaseCoordinateCLM
      (0 : W^{k,2}((D.carrier : Set (Space (m+1))))) = 0
    exact map_zero _
  have hu (v : H¹₀((D.carrier : Set (Space (m+1))))) :
      (∑ i : Fin (m+1), ∑ j : Fin (m+1),
        inner ℝ (B i j • derivCoordCLM j u)
          (derivCoordCLM i (cutoffH10 D.carrier.isOpen ρ v))) =
        inner ℝ
          (((0 : W^{k,2}((D.carrier : Set (Space (m+1))))) :
            WkpAmbientOn (m+1) k 2 (D.carrier : Set (Space (m+1))))
              (baseIndex (m+1) k))
          (baseCoordCLM (cutoffH10 D.carrier.isOpen ρ v)) := by
    rw [hFzero,inner_zero_left]
    exact (collarSource_cutoff_tests D C hp hC γ a hγm hγnonneg hγC ha
      V hV ζ hζ I hi W hW hWV hζone B hB F r hr ρ hρ v).trans
        (cutoff_load_eq_zero D.carrier.isOpen V ρ (hρ.trans hWV) F hF v)
  obtain ⟨forcing,hs,hweak⟩ := exists_actual_supported_higher_commutator
    D.carrier.isOpen k hk A 0 U u hU ρ hu
  have hn := congrArg (fun T => T r)
    (cutoffReadoutH10_nested D V hV ζ hζ e he I hi W hWV hζone ρ hρ)
  change cutoffH10 D.carrier.isOpen ρ u =
    cutoffReadoutH10 D V hV ρ (hρ.trans hWV) e he I hi r at hn
  rw [hn] at hweak
  exact ConductivityMetric.globalSmoothTensor_exists_higher
    D G hG k forcing _ hweak

end WeightedCalderon.SuperquadraticSource
end
