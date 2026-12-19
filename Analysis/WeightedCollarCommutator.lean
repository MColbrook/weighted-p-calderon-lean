module

public import CollarSourceCutoffTests
public import GlobalTensorSobolevData
public import CutoffCommutatorDensity
public import CollarReadoutNestedCutoff
public import CutoffTestDensity
public import SuperquadraticRegularEquation
public import LinearizedTestEquation

/-! The genuine H10 collar state has the original weighted form on every
compact test inside the region where the outer cutoff is one and the
extended coefficient agrees with the actual DJ matrix. The equality
is proved from true gradient coordinates and actual finite L2 products.
No global tensor bound, global H1 reading, or desired PDE identity is
assumed. New bridge: Codex AI; prior PDEAtlas/Mathlib
form, density and original tensor attribution is retained. -/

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

theorem exists_weighted_collar_commutator
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (ζ : Friedrichs.NativeTest (m+1)) (hζ : tsupport ζ.toFun ⊆ V)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (W : Set (Space (m+1))) (hW : IsOpen W) (hWV : W ⊆ V)
    (hζone : EqOn ζ.toFun (fun _ => 1) W)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (hGmatch : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ W))
    (F : Lp ℝ 2 (domainMeasure D.carrier)) (r : (M).toSubmodule)
    (hr : ∀ φ : SmoothTest D.carrier,
      ⟪r,e φ⟫_ℝ = ∫ x, F x * φ x ∂domainMeasure D.carrier)
    (ρ : Friedrichs.NativeTest (m+1)) (hρ : tsupport ρ.toFun ⊆ W) :
    ∃ (α : ℝ) (g : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))),
      AEUniformlyElliptic
        (fun i j => ((ConductivityMetric.globalSmoothTensorGraph D G hG 1 i j :
          WkpAmbientOn (m+1) 1 ∞ (D.carrier : Set (Space (m+1))))
            (baseIndex (m+1) 1) :
              DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))) α ∧
      (g : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          cutoffCommutatorExpression
            (ConductivityMetric.globalSmoothTensorGraph D G hG 1)
            (cutoffReadoutH10 D V hV ζ hζ e he I hi r) F ρ ∧
      (tsupport ρ.toFun).indicator (g : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          (g : Space (m+1) → ℝ) ∧
      IsWeakDivergenceSolution
        (fun i j => ((ConductivityMetric.globalSmoothTensorGraph D G hG 1 i j :
          WkpAmbientOn (m+1) 1 ∞ (D.carrier : Set (Space (m+1))))
            (baseIndex (m+1) 1) :
              DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))) g
        (cutoffReadoutH10 D V hV ρ (hρ.trans hWV) e he I hi r) := by
  let A := ConductivityMetric.globalSmoothTensorGraph D G hG 1
  let U := cutoffReadoutH10 D V hV ζ hζ e he I hi r
  let B : Fin (m+1) → Fin (m+1) →
      DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))) :=
    fun i j => ((A i j : WkpAmbientOn (m+1) 1 ∞
      (D.carrier : Set (Space (m+1)))) (baseIndex (m+1) 1) :
        DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
  have hB : ∀ i j, ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))), x ∈ W →
        B i j x = LinearizedLocal.coefficient p γ a i j x := by
    intro i j
    filter_upwards [ConductivityMetric.globalSmoothTensorGraph_base_ae D G hG 1 i j,
      ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hxΩ hxW
    exact hx.trans (congrArg (fun Q : CalderonN.Mat (m+1) => Q i j) (hGmatch ⟨hxΩ,hxW⟩))
  have hu (v : H¹₀((D.carrier : Set (Space (m+1))))) :
      (∑ i : Fin (m+1), ∑ j : Fin (m+1),
        inner ℝ (B i j • derivCoordCLM j U)
          (derivCoordCLM i (cutoffH10 D.carrier.isOpen ρ v))) =
        inner ℝ F (baseCoordCLM (cutoffH10 D.carrier.isOpen ρ v)) := by
    have hh := collarSource_cutoff_tests D C hp hC γ a hγm hγnonneg hγC ha
      V hV ζ hζ I hi W hW hWV hζone B hB F r hr ρ hρ v
    exact hh
  obtain ⟨g,hg,hs,hweak⟩ :=
    exists_actual_cutoff_commutator D.carrier.isOpen A U F ρ hu
  have hn := congrArg (fun T => T r)
    (cutoffReadoutH10_nested D V hV ζ hζ e he I hi W hWV hζone ρ hρ)
  change cutoffH10 D.carrier.isOpen ρ U =
    cutoffReadoutH10 D V hV ρ (hρ.trans hWV) e he I hi r at hn
  rw [hn] at hweak
  obtain ⟨α,hα⟩ := ConductivityMetric.globalSmoothTensorGraph_exists_uniformlyElliptic
    D G hG 1
  exact ⟨α,g,hα,hg,hs,hweak⟩

end WeightedCalderon.SuperquadraticSource
end
