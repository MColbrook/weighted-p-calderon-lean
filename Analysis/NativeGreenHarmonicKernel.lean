module

public import NativeMetricGreenHarmonic
public import Proof.CalderonN.GreenWeak

/-! Actual off-diagonal harmonic-kernel interface and its derivation from
the genuine symmetric native distribution Green law. No fixed-pole
local integrability is included. This interface records only actual
smoothness and classical equations, all proved in the native endpoint.
Reuse: separately reviewed NativeMetricGreenHarmonic and attributed
CalderonN definitions (BSD-3-Clause). New assembly: Codex AI. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace CalderonN
open WeightedCalderon.DistributionRegularity
open scoped ENNReal ContDiff Distributions
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def OffDiagonalHarmonicKernel (Ω : Set E) (g : MetricField n)
    (G : E × E → ℝ) : Prop :=
  ContDiffOn ℝ ∞ G (OffDiagonal Ω) ∧
    (∀ y ∈ Ω, Harmonic (Ω \ {y}) g (fun x => G (x,y))) ∧
    (∀ x ∈ Ω, Harmonic (Ω \ {x}) g (fun y => G (x,y)))

theorem OffDiagonalHarmonicKernel.harmonic_left
    {Ω : Set E} {g : MetricField n} {G : E × E → ℝ}
    (hG : OffDiagonalHarmonicKernel Ω g G)
    (_hΩ : IsOpen Ω) (_hg : SmoothMetric Ω g) {y : E} (hy : y ∈ Ω) :
    Harmonic (Ω \ {y}) g (fun x => G (x,y)) :=
  hG.2.1 y hy

theorem OffDiagonalHarmonicKernel.harmonic_right
    {Ω : Set E} {g : MetricField n} {G : E × E → ℝ}
    (hG : OffDiagonalHarmonicKernel Ω g G)
    (_hΩ : IsOpen Ω) (_hg : SmoothMetric Ω g) {x : E} (hx : x ∈ Ω) :
    Harmonic (Ω \ {x}) g (fun y => G (x,y)) :=
  hG.2.2 x hx

theorem native_metric_green_offDiagonal_harmonic_kernel
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (K : 𝓓'(nativeProductDomain S S,ℝ))
    (hK : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      K (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      K Ψ = K (nativeProductTestSwap S S Ψ))
    (G : E × E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hKoff : K.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : E × E => chartVolume g z.1*G z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤) :
    OffDiagonalHarmonicKernel (S : Set E) g G := by
  refine ⟨hG,?_,?_⟩
  · intro y hy
    refine ⟨?_,?_⟩
    · exact hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun x hx => ⟨hx.1,hy,fun h => hx.2 (mem_singleton_iff.mpr h)⟩)
    · intro x hx
      exact native_metric_green_column_harmonic hn S g hg K hK hSym G hG hKoff
        y hy x hx.1 (fun h => hx.2 (mem_singleton_iff.mpr h))
  · intro x hx
    refine ⟨?_,?_⟩
    · exact hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun y hy => ⟨hx,hy.1,fun h => hy.2 (mem_singleton_iff.mpr h.symm)⟩)
    · intro y hy
      exact native_metric_green_row_harmonic hn S g hg K hK hSym G hG hKoff
        x hx y hy.1 (fun h => hy.2 (mem_singleton_iff.mpr h))

end WeightedCalderon.GreenSource
end
