module

public import Mathlib
public import NumeralContext

/-! The paper's reduction of complex Green distributions to real parts is an
actual continuous-linear reduction on native distributions, preserving test
actions, restriction/symmetry pullbacks, and locally integrable function
readings. Real right-hand sides (including the metric-volume diagonal law) are
preserved exactly. AI-author Codex AI; Mathlib Distribution
mapCLM, real-part CLM and Bochner integration (Apache-2.0) are reused. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def realPartDistribution (Ω : Opens E) : 𝓓'(Ω,ℂ) →L[ℝ] 𝓓'(Ω,ℝ) :=
  Distribution.mapCLM Complex.reCLM

theorem realPartDistribution_apply (Ω : Opens E) (T : 𝓓'(Ω,ℂ)) (φ : 𝓓(Ω,ℝ)) :
    realPartDistribution Ω T φ = (T φ).re := rfl

theorem realPartDistribution_comp
    (O Ω : Opens E) (A : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) (T : 𝓓'(Ω,ℂ)) :
    realPartDistribution O (T.comp A) = (realPartDistribution Ω T).comp A := by
  ext φ
  rfl

theorem realPartDistribution_real_action
    (Ω : Opens E) (T : 𝓓'(Ω,ℂ)) (φ : 𝓓(Ω,ℝ)) (c : ℝ)
    (h : T φ = (c : ℂ)) : realPartDistribution Ω T φ = c := by
  change (T φ).re = c
  rw [h,Complex.ofReal_re]

theorem realPartDistribution_ofFun
    (Ω : Opens E) (g : E → ℂ) (μ : Measure E)
    (hg : LocallyIntegrableOn g (Ω : Set E) μ) :
    realPartDistribution Ω (Distribution.ofFun Ω g μ ⊤) =
      Distribution.ofFun Ω (fun x => (g x).re) μ ⊤ := by
  have hr : LocallyIntegrableOn (fun x => (g x).re) (Ω : Set E) μ :=
    Complex.reCLM.locallyIntegrableOn_comp hg
  ext φ
  change Complex.reCLM (Distribution.ofFun Ω g μ ⊤ φ) = _
  rw [Distribution.ofFun_apply hg,Distribution.ofFun_apply hr]
  simpa only [map_smul,Complex.reCLM_apply] using
    (Complex.reCLM.integral_comp_comm (φ.integrable_smul hg)).symm

end WeightedCalderon.DistributionRegularity
end
