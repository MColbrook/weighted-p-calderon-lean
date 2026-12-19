module

public import GreenProductTestSections

/-!
# The actual Lebesgue diagonal distribution on the product open set

The diagonal measure is the pushforward of ordinary Lebesgue measure by
x -> (x,x). Compact preimages are proved compact, so the constant one
density is genuinely locally integrable for this singular measure.
Mathlib Distribution.ofFun therefore supplies an actual continuous
linear distribution whose application is the literal integral phi(x,x).

No integrability premise or discontinuous linear functional is supplied.
Reuse: Mathlib compactness, pushforward integration and Distribution.ofFun
(Anatole Dedecker and Luigi Massacci, Apache-2.0).
New assembly: Codex AI. Includes dimension two and also zero dimension.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ENNReal ContDiff Distributions

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ}

def diagonalMeasure : Measure (Space n × Space n) :=
  Measure.map (fun x : Space n => (x,x)) volume

theorem diagonalMap_preimage_compact
    (K : Set (Space n × Space n)) (hK : IsCompact K) :
    IsCompact ((fun x : Space n => (x,x)) ⁻¹' K) := by
  apply (hK.image continuous_fst).of_isClosed_subset
    (hK.isClosed.preimage (continuous_id.prodMk continuous_id))
  intro x hx
  exact ⟨(x,x),hx,rfl⟩

theorem diagonalMeasure_locallyIntegrable_one
    (R : Set (Space n)) (hR : IsOpen R) :
    LocallyIntegrableOn (fun _ : Space n × Space n => (1 : ℝ))
      (R ×ˢ R) diagonalMeasure := by
  rw [locallyIntegrableOn_iff (hR.prod hR).isLocallyClosed]
  intro K _hKR hK
  have hfinite : diagonalMeasure (n := n) K ≠ ⊤ := by
    change Measure.map (fun x : Space n => (x,x)) volume K ≠ ⊤
    rw [Measure.map_apply (show Measurable (fun x : Space n => (x,x)) from
      measurable_id.prodMk measurable_id) hK.measurableSet]
    exact (diagonalMap_preimage_compact K hK).measure_lt_top.ne
  exact integrableOn_const hfinite

def diagonalDistribution (R : Set (Space n)) (hR : IsOpen R) :
    Distribution (kernelProductDomain R hR) ℝ ⊤ :=
  Distribution.ofFun (kernelProductDomain R hR)
    (fun _ : Space n × Space n => (1 : ℝ)) diagonalMeasure ⊤

theorem diagonalDistribution_apply
    (R : Set (Space n)) (hR : IsOpen R)
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) :
    Integrable (fun x : Space n => φ (x,x)) ∧
      diagonalDistribution R hR φ = ∫ x : Space n, φ (x,x) := by
  refine ⟨productTestDiagonal_integrable R hR φ,?_⟩
  change Distribution.ofFun (kernelProductDomain R hR)
    (fun _ : Space n × Space n => (1 : ℝ)) diagonalMeasure ⊤ φ = _
  rw [Distribution.ofFun_apply (diagonalMeasure_locallyIntegrable_one R hR)]
  simp only [smul_eq_mul,mul_one]
  exact integral_map (measurable_id.prodMk measurable_id).aemeasurable
    φ.continuous.aestronglyMeasurable

end WeightedCalderon.GreenSource
