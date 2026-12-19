module

public import WindowSourceReciprocity
public import SmoothSourceCoherence

/-! True support-window independence of the weighted inverse and
pointwise agreement of its smooth local readings. Actual zero extension,
genuine compact-test agreement, dense form uniqueness and genuine
Sobolev restriction prove the result. No support/gluing compatibility
identity is an assumption. This supplies the coherence needed to patch
constructed inverse-kernel rectangles.
New bridge: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped InnerProductSpace ENNReal Sobolev Topology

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

 theorem lifted_window_source_pairing
    (U W : Set (Space (m+1))) (hU : IsOpen U) (hW : MeasurableSet W)
    (hUΩ : U ⊆ (D.carrier : Set (Space (m+1)))) (hWU : W ⊆ U)
    (I : (M).toSubmodule →L[ℝ] H¹(U))
    (hi : ∀ ψ : SmoothTest D.carrier, I (e ψ) = testRestriction D U hU ψ)
    (F : DerivLp (m+1) 2 W) (ψ : SmoothTest D.carrier) :
    ⟪windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha U I
      (sourceExtension D.carrier U hU.measurableSet (sourceExtension U W hW F)),e ψ⟫_ℝ =
      ∫ y, F y * ψ y ∂SobolevSpace.domainMeasure (m+1) W := by
  have hpair := extended_source_window_pairing D C hp hC γ a hγm hγnonneg hγC ha
    U hU hUΩ I (sourceExtension U W hW F) (e ψ)
  have hb : (wkpBaseCoordinateCLM (I (e ψ)) : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) U] (ψ : Space (m+1) → ℝ) := by
    rw [hi ψ]
    exact testRestrictionFun_base D U ψ
  exact hpair.trans ((integral_congr_ae
    (hb.mono fun y hy => congrArg (fun t => sourceExtension U W hW F y * t) hy)).trans
      (sourceExtension_pairing U W hW hWU F (ψ : Space (m+1) → ℝ)))

 theorem lifted_window_source_independent
    (U₁ U₂ W : Set (Space (m+1))) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hW : MeasurableSet W)
    (hU₁Ω : U₁ ⊆ (D.carrier : Set (Space (m+1))))
    (hU₂Ω : U₂ ⊆ (D.carrier : Set (Space (m+1))))
    (hWU₁ : W ⊆ U₁) (hWU₂ : W ⊆ U₂)
    (I₁ : (M).toSubmodule →L[ℝ] H¹(U₁)) (I₂ : (M).toSubmodule →L[ℝ] H¹(U₂))
    (hi₁ : ∀ ψ : SmoothTest D.carrier, I₁ (e ψ) = testRestriction D U₁ hU₁ ψ)
    (hi₂ : ∀ ψ : SmoothTest D.carrier, I₂ (e ψ) = testRestriction D U₂ hU₂ ψ)
    (F : DerivLp (m+1) 2 W) :
    windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha U₁ I₁
      (sourceExtension D.carrier U₁ hU₁.measurableSet (sourceExtension U₁ W hW F)) =
    windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha U₂ I₂
      (sourceExtension D.carrier U₂ hU₂.measurableSet (sourceExtension U₂ W hW F)) := by
  apply form_element_unique_of_test_pairings D C hp hC γ a hγm hγnonneg hγC ha
  intro ψ
  exact (lifted_window_source_pairing D C hp hC γ a hγm hγnonneg hγC ha
    U₁ W hU₁ hW hU₁Ω hWU₁ I₁ hi₁ F ψ).trans
      (lifted_window_source_pairing D C hp hC γ a hγm hγnonneg hγC ha
        U₂ W hU₂ hW hU₂Ω hWU₂ I₂ hi₂ F ψ).symm

 theorem source_window_point_readings_agree
    (U₁ U₂ W V₁ V₂ : Set (Space (m+1)))
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hW : MeasurableSet W)
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hU₁Ω : U₁ ⊆ (D.carrier : Set (Space (m+1))))
    (hU₂Ω : U₂ ⊆ (D.carrier : Set (Space (m+1))))
    (hWU₁ : W ⊆ U₁) (hWU₂ : W ⊆ U₂)
    (I₁ : (M).toSubmodule →L[ℝ] H¹(U₁)) (I₂ : (M).toSubmodule →L[ℝ] H¹(U₂))
    (J₁ : (M).toSubmodule →L[ℝ] H¹(V₁)) (J₂ : (M).toSubmodule →L[ℝ] H¹(V₂))
    (hi₁ : ∀ ψ : SmoothTest D.carrier, I₁ (e ψ) = testRestriction D U₁ hU₁ ψ)
    (hi₂ : ∀ ψ : SmoothTest D.carrier, I₂ (e ψ) = testRestriction D U₂ hU₂ ψ)
    (hj₁ : ∀ ψ : SmoothTest D.carrier, J₁ (e ψ) = testRestriction D V₁ hV₁ ψ)
    (hj₂ : ∀ ψ : SmoothTest D.carrier, J₂ (e ψ) = testRestriction D V₂ hV₂ ψ)
    (F : DerivLp (m+1) 2 W) (f₁ f₂ : Space (m+1) → ℝ)
    (hf₁ : ContinuousOn f₁ V₁) (hf₂ : ContinuousOn f₂ V₂)
    (hrep₁ : f₁ =ᵐ[SobolevSpace.domainMeasure (m+1) V₁]
      (wkpBaseCoordinateCLM (J₁ (windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha U₁ I₁
        (sourceExtension D.carrier U₁ hU₁.measurableSet (sourceExtension U₁ W hW F)))) : Space (m+1) → ℝ))
    (hrep₂ : f₂ =ᵐ[SobolevSpace.domainMeasure (m+1) V₂]
      (wkpBaseCoordinateCLM (J₂ (windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha U₂ I₂
        (sourceExtension D.carrier U₂ hU₂.measurableSet (sourceExtension U₂ W hW F)))) : Space (m+1) → ℝ)) :
    EqOn f₁ f₂ (V₁ ∩ V₂) := by
  let r₁ := windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha U₁ I₁
    (sourceExtension D.carrier U₁ hU₁.measurableSet (sourceExtension U₁ W hW F))
  let r₂ := windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha U₂ I₂
    (sourceExtension D.carrier U₂ hU₂.measurableSet (sourceExtension U₂ W hW F))
  have hr : r₁ = r₂ := lifted_window_source_independent D C hp hC γ a hγm hγnonneg hγC ha
    U₁ U₂ W hU₁ hU₂ hW hU₁Ω hU₂Ω hWU₁ hWU₂ I₁ I₂ hi₁ hi₂ F
  have hrep₂' : f₂ =ᵐ[SobolevSpace.domainMeasure (m+1) V₂]
      (wkpBaseCoordinateCLM (J₂ r₁) : Space (m+1) → ℝ) := by
    rw [hr]
    exact hrep₂
  exact smooth_extensions_agree_on_overlap D e
    (testEmbedding_denseRange D C hp hC γ a hγm hγnonneg hγC ha)
    V₁ V₂ hV₁ hV₂ J₁ J₂ J₁.continuous J₂.continuous hj₁ hj₂ r₁ f₁ f₂ hf₁ hf₂ hrep₁ hrep₂'

end WeightedCalderon.SuperquadraticSource
end
