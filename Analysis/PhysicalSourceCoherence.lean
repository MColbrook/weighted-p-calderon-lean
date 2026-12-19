module

public import PhysicalSourceWindows
public import SmoothSourceCoherence

/-! True support-extension and overlap compatibility of a physical
Sobolev source operator. The global L2 source is independent of its
intermediate support window; actual graph restrictions then identify
continuous local representatives. No desired kernel coherence is an
extra input. New proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {n : ℕ}

 theorem sourceExtension_comp
    (Ω U W : Set (Space n)) (hU : MeasurableSet U) (hW : MeasurableSet W)
    (hUΩ : U ⊆ Ω) (hWU : W ⊆ U) (F : DerivLp n 2 W) :
    sourceExtension Ω U hU (sourceExtension U W hW F) = sourceExtension Ω W hW F := by
  have hinside : ∀ᵐ y ∂SobolevSpace.domainMeasure n Ω,
      y ∈ U → sourceExtension U W hW F y = W.indicator (F : Space n → ℝ) y := by
    apply (ae_restrict_iff' hU).mp
    simpa only [SobolevSpace.domainMeasure,Measure.restrict_restrict hU,inter_eq_left.mpr hUΩ]
      using! sourceExtension_ae U W hW F
  apply Lp.ext
  filter_upwards [sourceExtension_ae Ω U hU (sourceExtension U W hW F),
    sourceExtension_ae Ω W hW F,hinside] with y hy hz hi
  rw [hy,hz]
  by_cases hyU : y ∈ U
  · rw [indicator_of_mem hyU,hi hyU]
  · have hyW : y ∉ W := fun hyW => hyU (hWU hyW)
    rw [indicator_of_notMem hyU,indicator_of_notMem hyW]

 theorem physical_source_readings_agree
    (Ω U₁ U₂ W V₁ V₂ : Set (Space n))
    (hU₁ : MeasurableSet U₁) (hU₂ : MeasurableSet U₂) (hW : MeasurableSet W)
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hU₁Ω : U₁ ⊆ Ω) (hU₂Ω : U₂ ⊆ Ω)
    (hWU₁ : W ⊆ U₁) (hWU₂ : W ⊆ U₂)
    (hV₁Ω : V₁ ⊆ Ω) (hV₂Ω : V₂ ⊆ Ω)
    (S : DerivLp n 2 Ω →L[ℝ] H¹(Ω)) (F : DerivLp n 2 W)
    (f₁ f₂ : Space n → ℝ) (hf₁ : ContinuousOn f₁ V₁) (hf₂ : ContinuousOn f₂ V₂)
    (hrep₁ : f₁ =ᵐ[SobolevSpace.domainMeasure n V₁]
      (wkpBaseCoordinateCLM (restrictCLM hV₁.measurableSet hV₁Ω
        (S (sourceExtension Ω U₁ hU₁ (sourceExtension U₁ W hW F)))) : Space n → ℝ))
    (hrep₂ : f₂ =ᵐ[SobolevSpace.domainMeasure n V₂]
      (wkpBaseCoordinateCLM (restrictCLM hV₂.measurableSet hV₂Ω
        (S (sourceExtension Ω U₂ hU₂ (sourceExtension U₂ W hW F)))) : Space n → ℝ)) :
    EqOn f₁ f₂ (V₁ ∩ V₂) := by
  have hr₁ := sourceExtension_comp Ω U₁ W hU₁ hW hU₁Ω hWU₁ F
  have hr₂ := sourceExtension_comp Ω U₂ W hU₂ hW hU₂Ω hWU₂ F
  rw [hr₁] at hrep₁
  rw [hr₂] at hrep₂
  let u := S (sourceExtension Ω W hW F)
  have hbase₁ : (wkpBaseCoordinateCLM (restrictCLM hV₁.measurableSet hV₁Ω u) : Space n → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n V₁] wkpBaseCoordinateCLM u :=
    restrictDerivLp_apply_ae hV₁Ω (wkpBaseCoordinateCLM u)
  have hbase₂ : (wkpBaseCoordinateCLM (restrictCLM hV₂.measurableSet hV₂Ω u) : Space n → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n V₂] wkpBaseCoordinateCLM u :=
    restrictDerivLp_apply_ae hV₂Ω (wkpBaseCoordinateCLM u)
  have heq : f₁ =ᵐ[SobolevSpace.domainMeasure n (V₁ ∩ V₂)] f₂ := by
    filter_upwards [ae_mono (domainMeasure_le (inter_subset_left : V₁ ∩ V₂ ⊆ V₁))
      (hrep₁.trans hbase₁),ae_mono (domainMeasure_le (inter_subset_right : V₁ ∩ V₂ ⊆ V₂))
      (hrep₂.trans hbase₂)] with y hy hz
    exact hy.trans hz.symm
  exact Measure.eqOn_open_of_ae_eq heq (hV₁.inter hV₂)
    (hf₁.mono inter_subset_left) (hf₂.mono inter_subset_right)

end WeightedCalderon.GreenSource
end
