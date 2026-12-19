module

public import LocalTensorEquation

/-! Restriction of the actual weak vector gradient, and restriction of
a literal original-tensor tested equation, to an interior observation
window. The vector representative equality is derived coordinatewise
from genuine Sobolev restriction; compact test gradients handle points
outside the window. No weak/PDE compatibility identity is assumed.
Reuse: PDEAtlas actual graph restriction, Apache-2.0.
New bridge: Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WeightedCalderon.LinearizedLocal

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {n : ℕ}

 theorem gradient_restrict_ae {Ω V : Set (Space n)} (hV : MeasurableSet V) (hVΩ : V ⊆ Ω)
    (u : H¹(Ω)) :
    (wkpGradientCLM (restrictCLM hV hVΩ u) : Space n → Space n)
      =ᵐ[SobolevSpace.domainMeasure n V] wkpGradientCLM u := by
  have hrows : ∀ᵐ x ∂SobolevSpace.domainMeasure n V, ∀ i : Fin n,
      wkpCoordinateCLM (singleDerivIndex n i) (restrictCLM hV hVΩ u) x =
        wkpCoordinateCLM (singleDerivIndex n i) u x := by
    apply ae_all_iff.mpr
    intro i
    simpa only [wkpCoordinateCLM_apply] using!
      restrictCLM_apply_ae hV hVΩ u (singleDerivIndex n i)
  filter_upwards [wkpGradientCLM_apply_ae (restrictCLM hV hVΩ u),
    ae_mono (domainMeasure_le hVΩ) (wkpGradientCLM_apply_ae u),hrows] with x hx hy hrow
  ext i
  exact (hx i).trans ((hrow i).trans (hy i).symm)

 theorem tested_tensor_of_global_state
    (Ω : TopologicalSpace.Opens (Space n)) (V : Set (Space n)) (hV : IsOpen V)
    (hVΩ : V ⊆ (Ω : Set (Space n)))
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (F : DerivLp n 2 (Ω : Set (Space n))) (u : H¹((Ω : Set (Space n))))
    (htest : ∀ φ : SmoothTest Ω, tsupport (φ : Space n → ℝ) ⊆ V →
      (∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM u x),
        gradient (φ : Space n → ℝ) x⟫_ℝ ∂domainMeasure Ω) =
        ∫ x, F x * φ x ∂domainMeasure Ω) :
    ∀ φ : TestFunctionOn n V,
      (∫ x, ⟪fluxDerivative p (γ x) (a x)
          (wkpGradientCLM (restrictCLM hV.measurableSet hVΩ u) x),
        gradient φ.1.toFun x⟫_ℝ ∂SobolevSpace.domainMeasure n V) =
        ∫ x, restrictDerivLp hVΩ F x * φ.1.toFun x ∂SobolevSpace.domainMeasure n V := by
  have hcond : ∀ᵐ x ∂domainMeasure Ω, x ∈ V →
      wkpGradientCLM (restrictCLM hV.measurableSet hVΩ u) x = wkpGradientCLM u x := by
    apply (ae_restrict_iff' hV.measurableSet).mp
    simpa only [domainMeasure,SobolevSpace.domainMeasure,
      Measure.restrict_restrict hV.measurableSet,inter_eq_left.mpr hVΩ] using!
        gradient_restrict_ae hV.measurableSet hVΩ u
  have hlocal (φ : SmoothTest Ω) (hs : tsupport (φ : Space n → ℝ) ⊆ V) :
      (∫ x, ⟪fluxDerivative p (γ x) (a x)
          (wkpGradientCLM (restrictCLM hV.measurableSet hVΩ u) x),
        gradient (φ : Space n → ℝ) x⟫_ℝ ∂domainMeasure Ω) =
        ∫ x, F x * φ x ∂domainMeasure Ω := by
    calc
      _ = ∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM u x),
          gradient (φ : Space n → ℝ) x⟫_ℝ ∂domainMeasure Ω := by
        apply integral_congr_ae
        filter_upwards [hcond] with x hx
        by_cases hxV : x ∈ V
        · rw [hx hxV]
        · have hz : gradient (φ : Space n → ℝ) x = 0 := by
            have hsx : x ∉ tsupport (φ : Space n → ℝ) := fun hsx => hxV (hs hsx)
            simp only [gradient,fderiv_of_notMem_tsupport ℝ hsx,map_zero]
          rw [hz,inner_zero_right,inner_zero_right]
      _ = _ := htest φ hs
  exact tested_tensor_on_window Ω V hV hVΩ p γ a F
    (restrictCLM hV.measurableSet hVΩ u) hlocal

end WeightedCalderon.LinearizedLocal

end
