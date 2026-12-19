module
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
public import PDE.Spaces.Sobolev.GraphSpace.Operators.Gradient
public import PDE.Spaces.Sobolev.GraphSpace.Local.Restriction
/-! The same local H1 scalar has the same weak gradient on an actual open
subdomain. This uses genuine native restrictions and weak base injectivity,
rather than choosing point values of Lp classes. PDEAtlas Apache-2.0 reuse;
Codex AI assembly. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem actual_native_H1_gradients_eq_ae_on_open_of_base_eq {n : ℕ}
    {Ω B : Set (EuclideanSpace ℝ (Fin n))} (hB : IsOpen B) (hBΩ : B ⊆ Ω)
    (U V : WkpSpaceOn n 1 2 Ω)
    (hBase : (wkpBaseCoordinateCLM U : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n B] wkpBaseCoordinateCLM V) :
    (wkpGradientCLM U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n B] wkpGradientCLM V := by
  let Ur := restrictCLM hB.measurableSet hBΩ U
  let Vr := restrictCLM hB.measurableSet hBΩ V
  have hUB : (wkpBaseCoordinateCLM Ur : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n B] wkpBaseCoordinateCLM U :=
    restrictCLM_apply_ae hB.measurableSet hBΩ U (baseIndex n 1)
  have hVB : (wkpBaseCoordinateCLM Vr : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n B] wkpBaseCoordinateCLM V :=
    restrictCLM_apply_ae hB.measurableSet hBΩ V (baseIndex n 1)
  have hEq : Ur = Vr := wkpBaseCoordinateCLM_injective hB
    (Lp.ext (hUB.trans (hBase.trans hVB.symm)))
  have hUG : (wkpGradientCLM Ur : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n B] wkpGradientCLM U :=
    wkpGradientCLM_restrictCLM_ae hB.measurableSet hBΩ U
  have hVG : (wkpGradientCLM Vr : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n B] wkpGradientCLM V :=
    wkpGradientCLM_restrictCLM_ae hB.measurableSet hBΩ V
  rw [hEq] at hUG
  exact hUG.symm.trans hVG

end WeightedCalderon.CriticalRegularity
