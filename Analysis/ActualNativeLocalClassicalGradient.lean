module
public import ActualNativeH1GradientLocality
public import PDE.Spaces.Sobolev.Calculus.Differentiation.GradientRepresentative
/-! A local classical scalar reading of the SAME native H1 state has its
literal classical weak gradient on that open room. Genuine native restriction
and weak-to-classical uniqueness are used; no Lp point evaluation or extra
trace/finite-volume hypothesis is needed. PDEAtlas Team Apache-2.0 and the
attributed project restriction proof reused; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

theorem actual_native_local_H1_gradient_of_classical_base {n : ℕ}
    {Ω S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S) (hSΩ : S ⊆ Ω)
    (U : WkpSpaceOn n 1 2 Ω) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (hv : ContDiffOn ℝ 1 v S)
    (hBase : (wkpBaseCoordinateCLM U : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n S] v) :
    (wkpGradientCLM U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n S] gradient v := by
  let Ur := restrictCLM hS.measurableSet hSΩ U
  have hUB : (wkpBaseCoordinateCLM Ur : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n S] wkpBaseCoordinateCLM U :=
    restrictCLM_apply_ae hS.measurableSet hSΩ U (baseIndex n 1)
  have hUG : (wkpGradientCLM Ur : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n S] wkpGradientCLM U :=
    wkpGradientCLM_restrictCLM_ae hS.measurableSet hSΩ U
  exact hUG.symm.trans
    (wkpGradientCLM_ae_eq_gradient_of_contDiffOn hS Ur hv (hUB.trans hBase))

end WeightedCalderon.CriticalRegularity
