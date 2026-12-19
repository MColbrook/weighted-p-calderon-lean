module
public import ActualCoordinateScalarPrimitive
public import PDE.Spaces.Sobolev.Calculus.Product.FirstOrder
import Mathlib.Tactic
/-! Genuine smooth compact multiplication for a selected continuous weak
derivative. This supports compact L2 divergence forcing without assuming
tangential source derivatives. Actual global test multiplication and the
kernel-checked weak derivative identity are used. PDEAtlas Team Apache-2.0
partial derivative/weak graph and Mathlib integration reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_continuous_weak_derivative_mul_compact {n : ℕ}
    (i : Fin n) (u du : EuclideanSpace ℝ (Fin n)→ℝ)
    (hu : Continuous u) (hdu : Continuous du)
    (hWeak : HasWeakDerivativeOn univ [i] u du)
    (χ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) ℝ (⊤ : ℕ∞)) :
    HasWeakDerivativeOn univ [i] (fun x => χ x*u x)
      (fun x => χ x*du x+PDE.partialDeriv i χ.toFun x*u x) := by
  have hχd : Continuous (PDE.partialDeriv i χ.toFun) := by
    simpa only [PDE.iteratedPartialDeriv] using!
      (PDE.contDiff_top_iteratedPartialDeriv χ.contDiff [i]).continuous
  refine ⟨(χ.contDiff.continuous.mul hu).continuousOn.locallyIntegrableOn MeasurableSet.univ,
    ((χ.contDiff.continuous.mul hdu).add (hχd.mul hu)).continuousOn.locallyIntegrableOn
      MeasurableSet.univ,?_⟩
  intro φ _hφ
  let ψ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) ℝ (⊤ : ℕ∞) :=
    ⟨fun x => χ x*φ x,χ.contDiff.mul φ.contDiff,
      HasCompactSupport.mul_right χ.hasCompactSupport,subset_univ _⟩
  have hφd : Continuous (PDE.partialDeriv i φ.toFun) := by
    simpa only [PDE.iteratedPartialDeriv] using!
      (PDE.contDiff_top_iteratedPartialDeriv φ.contDiff [i]).continuous
  have h1 : Integrable (fun x => (χ x*u x)*PDE.partialDeriv i φ.toFun x) volume :=
    ((χ.contDiff.continuous.mul hu).mul hφd).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (HasCompactSupport.mul_right χ.hasCompactSupport))
  have h2 : Integrable (fun x => (PDE.partialDeriv i χ.toFun x*u x)*φ x) volume :=
    ((hχd.mul hu).mul φ.contDiff.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left φ.hasCompactSupport)
  have h3 : Integrable (fun x => (χ x*du x)*φ x) volume :=
    ((χ.contDiff.continuous.mul hdu).mul φ.contDiff.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left φ.hasCompactSupport)
  have hDer (x : EuclideanSpace ℝ (Fin n)) :
      PDE.partialDeriv i ψ.toFun x=
        PDE.partialDeriv i χ.toFun x*φ x+χ x*PDE.partialDeriv i φ.toFun x := by
    exact PDE.partialDeriv_mul
      ((χ.contDiff.differentiable (by simp)).differentiableAt)
      ((φ.contDiff.differentiable (by simp)).differentiableAt)
  have hL : (∫ x,u x*PDE.partialDeriv i ψ.toFun x)=
      (∫ x,(PDE.partialDeriv i χ.toFun x*u x)*φ x)+
        ∫ x,(χ x*u x)*PDE.partialDeriv i φ.toFun x := by
    rw [←integral_add h2 h1]
    apply integral_congr_ae
    filter_upwards with x
    rw [hDer]
    ring
  have hR : (∫ x,du x*ψ.toFun x)=∫ x,(χ x*du x)*φ x := by
    apply integral_congr_ae
    filter_upwards with x
    change du x*(χ x*φ x)=(χ x*du x)*φ x
    ring
  have he := hWeak ψ (subset_univ _)
  simp only [PDE.iteratedPartialDeriv,domainMeasure,Measure.restrict_univ,
    List.length_singleton,pow_one,neg_one_mul] at he ⊢
  rw [hL,hR] at he
  change (∫ x,χ x*u x*PDE.partialDeriv i φ.toFun x)=
    -(∫ x,(χ x*du x+PDE.partialDeriv i χ.toFun x*u x)*φ x)
  simp_rw [add_mul]
  rw [integral_add h3 h2]
  linarith only [he]

end WeightedCalderon.CriticalRegularity
