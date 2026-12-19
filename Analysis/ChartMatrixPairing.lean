module

public import NativeMatrixFlux
public import PDE.Spaces.Sobolev.Localization.Cutoff.ZeroBoundary

/-! Genuine localized L2 matrix pairing from actual weak-row support.
The true native cutoff H10 derivative rows vanish off its topological
cutoff support. Therefore a local AE flux representation suffices for the
literal variational pairing against that actual cutoff test. No global
extended coefficient equation or supplied test-row certificate is assumed.
Reuse PDEAtlas Team Apache-2.0 true cutoff-row support and H10 density,
Mathlib actual L2 inner-product integrals; Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

 theorem actual_cutoffH10_derivative_zero_off {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (χ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (v : H10SpaceOn n Ω) (i : Fin n) :
    ∀ᵐ x ∂domainMeasure n Ω,x ∉ tsupport χ.toFun →
      derivCoordCLM i (cutoffH10 hΩ χ v) x=0 := by
  have hs := cutoffCLM_singleDeriv_tsupport_indicator_ae χ (v : WkpSpaceOn n 1 2 Ω) i
  change (tsupport χ.toFun).indicator (fun x => derivCoordCLM i (cutoffH10 hΩ χ v) x)
    =ᵐ[domainMeasure n Ω] fun x => derivCoordCLM i (cutoffH10 hΩ χ v) x at hs
  filter_upwards [hs] with x hx houtside
  rw [indicator_of_notMem houtside] at hx
  exact hx.symm

 theorem actual_cutoff_L2_pairing_eq_of_on_support {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (χ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (v : H10SpaceOn n Ω) (i : Fin n) (Q R : DerivLp n 2 Ω)
    (hQR : ∀ᵐ x ∂domainMeasure n Ω,x ∈ tsupport χ.toFun → Q x=R x) :
    ⟪Q,derivCoordCLM i (cutoffH10 hΩ χ v)⟫_ℝ=
      ⟪R,derivCoordCLM i (cutoffH10 hΩ χ v)⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hQR,actual_cutoffH10_derivative_zero_off hΩ χ v i] with x hx hz
  by_cases hs : x ∈ tsupport χ.toFun
  · rw [hx hs]
  · rw [hz hs,inner_zero_right,inner_zero_right]

 theorem actual_chart_matrixFlux_pairing_eq_of_on_cutoff {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (C : Fin n → Fin n → DerivLp n ∞ Ω) (Z : WkpSpaceOn n 1 2 Ω)
    (Q : Fin n → DerivLp n 2 Ω)
    (χ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hQ : ∀ᵐ x ∂domainMeasure n Ω,x ∈ tsupport χ.toFun →∀ i : Fin n,
      Q i x=∑ j : Fin n,C i j x*wkpCoordinateCLM (singleDerivIndex n j) Z x)
    (v : H10SpaceOn n Ω) :
    (∑ i : Fin n,⟪Q i,derivCoordCLM i (cutoffH10 hΩ χ v)⟫_ℝ)=
      interiorVariableCoeffForm (multiplicationCoefficientOperator C) Z (cutoffH10 hΩ χ v) := by
  have hrep := actualMatrixFlux_ae C Z
  calc
    _ = ∑ i : Fin n,⟪actualMatrixFlux C Z i,derivCoordCLM i (cutoffH10 hΩ χ v)⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i hi
      apply actual_cutoff_L2_pairing_eq_of_on_support hΩ χ v i
      filter_upwards [hQ,hrep] with x hx hr hxs
      exact (hx hxs i).trans (hr i).symm
    _ = _ := actualMatrixFlux_pairing_eq_form C Z (cutoffH10 hΩ χ v)

end WeightedCalderon.CriticalRegularity
