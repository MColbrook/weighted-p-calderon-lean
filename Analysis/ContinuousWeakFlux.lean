module

public import ContinuousFluxPairing
public import NoncriticalSmoothBootstrap
public import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The literal gradient-test equation feeds the proved noncritical bootstrap

Continuity of the actual flux proves every compact-test component
integrable. The finite Euclidean inner-product formula then identifies the
single gradient integral with the native sum of component integrals.
The regularity theorem reuses the already checked noncritical C2-to-smooth
bootstrap and assumes no smoothness conclusion or differentiated equation.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open PDE.Elliptic.Regularity.Quasilinear.Bootstrap
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace

variable {d n : ℕ}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
theorem hasZeroWeakDivergenceOn_of_continuous_inner_tests
    (Ω : TopologicalSpace.Opens (Space d)) (F : Space d → Space d) (hF : Continuous F)
    (heq : ∀ φ : SmoothTest Ω,
      (∫ x : Space d, ⟪F x, gradient (φ : Space d → ℝ) x⟫_ℝ) = 0) :
    HasZeroWeakDivergenceOn (Ω : Set (Space d)) (fun i x => F x i) := by
  intro φ
  let ψ : SmoothTest Ω := ⟨φ.1.toFun, φ.1.contDiff, φ.1.hasCompactSupport, φ.2⟩
  have hterms (i : Fin d) : Integrable
      (fun x : Space d => F x i * PDE.partialDeriv i φ.1.toFun x) volume := by
    have hFi : Continuous (fun x => F x i) := by
      simpa only [Function.comp_def, waveCoordinate_apply] using! (waveCoordinate i).continuous.comp hF
    have ht := functionPairing_integrable (fun x => F x i) hFi (coordinateTestDerivative i ψ)
    have hderiv : (coordinateTestDerivative i ψ : Space d → ℝ) = PDE.partialDeriv i φ.1.toFun := by
      funext x
      simp only [coordinateTestDerivative_apply, derivative_apply, PDE.partialDeriv,
        EuclideanSpace.basisFun_apply]
      rfl
    simpa only [hderiv] using ht
  calc
    (∑ i : Fin d, ∫ x : Space d, F x i * PDE.partialDeriv i φ.1.toFun x) =
        ∫ x : Space d, ∑ i : Fin d, F x i * PDE.partialDeriv i φ.1.toFun x :=
      (integral_finsetSum _ (fun i _ => hterms i)).symm
    _ = ∫ x : Space d, ⟪F x, gradient (ψ : Space d → ℝ) x⟫_ℝ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      change (∑ i : Fin d, F x i * PDE.partialDeriv i φ.1.toFun x) =
        ⟪F x, gradient (ψ : Space d → ℝ) x⟫_ℝ
      rw [EuclideanSpace.real_inner_eq_sum]
      simp only [PDE.gradient_apply_eq_partialDeriv]
      rfl
    _ = 0 := heq ψ

set_option maxHeartbeats 1500000 in
theorem contDiffOn_infty_of_noncritical_gradient_tests
    (Ω : TopologicalSpace.Opens (Space (n + 2))) (p : ℝ) (hp : 1 < p)
    (γ u : Space (n + 2) → ℝ) (hγ : ContDiff ℝ ∞ γ)
    (hγpos : ∀ x ∈ Ω, 0 < γ x) (hu : ContDiff ℝ 2 u)
    (hne : ∀ x ∈ Ω, gradient u x ≠ 0)
    (heq : ∀ φ : SmoothTest Ω,
      (∫ x : Space (n + 2), ⟪flux p (γ x) (gradient u x),
        gradient (φ : Space (n + 2) → ℝ) x⟫_ℝ) = 0) :
    ContDiffOn ℝ ∞ u (Ω : Set (Space (n + 2))) := by
  letI : Fact (0 < n + 2) := ⟨by omega⟩
  have hF : Continuous (fun x => flux p (γ x) (gradient u x)) :=
    continuous_weighted_flux p hp _ _ hγ.continuous
      (gradient_continuous_of_contDiff_one u (hu.of_le (by norm_num)))
  have hz := hasZeroWeakDivergenceOn_of_continuous_inner_tests Ω
    (fun x => flux p (γ x) (gradient u x)) hF heq
  exact NonlinearRegularity.contDiffOn_infty_of_noncritical_weighted_pLaplace
    (Ω : Set (Space (n + 2))) Ω.isOpen p hp γ u
    (hγ.of_le (by exact_mod_cast le_top)) hγpos hu.contDiffOn hne hz


end WeightedCalderon.Nonlinear
