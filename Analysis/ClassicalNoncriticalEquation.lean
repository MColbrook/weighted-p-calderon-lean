module

public import ClassicalFluxEquation
public import OriginalWeightGeometry

/-!
# The literal classical weighted p-Laplace equation on the original open set

All smoothness and integrability here are local to the stated open set.
The weight may have arbitrary values outside it. The actual compact-test
inner-product equation is first identified with the component weak equation;
local integration by parts and the fundamental lemma then give the actual
pointwise divergence. The flux and canonical gradient are the existing ones.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open PDE.Elliptic.Regularity.Quasilinear.Bootstrap
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
theorem hasZeroWeakDivergenceOn_of_continuousOn_inner_tests
    (Ω : TopologicalSpace.Opens (Space n)) (F : Space n → Space n)
    (hF : ContinuousOn F (Ω : Set (Space n)))
    (heq : ∀ φ : SmoothTest Ω,
      (∫ x : Space n, ⟪F x, gradient (φ : Space n → ℝ) x⟫_ℝ) = 0) :
    HasZeroWeakDivergenceOn (Ω : Set (Space n)) (fun i x => F x i) := by
  intro φ
  let ψ : SmoothTest Ω := ⟨φ.1.toFun, φ.1.contDiff, φ.1.hasCompactSupport, φ.2⟩
  have hterms (i : Fin n) : Integrable
      (fun x : Space n => F x i * PDE.partialDeriv i φ.1.toFun x) volume := by
    have hFi : ContinuousOn (fun x => F x i) (Ω : Set (Space n)) := by
      simpa only [Function.comp_def, waveCoordinate_apply] using!
        (waveCoordinate i).continuous.comp_continuousOn hF
    have ht := integrable_compact_test_mul_of_continuousOn
      (Ω : Set (Space n)) (fun x => F x i)
      (coordinateTestDerivative i ψ : Space n → ℝ) hFi
      (coordinateTestDerivative i ψ).contDiff.continuous
      (coordinateTestDerivative i ψ).hasCompactSupport
      (coordinateTestDerivative i ψ).tsupport_subset
    have hderiv : (coordinateTestDerivative i ψ : Space n → ℝ) = PDE.partialDeriv i φ.1.toFun := by
      funext x
      simp only [coordinateTestDerivative_apply, derivative_apply, PDE.partialDeriv,
        EuclideanSpace.basisFun_apply]
      rfl
    simpa only [hderiv] using ht
  calc
    (∑ i : Fin n, ∫ x : Space n, F x i * PDE.partialDeriv i φ.1.toFun x) =
        ∫ x : Space n, ∑ i : Fin n, F x i * PDE.partialDeriv i φ.1.toFun x :=
      (integral_finsetSum _ (fun i _ => hterms i)).symm
    _ = ∫ x : Space n, ⟪F x, gradient (ψ : Space n → ℝ) x⟫_ℝ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      change (∑ i : Fin n, F x i * PDE.partialDeriv i φ.1.toFun x) =
        ⟪F x, gradient (ψ : Space n → ℝ) x⟫_ℝ
      rw [EuclideanSpace.real_inner_eq_sum]
      simp only [PDE.gradient_apply_eq_partialDeriv]
      rfl
    _ = 0 := heq ψ

set_option maxHeartbeats 1500000 in
theorem weighted_flux_contDiffOn_of_smooth_noncritical
    (O : Set (Space n)) (hO : IsOpen O) (p : ℝ) (γ u : Space n → ℝ)
    (hγ : ContDiffOn ℝ ∞ γ O) (hu : ContDiffOn ℝ ∞ u O)
    (hne : ∀ x ∈ O, gradient u x ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => flux p (γ x) (gradient u x)) O := by
  have hg := NonlinearRegularity.gradient_contDiffOn_infty O hO u hu
  intro x hx
  have hγx := hγ.contDiffAt (hO.mem_nhds hx)
  have hgx := hg.contDiffAt (hO.mem_nhds hx)
  have hf : ContDiffAt ℝ ∞ (fun y => γ y • flux p 1 (gradient u y)) x :=
    hγx.smul ((contDiffAt_flux p 1 (gradient u x) (hne x hx)).comp x hgx)
  convert hf.contDiffWithinAt using 1
  ext y
  simp only [flux, one_mul, smul_smul]

set_option maxHeartbeats 1500000 in
theorem classical_weighted_pLaplace_eq_zero_of_smooth_noncritical
    (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ) (γ u : Space n → ℝ)
    (hγ : ContDiffOn ℝ ∞ γ (Ω : Set (Space n)))
    (hu : ContDiffOn ℝ ∞ u (Ω : Set (Space n)))
    (hne : ∀ x ∈ Ω, gradient u x ≠ 0)
    (heq : ∀ φ : SmoothTest Ω,
      (∫ x : Space n, ⟪flux p (γ x) (gradient u x),
        gradient (φ : Space n → ℝ) x⟫_ℝ) = 0) :
    ∀ x ∈ Ω, (∑ i : Fin n, PDE.partialDeriv i
      (fun y => γ y * ‖gradient u y‖ ^ (p - 2) * gradient u y i) x) = 0 := by
  have hF := weighted_flux_contDiffOn_of_smooth_noncritical
    (Ω : Set (Space n)) Ω.isOpen p γ u hγ hu hne
  have hw := hasZeroWeakDivergenceOn_of_continuousOn_inner_tests Ω
    (fun x => flux p (γ x) (gradient u x)) hF.continuousOn heq
  have hFc (i : Fin n) : ContDiffOn ℝ 1
      (fun x => flux p (γ x) (gradient u x) i) (Ω : Set (Space n)) := by
    have hproj : ContDiff ℝ 1 (waveCoordinate i) := (waveCoordinate i).contDiff
    have hc := hproj.comp_contDiffOn (hF.of_le (by norm_num))
    simpa only [Function.comp_def, waveCoordinate_apply] using! hc
  have hd := classical_component_divergence_eq_zero_of_weak
    (Ω : Set (Space n)) Ω.isOpen _ hFc hw
  simpa only [flux, PiLp.smul_apply, smul_eq_mul] using! hd


end WeightedCalderon.Nonlinear
