module

public import ActualNonlinearVariation
public import LocalClassicalFluxPairing
public import ActualBackgroundGradientFamily
public import WeakNonlinearPiolaEquation

/-!
# The actual finite-ansatz residual is the true normalized nonlinear weak forcing

The true background noncriticality is proved internally. Hence the actual
transformed nonlinear flux is smooth on the open test domain even when
1<p<2. Local classical integration by parts identifies its normalized weak
pairing with the literal actual nonlinear residual, without a residual or
weak-equation identification hypothesis.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ENNReal ContDiff Distributions InnerProductSpace

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space (n + 2))}

theorem exists_actual_baselineResidual_weak_pairing (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (K : Set (Space (n + 2))) (hK : IsCompact K) (hΩK : (Ω : Set (Space (n + 2))) ⊆ K) :
    ∃ ε : ℝ, 0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧
      ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε → ∀ hsmall : |h| < C.radius, ∀ φ : SmoothTest Ω,
        let app := actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hsmall
        let q : Space (n + 2) → ℝ := fun y => kappa p * Real.exp
          (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y))
        (∫ y : Space (n + 2), normalizedVectorFluxTestIntegrand p h 0 q
          (actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hsmall app) φ y) =
            functionPairing (actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hsmall app) φ := by
  obtain ⟨F, ε, hF, hFp, hε, hεR, hε1, hzero, hlower, hvalue⟩ :=
    exists_actual_backgroundGradient_family p hp ell theta C v hv hvp M K hK
  refine ⟨ε, hε, hεR, hε1, fun h hh hhε hsmall φ => ?_⟩
  let X := correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall
  let J := fun y => fderiv ℝ (correctedFlatten n p hp h ell theta) (X y)
  let γ : Space (n + 2) → ℝ := fun y => Real.exp (c (X y))
  let j : Space (n + 2) → ℝ := fun y => (J y).det
  let app := actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hsmall
  let q : Space (n + 2) → ℝ := fun y => kappa p * γ y
  have hX : ContDiff ℝ ∞ X := correctedFlattenInverse_contDiff n p hp ell theta C h hh.ne' hsmall
  have hMap := correctedFlatten_contDiff n p hp h ell theta C.ell_smooth C.theta_smooth
  have hJ : ContDiff ℝ ∞ J := (hMap.fderiv_right (by simp)).comp hX
  have hγ : ContDiff ℝ ∞ γ := (hc.comp hX).exp
  have hj : ContDiff ℝ ∞ j := contDiff_endomorphism_det n J hJ
  have happ : ContDiff ℝ ∞ app := actualRelativeAmplitude_contDiff n p hp ell theta C v hv M h hh.ne' hsmall
  have hZapp : ContDiff ℝ ∞ (relativeGradient 0 h app) := relativeGradient_contDiff h 0 app happ
  have hκ : ContDiff ℝ ∞ (fun _ : Space (n + 2) => kappa p) := contDiff_const
  have hq : ContDiff ℝ ∞ q := hκ.mul hγ
  have hqn : ∀ y, q y ≠ 0 := fun y => mul_ne_zero (kappa_pos p hp).ne' (Real.exp_ne_zero _)
  have hnonzero (y : Space (n + 2)) (hy : y ∈ Ω) :
      (J y).adjoint (relativeGradient 0 h app y) ≠ 0 := by
    have hbnd := hlower h (by rwa [abs_of_pos hh]) y (hΩK hy) (y 1 / h)
    rw [hvalue h hh hhε hsmall y (hΩK hy)] at hbnd
    change (1 / 4 : ℝ) < ‖(J y).adjoint (relativeGradient 0 h app y)‖ at hbnd
    exact norm_ne_zero_iff.mp (ne_of_gt (lt_trans (by norm_num) hbnd))
  have hFlux : ContDiffOn ℝ ∞
      (actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hsmall app) Ω := by
    intro y hy
    let Z : Space (n + 2) × ℝ → Space (n + 2) := fun z => relativeGradient 0 h app z.1
    have hZ : ContDiff ℝ ∞ Z := hZapp.comp contDiff_fst
    have hjne : j y ≠ 0 := (correctedFlatten_det_pos n p hp ell theta C h hh.ne' hsmall (X y)).ne'
    have hParam := parameterizedTransformedFlux_contDiffAt p γ j hγ hj J hJ Z hZ (y, 0) hjne (hnonzero y hy)
    have hConst : ContDiff ℝ ∞ (fun _ : Space (n + 2) => (0 : ℝ)) := contDiff_const
    have hSlice := hParam.comp y ((contDiff_id.prodMk hConst).contDiffAt)
    change ContDiffWithinAt ℝ ∞ (fun z => transformedFlux p (γ z) (j z) (J z) (relativeGradient 0 h app z)) Ω y
    convert! hSlice.contDiffWithinAt using 1
  have hPair := local_classical_normalizedFlux_pairing p h 0 q hq hqn
    (actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hsmall app) (hFlux.of_le (by norm_num)) φ
  exact hPair

end WeightedCalderon.Profile
