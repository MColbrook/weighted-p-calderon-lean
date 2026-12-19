module

public import NormalizedFluxLocality
public import LinearizedFluxCoordinates

/-!
# Actual finite-ansatz linearized flux versus the distributional test adjoint

The matrix coefficients are constructed from the true nonlinear D_Z tensor
at the actual finite ansatz. For every C¹ unknown, its literal normalized
flux test integral equals the pairing with any proven formal adjoint of the
same actual source-forward operator. The only operator identity input is
exactly the one already supplied by the actual L² right-inverse theorem;
no C¹ weak-flux or adjoint identification is assumed.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ENNReal ContDiff Distributions InnerProductSpace

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space (n + 2))}

def actualC1LinearizedFluxField (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (M : ℕ) (c : Space (n + 2) → ℝ)
    (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius) (g : Space (n + 2) → ℝ)
    (y : Space (n + 2)) : Space (n + 2) :=
  let X := correctedFlattenInverse n p hp ell theta C h hh hsmall
  let J := fun z => fderiv ℝ (correctedFlatten n p hp h ell theta) (X z)
  transformedLinearFluxField p h 0 (fun z => Real.exp (c (X z))) (fun z => (J z).det) J
    (actualRelativeAmplitude n p hp ell theta C v M h hh hsmall) g y

theorem exists_actual_C1_linearizedFlux_adjoint_bridge (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (K : Set (Space (n + 2))) (hK : IsCompact K) (hΩK : (Ω : Set (Space (n + 2))) ⊆ K) :
    ∃ δ : ℝ, 0 < δ ∧ δ < C.radius ∧ δ ≤ 1 ∧
      ∀ h : ℝ, ∀ hh : 0 < h, h ≤ δ → ∀ hsmall : |h| < C.radius,
      ∀ T Pstar : Module.End ℝ (SmoothTest Ω),
      (∀ ξ : SmoothTest Ω, ∀ y ∈ Ω,
        actualTransformedLinearizedScalar p hp ell theta C v M c h hh.ne' hsmall ξ y = T ξ y) →
      (∀ ξ φ : SmoothTest Ω, pairing (T ξ) φ = pairing ξ (Pstar φ)) →
      ∀ g : Space (n + 2) → ℝ, ContDiff ℝ 1 g → ∀ φ : SmoothTest Ω,
        let q : Space (n + 2) → ℝ := fun y => kappa p * Real.exp
          (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y))
        let I := normalizedVectorFluxTestIntegrand p h 0 q
          (actualC1LinearizedFluxField p hp ell theta C v M c h hh.ne' hsmall g) φ
        Integrable I volume ∧ (∫ y : Space (n + 2), I y) = functionPairing g (Pstar φ) := by
  obtain ⟨E, G, hE, hG, δ, CQ, hδ, hδR, hδ1, hCQ, hEp, hGp, hD, hgrad, hsym, hjets, hnorm⟩ :=
    exists_actual_transformedCoefficient_families p hp ell theta C v hv hvp M c hc K hK hΩK
  refine ⟨δ, hδ, hδR, hδ1, fun h hh hhδ hsmall T Pstar hT hPstar g hg φ => ?_⟩
  let X := correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall
  let b : Space (n + 2) → ℝ := fun y => c (X y)
  have hb : ContDiff ℝ ∞ b := hc.comp
    (correctedFlattenInverse_contDiff n p hp ell theta C h hh.ne' hsmall)
  let q : Space (n + 2) → ℝ := fun y => kappa p * Real.exp (b y)
  have hκ : ContDiff ℝ ∞ (fun _ : Space (n + 2) => kappa p) := contDiff_const
  have hq : ContDiff ℝ ∞ q := hκ.mul hb.exp
  have hqn : ∀ y, q y ≠ 0 := fun y => mul_ne_zero (kappa_pos p hp).ne' (Real.exp_ne_zero _)
  let Ep := fun i j => phaseFamilyPullback 1 (fun _ => 0) (E i j) h
  have hEp (i j) : ContDiff ℝ ∞ (Ep i j) := phaseFamilyPullback_contDiff 1 (fun _ => 0) _ contDiff_const (hE i j) h
  let Km := diagonalModelMatrix h (0 : Fin (n + 2)) 1 (flattenedModelCoefficient p)
  have hKm : ∀ i j, ContDiff ℝ ∞ (Km i j) :=
    diagonalModelMatrix_contDiff h 0 1 _ (flattenedModelCoefficient_contDiff p)
  let A := perturbedMatrixCoefficient h Km Ep
  have hA : ∀ i j, ContDiff ℝ ∞ (A i j) := perturbedMatrixCoefficient_contDiff h Km Ep hKm hEp
  let D := actualTransformedDerivativeEntries p hp ell theta C v M c h hh.ne' hsmall
  have hDA : ∀ i j, EqOn (D i j) (fun y => kappa p * Real.exp (b y) * A i j y) Ω := by
    intro i j y hy
    simpa only [D, actualTransformedDerivativeEntries, b, X, A, Km, Ep,
      perturbedMatrixCoefficient, modelEntryFamily_pullback_eq_diagonal] using
      hD h hh hhδ hsmall i j y (hΩK hy)
  have hsource : ∀ ξ : SmoothTest Ω, ∀ y ∈ Ω,
      normalizedSourceScalarOperator (kappa p) p h 0 b
        (fun i j y => kappa p * Real.exp (b y) * A i j y) ξ y = T ξ y := by
    intro ξ y hy
    rw [← normalizedSourceScalarOperator_congr_on_open (kappa p) p h 0 b D _
      (ξ : Space (n + 2) → ℝ) hDA y hy]
    exact hT ξ y hy
  have hFlux : EqOn (actualC1LinearizedFluxField p hp ell theta C v M c h hh.ne' hsmall g)
      (fun y => q y • matrixRelativeFluxField h 0 A g y) Ω := by
    intro y hy
    ext i
    let L : Space (n + 2) →L[ℝ] Space (n + 2) := fderiv ℝ
      (transformedFlux p (Real.exp (c (X y)))
        ((fderiv ℝ (correctedFlatten n p hp h ell theta) (X y)).det)
        (fderiv ℝ (correctedFlatten n p hp h ell theta) (X y)))
      (relativeGradient 0 h (actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hsmall) y)
    change L (relativeGradient 0 h g y) i = q y * ∑ j : Fin (n + 2), A i j y * relativeGradient 0 h g y j
    rw [euclideanCLM_coordinate_formula, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    change D i j y * relativeGradient 0 h g y j = q y * (A i j y * relativeGradient 0 h g y j)
    rw [hDA i j hy]
    dsimp only [q]
    ring
  have hInt := normalizedVectorFluxTestIntegrand_integrable_of_matrix_eq p h 0 q hq hqn
    A hA g hg _ hFlux φ
  have hEq := normalizedVectorFluxTestIntegrand_congr_on_domain p h 0 q hq hqn
    (actualC1LinearizedFluxField p hp ell theta C v M c h hh.ne' hsmall g) _ hFlux φ
  refine ⟨hInt, ?_⟩
  rw [hEq]
  exact normalizedExponentialMatrixFluxTest_eq_any_adjoint (kappa p) p h (kappa_pos p hp).ne'
    0 b hb A hA T Pstar hsource hPstar g hg φ

end WeightedCalderon.Profile
