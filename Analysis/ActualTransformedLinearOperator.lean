module

public import ActualTransformedCoefficientFamilies
public import NormalizedScalarOperator
public import PeriodicTestCoefficientRecords

/-!
# Actual transformed D_Z linearized operator equals the bounded perturbation

The matrix below is the true nonlinear D_Z derivative at the actual finite
ansatz and the coordinate Jacobian is the true Fréchet derivative. Starting
only from the finite correctors, corrected coordinates and smooth b, the
result constructs the literal Q coefficients, proves all seven actual
bounds and identifies the normalized source expression with P₀,h + Q_h.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space (n + 2))}

def actualTransformedDerivativeEntries (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (M : ℕ) (c : Space (n + 2) → ℝ)
    (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius) (i j : Fin (n + 2)) (y : Space (n + 2)) : ℝ :=
  let x := correctedFlattenInverse n p hp ell theta C h hh hsmall y
  let J := fderiv ℝ (correctedFlatten n p hp h ell theta) x
  fderiv ℝ (transformedFlux p (Real.exp (c x)) J.det J)
    (relativeGradient 0 h (actualRelativeAmplitude n p hp ell theta C v M h hh hsmall) y)
    (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j) i

def actualTransformedLinearizedScalar (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (M : ℕ) (c : Space (n + 2) → ℝ)
    (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius) (f : Space (n + 2) → ℝ) :
    Space (n + 2) → ℝ :=
  normalizedSourceScalarOperator (kappa p) p h 0
    (fun y => c (correctedFlattenInverse n p hp ell theta C h hh hsmall y))
    (actualTransformedDerivativeEntries p hp ell theta C v M c h hh hsmall) f

theorem exists_actual_transformedLinearized_test_operator (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (K : Set (Space (n + 2))) (hK : IsCompact K) (hΩK : (Ω : Set (Space (n + 2))) ⊆ K) :
    ∃ (q : ℝ → SmoothTestCoefficients (n + 2)) (δ B : ℝ),
      0 < δ ∧ δ < C.radius ∧ δ ≤ 1 ∧ 0 ≤ B ∧
      (∀ h : ℝ, 0 < h → h ≤ δ → TestCoefficientBounds Ω h B (q h)) ∧
      (∀ h : ℝ, ∀ hh : 0 < h, h ≤ δ → ∀ hsmall : |h| < C.radius,
        ∀ φ : SmoothTest Ω, ∀ y ∈ Ω,
          actualTransformedLinearizedScalar p hp ell theta C v M c h hh.ne' hsmall (φ : Space (n + 2) → ℝ) y =
            perturbedProductModel p h 0 1 (flattenedModelCoefficient p)
              (flattenedModelCoefficient_contDiff p) (q h) φ y) := by
  obtain ⟨E, G, hE, hG, δ, CQ, hδ, hδR, hδ1, hCQ, hEp, hGp, hD, hgrad, hsym, hjets, hnorm⟩ :=
    exists_actual_transformedCoefficient_families p hp ell theta C v hv hvp M c hc K hK hΩK
  let F := remainderCoefficientFamily 0 1 p E G
  have hF : ∀ t, ContDiff ℝ ∞ (F t) := remainderCoefficientFamily_contDiff 0 1 p E G hE hG
  have hFp : ∀ t, IsFastPeriodicFamily (flattenFastPeriod p) (F t) :=
    remainderCoefficientFamily_periodic 0 1 p hp E G hE hEp hGp
  let q : ℝ → SmoothTestCoefficients (n + 2) := periodicFamilyTestCoefficients 1 F hF
  obtain ⟨B, hB, hBounds⟩ := exists_periodicFamilyTestCoefficients_bounds 1 F hF
    (flattenFastPeriod p) (flattenFastPeriod_pos p hp) hFp K hK hΩK
  refine ⟨q, δ, B, hδ, hδR, hδ1, hB, fun h hh hs => hBounds h hh (hs.trans hδ1), ?_⟩
  intro h hh hhδ hsmall φ y hy
  let btilde : Space (n + 2) → ℝ := fun z => c (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall z)
  have hbtilde : ContDiff ℝ ∞ btilde := hc.comp
    (correctedFlattenInverse_contDiff n p hp ell theta C h hh.ne' hsmall)
  let Ep := fun i j => phaseFamilyPullback 1 (fun _ => 0) (E i j) h
  let Gp := fun i => phaseFamilyPullback 1 (fun _ => 0) (G i) h
  have hEp (i j) : ContDiff ℝ ∞ (Ep i j) := phaseFamilyPullback_contDiff 1 (fun _ => 0) _ contDiff_const (hE i j) h
  have hGp (i) : ContDiff ℝ ∞ (Gp i) := phaseFamilyPullback_contDiff 1 (fun _ => 0) _ contDiff_const (hG i) h
  let Km := diagonalModelMatrix h (0 : Fin (n + 2)) 1 (flattenedModelCoefficient p)
  have hKm : ∀ i j, ContDiff ℝ ∞ (Km i j) :=
    diagonalModelMatrix_contDiff h 0 1 _ (flattenedModelCoefficient_contDiff p)
  let A := perturbedMatrixCoefficient h Km Ep
  have hA : ∀ i j, ContDiff ℝ ∞ (A i j) := perturbedMatrixCoefficient_contDiff h Km Ep hKm hEp
  let D := actualTransformedDerivativeEntries p hp ell theta C v M c h hh.ne' hsmall
  have hDA : ∀ i j, EqOn (D i j) (fun z => kappa p * Real.exp (btilde z) * A i j z) Ω := by
    intro i j z hz
    simpa only [D, actualTransformedDerivativeEntries, btilde, A, Km, Ep,
      perturbedMatrixCoefficient, modelEntryFamily_pullback_eq_diagonal] using
      hD h hh hhδ hsmall i j z (hΩK hz)
  have hGrad : ∀ i, EqOn (coordinateDerivative i btilde) (Gp i) Ω := by
    intro i z hz
    exact (hgrad h hh hhδ hsmall i z (hΩK hz)).eq_of_nhds
  have hscalar := normalizedSourceScalarOperator_eq_test (kappa p) p h (kappa_pos p hp).ne'
    0 btilde hbtilde D A hA hDA Gp hGp hGrad φ y hy
  change actualTransformedLinearizedScalar p hp ell theta C v M c h hh.ne' hsmall (φ : Space (n + 2) → ℝ) y = _
  calc
    _ = shiftedWeightedDivergenceTest h 0
        (perturbedDriftCoefficient h (modelLeftDrift p 0) Gp)
        (perturbedDriftCoefficient_contDiff h _ _ (modelLeftDrift_contDiff p 0) hGp) A hA φ y := hscalar
    _ = _ := by
      have hop := actual_periodicCoefficient_model_decomposition (Ω := Ω) 0 1 (waveFirst_ne_second n) p h hh.ne' E G hE hG
      exact congrArg (fun L : Module.End ℝ (SmoothTest Ω) => L φ y) hop

end

end WeightedCalderon.Profile
