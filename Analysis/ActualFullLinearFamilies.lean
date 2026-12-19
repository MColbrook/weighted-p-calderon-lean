module

public import FullLinearTestOperator

/-! Full literal linear coefficient families constructed from the finite ansatz. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open Set
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff Distributions

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space (n + 2))}

set_option maxHeartbeats 1500000 in
theorem exists_actual_fullLinear_families (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (K : Set (Space (n + 2))) (hK : IsCompact K) (hΩK : (Ω : Set (Space (n + 2))) ⊆ K) :
    ∃ (E : Fin (n + 2) → Fin (n + 2) → (Space (n + 2) × ℝ) × ℝ → ℝ)
      (G : Fin (n + 2) → (Space (n + 2) × ℝ) × ℝ → ℝ)
      (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i)) (ε : ℝ),
      0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧
      (∀ i j, IsFastPeriodicFamily (flattenFastPeriod p) (E i j)) ∧
      (∀ i, IsFastPeriodicFamily (flattenFastPeriod p) (G i)) ∧
      ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε → ∀ hs : |h| < C.radius,
        ∀ φ : SmoothTest Ω, ∀ y ∈ Ω,
          actualTransformedLinearizedScalar p hp ell theta C v M c h hh.ne' hs φ y =
            fullLinearTestOperator 0 1 p h E G hE hG φ y := by
  obtain ⟨E, G, hE, hG, ε, CQ, he, heR, he1, hCQ, hEp, hGp, hD, hgrad, hsym, hjets, hnorm⟩ :=
    exists_actual_transformedCoefficient_families p hp ell theta C v hv hvp M c hc K hK hΩK
  refine ⟨E, G, hE, hG, ε, he, heR, he1, hEp, hGp, fun h hh hhε hs φ y hy => ?_⟩
  let btilde : Space (n + 2) → ℝ := fun z => c (correctedFlattenInverse n p hp ell theta C h hh.ne' hs z)
  have hbtilde : ContDiff ℝ ∞ btilde := hc.comp
    (correctedFlattenInverse_contDiff n p hp ell theta C h hh.ne' hs)
  let Ep := fun i j => phaseFamilyPullback 1 (fun _ => 0) (E i j) h
  let Gp := fun i => phaseFamilyPullback 1 (fun _ => 0) (G i) h
  have hEp (i j) : ContDiff ℝ ∞ (Ep i j) := phaseFamilyPullback_contDiff 1 (fun _ => 0) _ contDiff_const (hE i j) h
  have hGp (i) : ContDiff ℝ ∞ (Gp i) := phaseFamilyPullback_contDiff 1 (fun _ => 0) _ contDiff_const (hG i) h
  let Km := diagonalModelMatrix h (0 : Fin (n + 2)) 1 (flattenedModelCoefficient p)
  have hKm : ∀ i j, ContDiff ℝ ∞ (Km i j) :=
    diagonalModelMatrix_contDiff h 0 1 _ (flattenedModelCoefficient_contDiff p)
  let A := perturbedMatrixCoefficient h Km Ep
  have hA : ∀ i j, ContDiff ℝ ∞ (A i j) := perturbedMatrixCoefficient_contDiff h Km Ep hKm hEp
  let D := actualTransformedDerivativeEntries p hp ell theta C v M c h hh.ne' hs
  have hDA : ∀ i j, EqOn (D i j) (fun z => kappa p * Real.exp (btilde z) * A i j z) Ω := by
    intro i j z hz
    simpa only [D, actualTransformedDerivativeEntries, btilde, A, Km, Ep,
      perturbedMatrixCoefficient, modelEntryFamily_pullback_eq_diagonal] using
      hD h hh hhε hs i j z (hΩK hz)
  have hGrad : ∀ i, EqOn (coordinateDerivative i btilde) (Gp i) Ω := by
    intro i z hz
    exact (hgrad h hh hhε hs i z (hΩK hz)).eq_of_nhds
  have hscalar := normalizedSourceScalarOperator_eq_test (kappa p) p h (kappa_pos p hp).ne'
    0 btilde hbtilde D A hA hDA Gp hGp hGrad φ y hy
  have hop := actual_periodicCoefficient_model_decomposition (Ω := Ω) 0 1 (waveFirst_ne_second n)
    p h hh.ne' E G hE hG
  rw [← fullLinearTestOperator_eq_model_add_remainder 0 1 (waveFirst_ne_second n) p h E G hE hG] at hop
  exact hscalar.trans (congrArg (fun L : Module.End ℝ (SmoothTest Ω) => L φ y) hop)


end WeightedCalderon.Profile
