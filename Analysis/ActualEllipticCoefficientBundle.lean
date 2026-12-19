module

public import ActualFullLinearFamilies
public import ExtendedLinearTestOperator
public import EllipticCutoffGraph
public import NativeLinearCoefficientBounds

/-!
# Actual uniformly elliptic coefficient package for the finite-ansatz inverse

Starting only from the finite correctors, their true corrected coordinates,
the smooth logarithmic weight and a fixed compact cutoff equal to one on
the test domain, this constructs every global graph, representative, native
drift and arbitrary finite derivative-row bound required by the scaled
elliptic estimates. None of those analytic budgets is an input.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ENNReal Sobolev ContDiff Distributions

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space (n + 2))}

set_option maxHeartbeats 2000000 in
theorem exists_actual_uniform_elliptic_coefficients (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c χ : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχnonneg : ∀ x, 0 ≤ χ x) (hχone : ∀ x ∈ Ω, χ x = 1) :
    ∃ (E : Fin (n + 2) → Fin (n + 2) → (Space (n + 2) × ℝ) × ℝ → ℝ)
      (G : Fin (n + 2) → (Space (n + 2) × ℝ) × ℝ → ℝ)
      (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i))
      (ε B : ℝ) (D : ℕ → ℝ),
      0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧ 0 ≤ B ∧ (∀ r, 0 ≤ D r) ∧
      ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε →
        ∃ A : FullLinearCoefficientIndex (n + 2) → W^{1,∞}(ℝ^(n + 2)),
        ∃ Lip : FullLinearCoefficientIndex (n + 2) → NNReal,
        ∃ J : FullLinearCoefficientIndex (n + 2) → List (Fin (n + 2)) → DerivLp (n + 2) ∞ Set.univ,
          (∀ t, ∀ α : DerivIndex (n + 2) 1,
            ((A t : WkpAmbientOn (n + 2) 1 ∞ Set.univ) α : Space (n + 2) → ℝ) =ᵐ[volume]
              PDE.iteratedPartialDeriv α.toList (extendedFullLinearCoefficient 0 1 p E G χ h t)) ∧
          (∀ t, LipschitzWith (Lip t) (extendedFullLinearCoefficient 0 1 p E G χ h t)) ∧
          (∀ t, (Lip t : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * B / h) ∧
          (∀ t, ‖wkpBaseCoordinateCLM (A t)‖ ≤ B) ∧
          (∀ t, ‖A t‖ ≤ B / h) ∧
          AEUniformlyElliptic
            (fun i j => wkpBaseCoordinateCLM (A (.inr (.inr (i,j))))) (modelEllipticityLower p / 2) ∧
          (∀ j, ‖nativeFullLinearDrift h A j‖ ≤ h * ((((n + 2 : ℕ) : ℝ) + 1) * B)) ∧
          ‖nativeFullLinearPotential A‖ ≤ B ∧
          (∀ t β, (J t β : Space (n + 2) → ℝ) =ᵐ[SobolevSpace.domainMeasure (n + 2) Set.univ]
            PDE.iteratedPartialDeriv β (extendedFullLinearCoefficient 0 1 p E G χ h t)) ∧
          (∀ r : ℕ, ∀ t, ∀ β : List (Fin (n + 2)), β.length ≤ r → h ^ β.length * ‖J t β‖ ≤ D r) ∧
          ∀ hs : |h| < C.radius, ∀ φ : SmoothTest Ω, ∀ y ∈ Ω,
            actualTransformedLinearizedScalar p hp ell theta C v M c h hh.ne' hs φ y =
              extendedFullLinearTestOperator 0 1 p h E G hE hG χ hχ φ y := by
  have hΩsupport : (Ω : Set (Space (n + 2))) ⊆ tsupport χ := by
    intro x hx
    apply subset_tsupport χ
    change χ x ≠ 0
    rw [hχone x hx]
    exact one_ne_zero
  obtain ⟨E, G, hE, hG, ε0, he0, he0R, he01, hEp, hGp, hsource⟩ :=
    exists_actual_fullLinear_families p hp ell theta C v hv hvp M c hc (tsupport χ) hχc hΩsupport
  obtain ⟨ε1, B, he1, he11, hB, hgraphs⟩ := exists_extendedFullLinear_uniform_graphs 0 1 p hp
    E G hE hG hEp hGp χ hχ hχc hχnonneg
  obtain ⟨D, hD, hjets⟩ := exists_extendedFullLinear_jet_rows 0 1 p hp E G hE hG hEp hGp χ hχ hχc
  let ε := min ε0 ε1
  refine ⟨E, G, hE, hG, ε, B, D, lt_min he0 he1,
    (min_le_left _ _).trans_lt he0R, (min_le_left _ _).trans he01, hB, hD,
    fun h hh hhε => ?_⟩
  obtain ⟨A, Lip, hrows, hLip, hLipBound, hBase, hNorm, hEll⟩ := hgraphs h hh (hhε.trans (min_le_right _ _))
  obtain ⟨J, hJrows, hJBound⟩ := hjets h hh (hhε.trans ((min_le_left _ _).trans he01))
  refine ⟨A, Lip, J, hrows, hLip, hLipBound, hBase, hNorm, hEll,
    fun j => nativeFullLinearDrift_norm_le h hh A B hBase hNorm j,
    nativeFullLinearPotential_norm_le A B hBase, hJrows, hJBound, fun hs φ y hy => ?_⟩
  rw [extendedFullLinearTestOperator_eq 0 1 p h E G hE hG χ hχ hχone]
  exact hsource h hh (hhε.trans (min_le_left _ _)) hs φ y hy


end WeightedCalderon.Profile
