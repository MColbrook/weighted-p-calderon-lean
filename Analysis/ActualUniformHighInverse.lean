module

public import UniformRescaledInverse
public import UniformFamilyShrink
public import ActualLinearL2Inverse

/-!
# Uniform higher inverse for the actual transformed finite-wave operator

The L2 inverse, coefficient family, true distributional-to-H1 upgrade,
all-order uniform estimate, and bounded rescaled graph lift are all
constructed by proved theorems. No H1/higher regularity, coefficient
budget, desired inverse, or desired Sobolev estimate is an input.
The physical output is a fixed compact localization of the same original
L2 solution. Its tested equation on an inner region where the cutoff is
one is identified separately by LocalizedInverseTested.
Author: Codex AI. Actual coefficient construction
reused from Codex AI; L2 inverse and graph lift from
Codex AI. Mathlib/PDEAtlas analytic reuse is Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open MeasureTheory Set
open scoped ENNReal Sobolev ContDiff InnerProductSpace
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Friedrichs WeightedCalderon.SobolevLift WeightedCalderon.Semiclassical
open WeightedCalderon.CompactTest WeightedCalderon.WeakProblem

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space (n + 2))}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 3000000 in
theorem exists_actual_uniform_high_inverse (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c χ : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχnonneg : ∀ x, 0 ≤ χ x) (hχone : ∀ x ∈ Ω, χ x = 1)
    (K : Set (Space (n + 2))) (hK : IsCompact K) (hΩK : (Ω : Set (Space (n + 2))) ⊆ K)
    (μ : Approximation.Mollifier (n + 2)) (k : ℕ)
    (ψ : NativeTest (n + 2)) (hψ : tsupport ψ.toFun ⊆ (Ω : Set (Space (n + 2)))) :
    ∃ (q : ℝ → SmoothTestCoefficients (n + 2)) (ε CH : ℝ),
      0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧ 0 ≤ CH ∧
      ∃ R : ℝ → (LocalL2 Ω →L[ℝ] LocalL2 Ω),
        ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε →
        (∀ hs : |h| < C.radius, ∀ φ : SmoothTest Ω, ∀ y ∈ Ω,
          actualTransformedLinearizedScalar p hp ell theta C v M c h hh.ne' hs φ y =
            perturbedProductModel p h 0 1 (flattenedModelCoefficient p)
              (flattenedModelCoefficient_contDiff p) (q h) φ y) ∧
        (∀ (f : LocalL2 Ω) (φ : SmoothTest Ω),
          (∫ y, R h f y * perturbedProductModelFormalAdjoint p h 0 1
            (flattenedModelCoefficient p) (flattenedModelCoefficient_contDiff p) (q h) φ y
              ∂volume.restrict (Ω : Set (Space (n + 2)))) =
            ∫ y, f y * φ y ∂volume.restrict (Ω : Set (Space (n + 2)))) ∧
        ∃ Rhat : WkpSpaceOn (n + 2) k 2 univ →L[ℝ] WkpSpaceOn (n + 2) (k + 2) 2 univ,
          ‖Rhat‖ ≤ CH / h ∧
          ∀ F : WkpSpaceOn (n + 2) k 2 univ,
            wkpBaseCoordinateCLM (dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') (Rhat F)) =
              nativeLocalizedL2Operator Ω.isOpen.measurableSet ψ (R h)
                (dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') F) := by
  obtain ⟨E, G, hE, hG, W, hWR, hWfloor, hWF, hSource⟩ :=
    exists_actual_uniformEllipticFamily p hp ell theta C v hv hvp M c χ hc hχ hχc hχnonneg hχone
  obtain ⟨q, h0, CI, hh0, hh0R, hh01, hCI, R, hR⟩ :=
    exists_actual_transformedLinearized_L2_inverse p hp ell theta C v hv hvp M c hc K hK hΩK
  let ε := min W.radius h0
  have he : 0 < ε := lt_min W.radius_pos hh0
  have heW : ε ≤ W.radius := min_le_left _ _
  have he0 : ε ≤ h0 := min_le_right _ _
  let W' := shrinkUniformEllipticFamily W ε he heW
  let Rs : SmallParameter W'.radius → (LocalL2 Ω →L[ℝ] LocalL2 Ω) := fun s ↦ R (s : ℝ)
  have hRp (s : SmallParameter W'.radius) := hR (s : ℝ) s.property.1 (s.property.2.trans he0)
  have hRsN (s : SmallParameter W'.radius) : ‖Rs s‖ ≤ CI / (s : ℝ) := (hRp s).1
  have hRsEq (s : SmallParameter W'.radius) (f : LocalL2 Ω) :
      FamilyAdjointEquation W' s (Rs s f) f := by
    have hs : |(s : ℝ)| < C.radius := by
      rw [abs_of_pos s.property.1]
      exact (s.property.2.trans heW).trans_lt hWR
    let old : SmallParameter W.radius := ⟨s, s.property.1, s.property.2.trans heW⟩
    have hcoef : W'.coefficient s = extendedFullLinearCoefficient 0 1 p E G χ (s : ℝ) := by
      funext t
      exact hWF old t
    have hT : ∀ φ : SmoothTest Ω, ∀ y ∈ Ω,
        secondOrderTestOperator (s : ℝ) (W'.coefficient s (.inl ())) (W'.smooth s _)
          (fun i ↦ W'.coefficient s (.inr (.inl i))) (fun i ↦ W'.smooth s _)
          (fun i j ↦ W'.coefficient s (.inr (.inr (i,j)))) (fun i j ↦ W'.smooth s _) φ y =
            perturbedProductModel p (s : ℝ) 0 1 (flattenedModelCoefficient p)
              (flattenedModelCoefficient_contDiff p) (q (s : ℝ)) φ y := by
      intro φ y hy
      have ht := (hSource old hs φ y hy).symm.trans ((hRp s).2.1 hs φ y hy)
      simpa only [extendedFullLinearTestOperator, hcoef] using ht
    exact familyAdjointEquation_of_actual_adjoint W' s
      (perturbedProductModel p (s : ℝ) 0 1 (flattenedModelCoefficient p)
        (flattenedModelCoefficient_contDiff p) (q (s : ℝ)))
      (perturbedProductModelFormalAdjoint p (s : ℝ) 0 1 (flattenedModelCoefficient p)
        (flattenedModelCoefficient_contDiff p) (q (s : ℝ))) hT
      (perturbedProductModel_pairing_adjoint p (s : ℝ) 0 1 (flattenedModelCoefficient p)
        (flattenedModelCoefficient_contDiff p) (q (s : ℝ))) (Rs s f) f ((hRp s).2.2 f)
  obtain ⟨CH, hCH, hHigh⟩ := exists_uniformFamily_rescaled_inverse W' Ω.isOpen μ k ψ hψ CI hCI.le Rs hRsN hRsEq
  refine ⟨q, ε, CH, he, heW.trans_lt hWR, heW.trans W.radius_le_one, hCH, R, ?_⟩
  intro h hh hhε
  let s : SmallParameter W'.radius := ⟨h, hh, hhε⟩
  obtain ⟨Rhat, hbase, hnorm, hinverse⟩ := hHigh s
  exact ⟨(hR h hh (hhε.trans he0)).2.1, (hR h hh (hhε.trans he0)).2.2,
    Rhat, hnorm, hinverse⟩

end WeightedCalderon.Profile
