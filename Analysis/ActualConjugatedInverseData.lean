module

public import ActualUniformHighInverse
public import FamilyTestAdjoint
public import PerturbedL2Inverse

/-!
# Actual conjugated L2 inverse with the manuscript Kc factor retained

The finite approximation and domain determine actual coefficient budgets.
Kc is then fixed by the proved absorption choice, and only afterwards is
the positive h interval restricted. The original L2 operator is constructed
by Hilbert duality. Its exact C0/(h*sqrt(Kc)) bound is retained.
Author: Codex AI; model coercivity and Hilbert duality
proofs reused from Codex AI; coefficient construction from the analytic-review agent.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open MeasureTheory Set
open scoped ENNReal Sobolev ContDiff
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Friedrichs WeightedCalderon.CompactTest WeightedCalderon.WeakProblem

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space (n + 2))}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 3000000 in
theorem exists_actual_conjugated_inverse_data (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c χ : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχnonneg : ∀ x, 0 ≤ χ x) (hχone : ∀ x ∈ Ω, χ x = 1)
    (K : Set (Space (n + 2))) (hK : IsCompact K) (hΩK : (Ω : Set (Space (n + 2))) ⊆ K) :
    ∃ (q : ℝ → SmoothTestCoefficients (n + 2)) (W : UniformEllipticFamily (n + 2))
      (Kc C0 : ℝ) (R : ℝ → (LocalL2 Ω →L[ℝ] LocalL2 Ω)),
      1 ≤ Kc ∧ 0 < C0 ∧ W.radius < C.radius ∧
      C0 = 2 * modelH2EstimateConstant (n + 2) p (modelEllipticityLower p) (modelEllipticityUpper p) ∧
      ∀ s : SmallParameter W.radius,
        ‖R (s : ℝ)‖ ≤ C0 / ((s : ℝ) * Real.sqrt Kc) ∧
        (∀ hs : |(s : ℝ)| < C.radius, ∀ φ : SmoothTest Ω, ∀ y ∈ Ω,
          actualTransformedLinearizedScalar p hp ell theta C v M c (s : ℝ) s.property.1.ne' hs φ y =
            perturbedProductModel p (s : ℝ) 0 1 (flattenedModelCoefficient p)
              (flattenedModelCoefficient_contDiff p) (q (s : ℝ)) φ y) ∧
        (∀ φ : SmoothTest Ω, ∀ y ∈ Ω,
          familyTestOperator W s φ y = perturbedProductModel p (s : ℝ) 0 1 (flattenedModelCoefficient p)
            (flattenedModelCoefficient_contDiff p) (q (s : ℝ)) φ y) ∧
        (∀ (f : LocalL2 Ω) (φ : SmoothTest Ω),
          (∫ y, R (s : ℝ) f y * conjugatedPerturbedProductModelAdjoint p (s : ℝ) Kc 0 1
            (flattenedModelCoefficient p) (flattenedModelCoefficient_contDiff p) (q (s : ℝ)) φ y
              ∂volume.restrict (Ω : Set (Space (n + 2)))) =
            ∫ y, f y * φ y ∂volume.restrict (Ω : Set (Space (n + 2)))) := by
  obtain ⟨E, G, hE, hG, W, hWR, hWfloor, hWF, hSource⟩ :=
    exists_actual_uniformEllipticFamily p hp ell theta C v hv hvp M c χ hc hχ hχc hχnonneg hχone
  obtain ⟨q, δ, CQ, hδ, hδR, hδ1, hCQ, hQ, hop⟩ :=
    exists_actual_transformedLinearized_test_operator p hp ell theta C v hv hvp M c hc K hK hΩK
  obtain ⟨L0, hL0⟩ := hK.exists_bound_of_continuousOn (waveCoordinate (0 : Fin (n + 2))).continuous.continuousOn
  let L : ℝ := max 1 L0
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  have hslab : ∀ x ∈ Ω, |x (0 : Fin (n + 2))| ≤ L := by
    intro x hx
    have hb := (hL0 x (hΩK hx)).trans (le_max_right 1 L0)
    simpa only [Real.norm_eq_abs, waveCoordinate_apply] using! hb
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hκ := modelEllipticityLower_pos p hp
  have hupper := modelEllipticityUpper_nonneg p
  let Kc := perturbationChoiceK (n + 2) p (modelEllipticityLower p) (modelEllipticityUpper p) CQ L
  have hKprops := perturbationChoiceK_properties (n + 2) p (modelEllipticityLower p)
    (modelEllipticityUpper p) CQ L hp0 hκ hupper hCQ hL
  have hKc : 1 ≤ Kc := hKprops.1
  have hKpos : 0 < Kc := zero_lt_one.trans_le hKc
  let ε := min W.radius (min δ (conjugationStep p Kc L))
  have he : 0 < ε := lt_min W.radius_pos (lt_min hδ (conjugationStep_pos p Kc L hp0 hKpos hL))
  have heW : ε ≤ W.radius := min_le_left _ _
  have heδ : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have heStep : ε ≤ conjugationStep p Kc L := (min_le_right _ _).trans (min_le_right _ _)
  let W' := shrinkUniformEllipticFamily W ε he heW
  let C0 := 2 * modelH2EstimateConstant (n + 2) p (modelEllipticityLower p) (modelEllipticityUpper p)
  have hC0 : 0 < C0 := mul_pos (by norm_num)
    (modelH2EstimateConstant_pos (n + 2) p (modelEllipticityLower p) (modelEllipticityUpper p) hp0 hκ hupper)
  let R : ℝ → (LocalL2 Ω →L[ℝ] LocalL2 Ω) := fun h ↦
    perturbedProductModelL2RightInverse p h Kc 0 1 (flattenedModelCoefficient p)
      (flattenedModelCoefficient_contDiff p) (q h)
  refine ⟨q, W', Kc, C0, R, hKc, hC0, heW.trans_lt hWR, rfl, ?_⟩
  intro s
  have hs : |(s : ℝ)| < C.radius := by
    rw [abs_of_pos s.property.1]
    exact (s.property.2.trans heW).trans_lt hWR
  have hparams := conjugationStep_properties p (s : ℝ) Kc L hp0 s.property.1.le hKpos hL
    (s.property.2.trans heStep)
  have hlower : ∀ t, modelEllipticityLower p ≤ flattenedModelCoefficient p t := by
    intro t
    rw [flattenedModelCoefficient_eq_product]
    exact (productModelCoefficient_bounds p (kappa p) t).1
  have hupperB : ∀ t, |flattenedModelCoefficient p t| ≤ modelEllipticityUpper p := by
    intro t
    rw [flattenedModelCoefficient_eq_product]
    exact productModelCoefficient_abs_le p hp (kappa p) t
  have hspec := perturbedProductModelL2RightInverse_spec p (s : ℝ) Kc L hp0 s.property.1
    hparams.1 hL hKc hparams.2.1 hparams.2.2 0 1 (waveFirst_ne_second n) hslab
    (flattenedModelCoefficient p) (flattenedModelCoefficient_contDiff p)
    (modelEllipticityLower p) (modelEllipticityUpper p) hκ hupper hlower hupperB
    (q (s : ℝ)) CQ hCQ (hQ (s : ℝ) s.property.1 (s.property.2.trans heδ)) hKprops.2
  have hconst : perturbedL2InverseConstant (n + 2) p (s : ℝ) Kc
      (modelEllipticityLower p) (modelEllipticityUpper p) = C0 / ((s : ℝ) * Real.sqrt Kc) := by
    dsimp only [perturbedL2InverseConstant, C0]
  refine ⟨hspec.1.trans_eq hconst, fun hs φ y hy ↦ hop (s : ℝ) s.property.1
    (s.property.2.trans heδ) hs φ y hy, ?_, hspec.2⟩
  intro φ y hy
  let old : SmallParameter W.radius := ⟨s, s.property.1, s.property.2.trans heW⟩
  have hcoef : W'.coefficient s = extendedFullLinearCoefficient 0 1 p E G χ (s : ℝ) := by
    funext t
    exact hWF old t
  have ht := (hSource old hs φ y hy).symm.trans
    (hop (s : ℝ) s.property.1 (s.property.2.trans heδ) hs φ y hy)
  simpa only [familyTestOperator, extendedFullLinearTestOperator, hcoef] using ht

end WeightedCalderon.Profile
