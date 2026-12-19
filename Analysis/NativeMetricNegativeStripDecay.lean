module

public import NativeMetricNegativeStripSobolev
public import NativeNegativeStripHeight

/-!
# Actual superlinear lower-set measure decay from the negative-strip test

The true weak equation, actual symmetric positive full field, its upper
native norm cap, and actual relative comparison ellipticity yield the
complete lower-set measure inequality. The genuine capped-negative
plateau supplies the level height, and the actual Sobolev norm supplies
the q/2 power. Constants precede every subdomain in a fixed bounded set.
No global positive lower bound of the original field or measure recurrence
is supplied. The genuine matrix divergence forcing is retained in the displayed budget.
Matrix-load adaptation of the attributed scalar source: Codex AI; reuse the true native negative
Caccioppoli, Sobolev and indicator-norm proofs.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

def nativeMetricNegativeStripCutoffBudget {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (α Λ M μ : ℝ) (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) : ℝ :=
  (8*Λ*(∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖)^2+
    2*α*∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖^2)*(μ+1)^2+
    2*Λ*(n : ℝ)^2*‖testFunctionLpTop (Ω := V) η‖^2*M^2

theorem nativeMetricNegativeStripCutoffBudget_nonneg {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    {α Λ M μ : ℝ} (hα : 0 ≤ α) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hμ : -1 ≤ μ)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) :
    0 ≤ nativeMetricNegativeStripCutoffBudget (V := V) α Λ M μ η := by
  have hHeight : 0 ≤ μ+1 := by linarith
  dsimp only [nativeMetricNegativeStripCutoffBudget]
  positivity

theorem exists_uniform_metric_negative_strip_measure_decay {n : ℕ} [Fact (0 < n)]
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWb : Bornology.IsBounded W)
    {q : ENNReal} (hq2 : 2 ≤ q) (hqtop : q ≠ ⊤)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Set (EuclideanSpace ℝ (Fin n))) [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V],
      V ⊆ W → ∀ (u : WkpSpaceOn n 1 2 V) (θ ν μ : ℝ), θ < ν → ν < μ → -1 ≤ μ →
      ∀ (A D : Fin n → Fin n → DerivLp n ∞ V) (α : ℝ), AEUniformlyElliptic D α →
      AESymmetricCoefficient A → AEPositiveSemidefiniteCoefficient A →
      ∀ Λ : ℝ, 0 ≤ Λ → (∀ i j, ‖A i j‖ ≤ Λ) →
      (∀ i j, ∀ᵐ x ∂domainMeasure n V,
        0 < wkpBaseCoordinateCLM (u-wkpConstant θ) x → A i j x=D i j x) →
      ∀ G : Fin n → DerivLp n 2 V,
      (∀ w : H10SpaceOn n V,
        interiorVariableCoeffForm (multiplicationCoefficientOperator A) u w =
          -nativeMatrixBilinear A G (fun i => derivCoordCLM i w)) →
      ∀ M : ℝ, 0 ≤ M → (∀ i,∀ᵐ x ∂domainMeasure n V, ‖G i x‖ ≤ M) →
      (∀ᵐ x ∂domainMeasure n V, -1 ≤ wkpBaseCoordinateCLM u x) →
      ∀ (O : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet O →
      ∀ (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ V),
      (∀ x ∈ O, η.toFun x=1) →
      (domainMeasure n V).real (O ∩ {x | wkpBaseCoordinateCLM u x < ν}) ≤
        ((C^2*nativeMetricNegativeStripCutoffBudget (V := V) α Λ M μ η/α)/(μ-ν)^2)^(q.toReal/2)*
          ((domainMeasure n V).real {x | wkpBaseCoordinateCLM u x < μ})^(q.toReal/2) := by
  obtain ⟨C,hC,hSob⟩ := exists_uniform_metric_negative_strip_sobolev_measure_bound hWb hq2 hq
  refine ⟨C,hC,?_⟩
  intro V hV hVW u θ ν μ hθν hνμ hμ A D α hD hs hApos Λ hΛ hA hmatch G hu M hM hf hlower O hO η hη hone
  obtain ⟨hmem,hSq⟩ := hSob V hVW u θ ν μ hθν hνμ.le hμ A D α hD hs hApos Λ hΛ hA hmatch G hu
    M hM hf hlower η hη
  have hHeight := native_negative_strip_measure_height_bound hq2 hqtop u ν μ hνμ O hO η hη hone hmem
  let a := (domainMeasure n V).real (O ∩ {x | wkpBaseCoordinateCLM u x < ν})
  let e := (domainMeasure n V).real {x | wkpBaseCoordinateCLM u x < μ}
  let B := C^2*nativeMetricNegativeStripCutoffBudget (V := V) α Λ M μ η/α
  have hB : 0 ≤ B := div_nonneg (mul_nonneg (sq_nonneg _)
    (nativeMetricNegativeStripCutoffBudget_nonneg hD.1.le hΛ hM hμ η)) hD.1.le
  have hMul := (mul_le_mul_of_nonneg_left hHeight hD.1.le).trans hSq
  have hBound : (μ-ν)^2*a^(2/q.toReal) ≤ B*e := by
    calc
      _ ≤ C^2*nativeMetricNegativeStripCutoffBudget (V := V) α Λ M μ η*e/α :=
        (le_div_iff₀ hD.1).mpr (by
          calc
            (μ-ν)^2*a^(2/q.toReal)*α = α*((μ-ν)^2*a^(2/q.toReal)) := mul_comm _ _
            _ ≤ C^2*nativeMetricNegativeStripCutoffBudget (V := V) α Λ M μ η*e := hMul)
      _ = B*e := by dsimp only [B]; ring
  have hq0 : q ≠ 0 := ne_of_gt ((by norm_num : (0 : ENNReal) < 2).trans_le hq2)
  exact superlinear_measure_bound_of_height_rpow measureReal_nonneg measureReal_nonneg hB
    (sub_pos.mpr hνμ) (ENNReal.toReal_pos hq0 hqtop) hBound


end WeightedCalderon.CriticalRegularity
