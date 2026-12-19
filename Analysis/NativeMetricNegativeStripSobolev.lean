module

public import NativeMetricNegativeStripEnergy
public import NativeEnergySobolev

/-!
# Actual negative-strip Sobolev gain with its true bad-set measure

The genuine negative squared-cutoff weak test and positive-strip energy
produce the actual higher-Lq class of the cutoff doubly truncated state.
The outside Sobolev constant precedes every subdomain in a fixed bounded
set. The displayed coefficient retains the actual bounded matrix divergence load.
No global positive lower eigenvalue of the original field, tail bound,
Sobolev estimate or negative-strip equation is supplied.
Matrix-load adaptation of the attributed scalar source: Codex AI; reuse the genuine zero-boundary
Sobolev construction and exact native cutoff gradient product estimate.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

theorem exists_uniform_metric_negative_strip_sobolev_measure_bound {n : ℕ} [Fact (0 < n)]
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWb : Bornology.IsBounded W)
    {q : ENNReal} (hq2 : 2 ≤ q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Set (EuclideanSpace ℝ (Fin n))) [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V],
      V ⊆ W → ∀ (u : WkpSpaceOn n 1 2 V) (θ ν μ : ℝ), θ < ν → ν ≤ μ → -1 ≤ μ →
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
      ∀ (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ V),
      let v := cutoffH1ToH10 hV.isOpen η hη (nativeNegativeStrip u ν μ)
      MemLp (baseRepresentative (v : WkpSpaceOn n 1 2 V)) q (domainMeasure n V) ∧
      α*(eLpNorm (baseRepresentative (v : WkpSpaceOn n 1 2 V)) q (domainMeasure n V)).toReal^2 ≤
        C^2*((8*Λ*(∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖)^2+
          2*α*∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖^2)*(μ+1)^2+
          2*Λ*(n : ℝ)^2*‖testFunctionLpTop (Ω := V) η‖^2*M^2)*
            (domainMeasure n V).real {x | wkpBaseCoordinateCLM u x < μ} := by
  obtain ⟨C,hC,hSob⟩ := exists_uniform_eLpNorm_le_gradient_on_subdomains
    hWb (Nat.cast_pos.mpr (Fact.out : 0 < n)) hq2 hq
  refine ⟨C,hC,?_⟩
  intro V hV hVW u θ ν μ hθν hνμ hμ A D α hD hs hApos Λ hΛ hA hmatch G hu M hM hf hlower η hη
  have hα : 0 < α := hD.1
  let S := nativeNegativeStrip u ν μ
  let v := cutoffH1ToH10 hV.isOpen η hη S
  let e := (domainMeasure n V).real {x | wkpBaseCoordinateCLM u x < μ}
  obtain ⟨hmem,hSobv⟩ := hSob V hV.isOpen hVW v
  have hnorm : (eLpNorm (baseRepresentative (v : WkpSpaceOn n 1 2 V)) q (domainMeasure n V)).toReal ≤
      C*‖wkpGradientCLM (v : WkpSpaceOn n 1 2 V)‖ := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hSobv
    rw [ENNReal.toReal_ofReal (mul_nonneg hC.le (norm_nonneg _))] at hh
    exact hh
  have hEnergy := actual_metric_negative_strip_gradient_energy u θ ν μ hθν hνμ hμ A D hD
    hs hApos Λ hΛ hA hmatch G hu M hM hf hlower η hη
  have hBase := (pow_le_pow_left₀ (norm_nonneg _) (nativeNegativeStrip_norm_le_lower_tail u ν μ hνμ) 2).trans
    (native_lower_tail_norm_of_lower_bound u μ hμ hlower).2
  have hCut := native_norm_gradient_cutoff_sq_le η hη S
  have hCutα := mul_le_mul_of_nonneg_left hCut hD.1.le
  have hBaseScaled := mul_le_mul_of_nonneg_left hBase
    (by positivity : 0 ≤ 2*α*(∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖^2))
  have hGrad : α*‖wkpGradientCLM (v : WkpSpaceOn n 1 2 V)‖^2 ≤
      ((8*Λ*(∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖)^2+
        2*α*∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖^2)*(μ+1)^2+
        2*Λ*(n : ℝ)^2*‖testFunctionLpTop (Ω := V) η‖^2*M^2)*e := by
    nlinarith only [hCutα,hEnergy,hBaseScaled]
  refine ⟨hmem,?_⟩
  have hSq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hnorm 2) hD.1.le
  have hFinal := mul_le_mul_of_nonneg_left hGrad (sq_nonneg C)
  nlinarith only [hSq,hFinal]


end WeightedCalderon.CriticalRegularity
