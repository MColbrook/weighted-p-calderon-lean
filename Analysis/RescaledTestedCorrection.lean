module

public import SobolevPairingRescale

/-!
# A genuine rescaled fixed point satisfies the literal physical test equation

The rescaled inverse preserves the base class of its actual physical L2
realization. Its actual adjoint-tested equation therefore gives the exact
physical correction equation, with baseline sign minus and the precise
h^n nonlinear pairing factor. No classical representative is needed here.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open WeightedCalderon.Semiclassical
open scoped ENNReal Sobolev ContDiff Distributions

variable {n k : ℕ} [NeZero n] {Ω : TopologicalSpace.Opens (Space n)}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
theorem tested_equation_of_rescaled_fixed_point (h : ℝ) (hh : 0 < h)
    (T : WholeHk n k →L[ℝ] DerivLp n 2 Set.univ)
    (R : WholeHk n k →L[ℝ] WholeHk n (k + 2))
    (hR : ∀ F : WholeHk n k,
      wkpBaseCoordinateCLM
        (dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') (R F)) =
        T (dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') F))
    (Pstar : Module.End ℝ (SmoothTest Ω))
    (hT : ∀ F : WholeHk n k, ∀ φ : SmoothTest Ω,
      functionPairing (T F : Space n → ℝ) (Pstar φ) = functionPairing (baseRepresentative F) φ)
    (F : WholeHk n k) (f : Space n → ℝ)
    (hF : ∀ᵐ x ∂volume, x ∈ Ω → baseRepresentative F x = f x)
    (N : WholeHk n (k + 2) → WholeHk n k) (U : WholeHk n (k + 2))
    (hfix : U = -R (dilationWkpCLM (by norm_num) h hh.ne' F + N U)) :
    ∀ φ : SmoothTest Ω,
      functionPairing (amplitudeRescale h (baseRepresentative U)) (Pstar φ) =
        -functionPairing f φ - h ^ n * functionPairing (baseRepresentative (N U)) (fluxRescaledTest h hh.ne' φ) := by
  let G := F + dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') (N U)
  have hfix' : U = R (-(dilationWkpCLM (by norm_num) h hh.ne' F + N U)) := by
    rw [map_neg]
    exact hfix
  have hbase : wkpBaseCoordinateCLM
      (dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') U) = T (-G) := by
    rw [hfix', hR, map_neg, map_add,
      dilationWkpCLM_inv_dilationWkpCLM (by norm_num : (2 : ENNReal) ≠ (⊤ : ENNReal)) h hh.ne' F]
  intro φ
  have hforcing : functionPairing (baseRepresentative F) φ = functionPairing f φ := by
    apply integral_congr_ae
    filter_upwards [hF] with x hx
    change baseRepresentative F x * φ x = f x * φ x
    by_cases hΩ : x ∈ Ω
    · rw [hx hΩ]
    · have hφ : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hΩ (φ.tsupport_subset hs))
      simp only [hφ, mul_zero]
  have hleft : functionPairing (amplitudeRescale h (baseRepresentative U)) (Pstar φ) =
      functionPairing (T (-G) : Space n → ℝ) (Pstar φ) := by
    apply integral_congr_ae
    filter_upwards [base_inverseDilation_ae h hh.ne' U] with x hx
    change amplitudeRescale h (baseRepresentative U) x * Pstar φ x = T (-G) x * Pstar φ x
    rw [← hx]
    change wkpBaseCoordinateCLM
      (dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') U) x * Pstar φ x = _
    rw [hbase]
  rw [hleft, hT]
  have hneg : functionPairing (baseRepresentative (-G)) φ = -functionPairing (baseRepresentative G) φ := by
    simpa only [neg_one_smul, neg_one_mul] using wholeHk_functionPairing_smul (-1 : ℝ) G φ
  rw [hneg]
  change -functionPairing (baseRepresentative
    (F + dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') (N U))) φ = _
  rw [wholeHk_functionPairing_add, hforcing, functionPairing_inverseDilation h hh (N U) φ]
  ring


end WeightedCalderon.Nonlinear
