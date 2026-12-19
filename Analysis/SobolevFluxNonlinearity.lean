module

public import SobolevFluxDivergence
public import UniformSobolevFlux

/-!
# The actual global Sobolev nonlinear correction operator

A first jet is pushed through the true matrix coefficients, the proved
relative-flux extension is evaluated, and the outer matrix, scalar weight
and normalized shifted divergence are applied. All operations act on the
actual Sobolev graphs.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n k : ℕ} [NeZero n]

def scalarFamilyMultiplierCLM (w : WholeTop n k) :
    (Fin n → WholeHk n k) →L[ℝ] (Fin n → WholeHk n k) :=
  ContinuousLinearMap.pi (fun i => (wkMultiplication k w).comp (ContinuousLinearMap.proj i))

theorem norm_scalarFamilyMultiplierCLM_apply_le
    (w : WholeTop n k) (D : ℝ) (hD : 0 ≤ D) (hw : ‖w‖ ≤ D)
    (V : Fin n → WholeHk n k) :
    ‖scalarFamilyMultiplierCLM w V‖ ≤ (wkTopMultiplierNormBound n k * D) * ‖V‖ := by
  have hc := mul_nonneg (wkTopMultiplierNormBound_nonneg n k) hD
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg V))).mpr
  intro i
  change ‖wkMultiplication k w (V i)‖ ≤ _
  exact ((wkMultiplication k w).le_of_opNorm_le
    (norm_wkMultiplication_coefficient_le D hD w hw) _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm V i) hc)

def transformedJetCLM (axis : Fin n) (J : Fin n → Fin n → WholeTop n (k + 1)) :
    WholeHk n (k + 2) →L[ℝ] (Fin n → WholeHk n (k + 1)) :=
  (matrixSobolevCLM (fun i j => J j i)).comp (relativeJetCLM axis)

theorem transformedJetCLM_norm_le (axis : Fin n)
    (J : Fin n → Fin n → WholeTop n (k + 1))
    (D : ℝ) (hD : 0 ≤ D) (hJ : ∀ i j, ‖J i j‖ ≤ D)
    (U : WholeHk n (k + 2)) :
    ‖transformedJetCLM axis J U‖ ≤
      (2 * (n : ℝ) * (wkTopMultiplierNormBound n (k + 1) * D)) * ‖U‖ := by
  exact ((norm_matrixSobolevCLM_apply_le (fun i j => J j i) D hD
    (fun i j => hJ j i) (relativeJetCLM axis U)).trans
      (mul_le_mul_of_nonneg_left (norm_relativeJetCLM_apply_le axis U)
        (mul_nonneg (Nat.cast_nonneg n)
          (mul_nonneg (wkTopMultiplierNormBound_nonneg n (k + 1)) hD)))).trans_eq (by ring)

theorem sobolevFluxRemainderComponent_zero
    (hk : (n : ℝ) < 2 * (k : ℝ)) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0) (r : ℝ)
    (q : Fin n → WholeTop n k) (g a : WholeTop n k) (i : Fin n) :
    sobolevFluxRemainderComponent hk f hf hf0 r q g a 0 i = 0 := by
  simp [sobolevFluxRemainderComponent, relativeFluxRemainderModel,
    quadraticIncrement, reactionRemainder, scalarSobolevReaction_zero]

def fullSobolevNonlinearity
    (hk : (n : ℝ) < 2 * ((k + 1 : ℕ) : ℝ))
    (p : ℝ) (axis : Fin n) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0)
    (J : Fin n → Fin n → WholeTop n (k + 1))
    (q : Fin n → WholeTop n (k + 1)) (g a w : WholeTop n (k + 1))
    (b : WholeTop n k) (U : WholeHk n (k + 2)) : WholeHk n k :=
  let Z := transformedJetCLM axis J U
  let R : Fin n → WholeHk n (k + 1) := fun i =>
    sobolevFluxRemainderComponent hk f hf hf0 ((p - 2) / 2) q g a Z i
  normalizedSobolevDivergenceCLM p axis b
    (scalarFamilyMultiplierCLM w (matrixSobolevCLM J R))

theorem fullSobolevNonlinearity_zero
    (hk : (n : ℝ) < 2 * ((k + 1 : ℕ) : ℝ))
    (p : ℝ) (axis : Fin n) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0)
    (J : Fin n → Fin n → WholeTop n (k + 1))
    (q : Fin n → WholeTop n (k + 1)) (g a w : WholeTop n (k + 1))
    (b : WholeTop n k) :
    fullSobolevNonlinearity hk p axis f hf hf0 J q g a w b 0 = 0 := by
  simp only [fullSobolevNonlinearity, map_zero, sobolevFluxRemainderComponent_zero]
  change normalizedSobolevDivergenceCLM p axis b
    (scalarFamilyMultiplierCLM w (matrixSobolevCLM J
      (0 : Fin n → WholeHk n (k + 1)))) = 0
  simp only [map_zero]


end

end WeightedCalderon.Nonlinear
