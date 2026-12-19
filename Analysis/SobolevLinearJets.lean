module

public import SobolevFluxRepresentatives
public import SobolevClassicalRepresentative

/-!
# Actual first jets and coefficient matrices on Sobolev graphs

The relative first jet is the weak derivative plus the distinguished
zeroth-order component. Its operator norm is at most two. A genuine
W^{k,infinity} matrix acts through the proved Sobolev multiplier,
with a uniform norm bound derived from its coefficient norm budget.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n k : ℕ} [NeZero n]

def relativeJetCLM (a : Fin n) :
    WholeHk n (k + 1) →L[ℝ] (Fin n → WholeHk n k) :=
  ContinuousLinearMap.pi (fun i => partialDerivCLM i +
    if i = a then lowerOrderCLM (Nat.le_succ k) else 0)

theorem relativeJetCLM_apply (a i : Fin n) (U : WholeHk n (k + 1)) :
    relativeJetCLM a U i = partialDerivCLM i U +
      if i = a then lowerOrderCLM (Nat.le_succ k) U else 0 := by
  by_cases h : i = a <;> simp [relativeJetCLM, h]

theorem norm_relativeJetCLM_apply_le (a : Fin n) (U : WholeHk n (k + 1)) :
    ‖relativeJetCLM a U‖ ≤ 2 * ‖U‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [relativeJetCLM_apply]
  by_cases h : i = a
  · rw [if_pos h]
    exact (norm_add_le _ _).trans ((add_le_add (norm_partialDeriv_le i U)
      (norm_lowerOrderCLM_apply_le (Nat.le_succ k) U)).trans_eq (by ring))
  · rw [if_neg h, add_zero]
    exact (norm_partialDeriv_le i U).trans (by nlinarith [norm_nonneg U])

theorem relativeJetCLM_ae (a : Fin n) (U : WholeHk n (k + 1))
    (f : ℝ^n → ℝ) (hf : ContDiff ℝ 1 f)
    (hrep : f =ᵐ[volume] baseRepresentative U) :
    ∀ᵐ x ∂volume, ∀ i : Fin n,
      baseRepresentative (relativeJetCLM a U i) x =
        PDE.partialDeriv i f x + if i = a then f x else 0 := by
  apply ae_all_iff.mpr
  intro i
  have hd := partialDeriv_ae_base_partialCLM U f hf hrep i
  by_cases h : i = a
  · simp only [relativeJetCLM_apply, if_pos h]
    have ha := baseRepresentative_add_ae (partialDerivCLM i U)
      (lowerOrderCLM (Nat.le_succ k) U)
    simp only [domainMeasure, Measure.restrict_univ] at ha
    filter_upwards [ha, hd, hrep] with x ha hd hr
    rw [ha, ← hd, baseRepresentative_lowerOrderCLM, ← hr]
  · simpa only [relativeJetCLM_apply, if_neg h, add_zero] using! hd.symm

def matrixSobolevCLM (A : Fin n → Fin n → WholeTop n k) :
    (Fin n → WholeHk n k) →L[ℝ] (Fin n → WholeHk n k) :=
  ContinuousLinearMap.pi (fun i => sobolevVectorCross (A i))

theorem matrixSobolevCLM_apply (A : Fin n → Fin n → WholeTop n k)
    (U : Fin n → WholeHk n k) (i : Fin n) :
    matrixSobolevCLM A U i = sobolevVectorCross (A i) U := rfl

theorem norm_matrixSobolevCLM_apply_le
    (A : Fin n → Fin n → WholeTop n k) (D : ℝ) (hD : 0 ≤ D)
    (hA : ∀ i j, ‖A i j‖ ≤ D) (U : Fin n → WholeHk n k) :
    ‖matrixSobolevCLM A U‖ ≤
      ((n : ℝ) * (wkTopMultiplierNormBound n k * D)) * ‖U‖ := by
  have hC : 0 ≤ wkTopMultiplierNormBound n k * D :=
    mul_nonneg (wkTopMultiplierNormBound_nonneg n k) hD
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [matrixSobolevCLM_apply]
  have hi := norm_sobolevVectorCross_le (A i) _ hC
    (fun j => norm_wkMultiplication_coefficient_le D hD (A i j) (hA i j))
  exact (sobolevVectorCross (A i)).le_of_opNorm_le hi U

theorem matrixSobolevCLM_ae (A : Fin n → Fin n → WholeTop n k)
    (U : Fin n → WholeHk n k) :
    ∀ᵐ x ∂volume, ∀ i : Fin n,
      baseRepresentative (matrixSobolevCLM A U i) x =
        ∑ j : Fin n, baseRepresentative (A i j) x * baseRepresentative (U j) x :=
  ae_all_iff.mpr (fun i => sobolevVectorCross_ae (A i) U)


end

end WeightedCalderon.Nonlinear
