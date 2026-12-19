module

public import ScaledCaccioppoli

/-!
# Uniform h-scaled actual interior H1 norm

This combines the genuine cutoff-gradient energy estimate with restriction
of actual Sobolev graphs. The displayed caps have semiclassical sizes h²K
and hB. No regularity or estimate is assumed in place of its proof.
Author: Codex AI; restriction argument adapted
from PDEAtlas Team, Apache-2.0, Interior/DivergenceForm/Energy.lean.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev Distributions
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

theorem scaled_interior_h1_estimate
    (hΩ : IsOpen Ω) (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (a : Fin n → Fin n → DerivLp n ∞ Ω) (b : Fin n → DerivLp n ∞ Ω) (c : DerivLp n ∞ Ω)
    (κ : ℝ) (hκ : 0 < κ) (ha : AEUniformlyElliptic a (h ^ 2 * κ))
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (hη : tsupport η.toFun ⊆ Ω)
    (V : Set (EuclideanSpace ℝ (Fin n))) (hV : MeasurableSet V) (hsub : V ⊆ Ω)
    (hηone : ∀ x ∈ V, η.toFun x = 1)
    (K B C Q P : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hP : 0 ≤ P)
    (hAK : ∀ i j, ‖a i j‖ ≤ h ^ 2 * K) (hBB : ∀ i, ‖b i‖ ≤ h * B) (hCC : ‖c‖ ≤ C)
    (hQQ : ‖testFunctionLpTop (n := n) (Ω := Ω) η‖ ≤ Q)
    (hPP : ∀ i, ‖partialTestFunctionLpTop (n := n) (Ω := Ω) η i‖ ≤ P)
    (f : DerivLp n 2 Ω) (u : H¹(Ω)) (hu : IsInteriorWeakFullDivergenceSolution a b c f u) :
    h * ‖restrictCLM hV hsub u‖ ≤
      (1 + n * caccioppoliBudget n K B C Q P κ) * (‖f‖ + ‖wkpBaseCoordinateCLM u‖) := by
  let C₁ := caccioppoliBudget n K B C Q P κ
  let R : ℝ := ‖f‖ + ‖wkpBaseCoordinateCLM u‖
  have hR : 0 ≤ R := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hbound := scaled_cutoff_gradient_estimate hΩ h hh hh1 a b c κ hκ ha η hη
    K B C Q P hK hB hC hQ hP hAK hBB hCC hQQ hPP f u hu
  have heq (i : Fin n) :
      restrictDerivLp hsub
          (testFunctionLpTop (Ω := Ω) η • wkpCoordinateCLM (singleDerivIndex n i) u) =
        restrictDerivLp hsub (wkpCoordinateCLM (singleDerivIndex n i) u) := by
    apply Lp.ext
    filter_upwards [restrictDerivLp_apply_ae hsub
      (testFunctionLpTop (Ω := Ω) η • wkpCoordinateCLM (singleDerivIndex n i) u),
      restrictDerivLp_apply_ae hsub (wkpCoordinateCLM (singleDerivIndex n i) u),
      ae_mono (domainMeasure_le hsub) (Lp.coeFn_lpSMul
        (r := (2 : ℝ≥0∞)) (testFunctionLpTop (Ω := Ω) η)
        (wkpCoordinateCLM (singleDerivIndex n i) u)),
      ae_mono (domainMeasure_le hsub) (testFunctionLpTop_apply_ae (Ω := Ω) η),
      ae_restrict_mem hV] with x hx hy hz hq hxV
    rw [hx, hy, hz, Pi.smul_apply', hq, hηone x hxV, one_smul]
  have hderiv (i : Fin n) :
      h * ‖restrictDerivLp hsub (wkpCoordinateCLM (singleDerivIndex n i) u)‖ ≤ C₁ * R := by
    rw [← heq i]
    exact (mul_le_mul_of_nonneg_left (norm_restrictDerivLp_le hsub _) hh.le).trans (hbound i)
  have hbase : h * ‖restrictDerivLp hsub (wkpBaseCoordinateCLM u)‖ ≤ R := by
    calc
      _ ≤ ‖restrictDerivLp hsub (wkpBaseCoordinateCLM u)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hh1
      _ ≤ ‖wkpBaseCoordinateCLM u‖ := norm_restrictDerivLp_le hsub _
      _ ≤ R := le_add_of_nonneg_left (norm_nonneg f)
  have hnorm : ‖restrictCLM hV hsub u‖ ≤
      ‖restrictDerivLp hsub (wkpBaseCoordinateCLM u)‖ +
        ∑ i, ‖restrictDerivLp hsub (wkpCoordinateCLM (singleDerivIndex n i) u)‖ := by
    change ‖(restrictCLM hV hsub u : WkpAmbientOn n 1 2 V)‖ ≤ _
    rw [restrictCLM_apply_coe]
    have hn := ambient_norm_le_base_add_sum_deriv
      (restrictCLM hV hsub u : WkpAmbientOn n 1 2 V)
    simpa only [restrictCLM_apply_coe, restrictAmbient_apply,
      wkpBaseCoordinateCLM_apply, wkpCoordinateCLM_apply] using hn
  calc
    _ ≤ h * (‖restrictDerivLp hsub (wkpBaseCoordinateCLM u)‖ +
        ∑ i, ‖restrictDerivLp hsub (wkpCoordinateCLM (singleDerivIndex n i) u)‖) :=
      mul_le_mul_of_nonneg_left hnorm hh.le
    _ = h * ‖restrictDerivLp hsub (wkpBaseCoordinateCLM u)‖ +
        ∑ i, h * ‖restrictDerivLp hsub (wkpCoordinateCLM (singleDerivIndex n i) u)‖ := by
      rw [mul_add, Finset.mul_sum]
    _ ≤ R + ∑ _i : Fin n, C₁ * R := add_le_add hbase (Finset.sum_le_sum fun i _ ↦ hderiv i)
    _ = (1 + n * C₁) * R := by simp; ring

end WeightedCalderon.Friedrichs
