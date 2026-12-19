module

public import UniformH2Norm
public import ScaledH2Budget

/-!
# Actual scaled H2 norm estimate with coefficient derivatives of size 1/h

The weak state, principal equation and H2 representative are the genuine
Sobolev/Lp objects. The exact proved energy polynomial retains its forcing
coefficient when the Lipschitz cap is L/h. The inputs ‖f‖≤F/h² and ‖u‖H1≤M/h
are explicit quantitative data that source localization and scaled energy
must discharge. This theorem does not presume a semiclassical solver or
higher regularity. Author: Codex AI.
Analytic foundations: PDEAtlas Team and Mathlib, Apache-2.0, immutable pins.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev Distributions
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
theorem exists_zeroTrace_local_h2_scaled_norm
    (hΩopen : IsOpen Ω) (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (A : Fin n → Fin n → DerivLp n ∞ univ)
    (a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Fin n → Fin n → NNReal) (ha : ∀ i j, LipschitzWith (C i j) (a i j))
    (hrep : ∀ i j, (A i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] a i j)
    {alpha : ℝ} (halpha : 0 < alpha) (hA : AEUniformlyElliptic A alpha)
    (f : DerivLp n 2 Ω) (u : H¹₀(Ω))
    (hu : PDE.Analysis.Variational.IsWeakSolution
      (variableCoeffForm (n := n) (Ω := Ω)
        (multiplicationCoefficientOperator (n := n) (Ω := Ω)
          (fun i j ↦ restrictDerivLp (n := n) (p := ∞) (subset_univ Ω) (A i j))))
      (loadFunctional (n := n) (Ω := Ω) f) u)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (hηΩ : tsupport η.toFun ⊆ Ω)
    (V : Set (EuclideanSpace ℝ (Fin n))) (hV : MeasurableSet V) (hηone : ∀ x ∈ V, η.toFun x = 1)
    (K L Q P : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hQ : 0 ≤ Q) (hP : 0 ≤ P)
    (hAK : ∀ i j, ‖A i j‖ ≤ K) (hCL : ∀ i j, (C i j : ℝ) ≤ L / h)
    (hηQ : ‖testFunctionLpTop (n := n) (Ω := univ) η‖ ≤ Q)
    (hdηP : ∀ i, ‖partialTestFunctionLpTop (n := n) (Ω := univ) η i‖ ≤ P)
    (F M : ℝ) (hF : 0 ≤ F) (hM : 0 ≤ M) (hf : ‖f‖ ≤ F / h ^ 2) (huBound : ‖u‖ ≤ M / h) :
    ∃ W : WkpSpaceOn n 2 2 V,
      baseRepresentative W =ᵐ[domainMeasure n V]
        baseRepresentative (ZeroTrace.zeroExtendH10 hΩopen.measurableSet u) ∧
      (∀ i, ((W : WkpAmbientOn n 2 2 V) (firstDerivIndex n 2 (by norm_num) i) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
          (zeroExtendedGradient hΩopen.measurableSet u i : EuclideanSpace ℝ (Fin n) → ℝ)) ∧
      h ^ 2 * ‖W‖ ≤ uniformH2FullConstant n K L Q P alpha * (F + M) := by
  let gamma := uniformH2Absorption alpha Q
  have hgamma : 0 < gamma := by dsimp [gamma, uniformH2Absorption]; positivity
  have hLdiv : 0 ≤ L / h := div_nonneg hL hh.le
  obtain ⟨W, hb, hd, hn⟩ := exists_zeroTrace_local_h2_with_uniform_budgets hΩopen A a C ha hrep
    halpha hA f u hu η hηΩ V hV hηone K (L / h) Q P hK hLdiv hQ hP hAK hCL hηQ hdηP
  let C₁ := uniformH2NormConstant n K L Q P alpha gamma
  let S := F + M
  have hS : 0 ≤ S := add_nonneg hF hM
  have hC₁ : 0 < C₁ := uniformH2NormConstant_pos K L Q P alpha gamma
  have hmono := uniformH2Budget_mono_data (n := n) K (L / h) Q P ‖f‖ (F / h ^ 2) alpha gamma
    ‖u‖ (M / h) hK hLdiv hQ hP halpha hgamma (norm_nonneg _) (norm_nonneg _) hf huBound
  have hscaled : h ^ 4 * uniformH2Budget n K (L / h) Q P ‖f‖ alpha gamma ‖u‖ ≤
      uniformH2Budget n K L Q P F alpha gamma M :=
    (mul_le_mul_of_nonneg_left hmono (pow_nonneg hh.le 4)).trans
      (uniformH2Budget_scaled_le (n := n) h K L Q P F alpha gamma M hh hh1 hK hL hQ hP halpha hgamma hM)
  have hdiv : h ^ 4 * (uniformH2Budget n K (L / h) Q P ‖f‖ alpha gamma ‖u‖ / (alpha / 4)) ≤
      uniformH2Budget n K L Q P F alpha gamma M / (alpha / 4) := by
    simpa only [mul_div_assoc] using
      div_le_div_of_nonneg_right hscaled (show 0 ≤ alpha / 4 by positivity)
  have hb0 : 0 ≤ uniformH2Budget n K (L / h) Q P ‖f‖ alpha gamma ‖u‖ / (alpha / 4) := by
    unfold uniformH2Budget
    positivity
  have hc0 : 0 ≤ uniformH2Budget n K L Q P F alpha gamma M / (alpha / 4) := by
    unfold uniformH2Budget
    positivity
  have hsecond (d : DerivIndex n 2) (i k : Fin n) (hdk : d.toList = [i, k]) :
      h ^ 2 * ‖(W : WkpAmbientOn n 2 2 V) d‖ ≤ C₁ * S := by
    have hs := (sq_le_sq₀ (norm_nonneg ((W : WkpAmbientOn n 2 2 V) d))
      (Real.sqrt_nonneg _)).mpr (hn d i k hdk)
    rw [Real.sq_sqrt hb0] at hs
    have hsq : (h ^ 2 * ‖(W : WkpAmbientOn n 2 2 V) d‖) ^ 2 ≤
        uniformH2Budget n K L Q P F alpha gamma M / (alpha / 4) := by
      calc
        _ = h ^ 4 * ‖(W : WkpAmbientOn n 2 2 V) d‖ ^ 2 := by ring
        _ ≤ h ^ 4 * (uniformH2Budget n K (L / h) Q P ‖f‖ alpha gamma ‖u‖ / (alpha / 4)) :=
          mul_le_mul_of_nonneg_left hs (pow_nonneg hh.le 4)
        _ ≤ _ := hdiv
    have hroot : h ^ 2 * ‖(W : WkpAmbientOn n 2 2 V) d‖ ≤
        Real.sqrt (uniformH2Budget n K L Q P F alpha gamma M / (alpha / 4)) := by
      apply (sq_le_sq₀ (mul_nonneg (sq_nonneg h) (norm_nonneg _)) (Real.sqrt_nonneg _)).mp
      rwa [Real.sq_sqrt hc0]
    exact hroot.trans (sqrt_uniformH2Budget_le_linear (n := n) K L Q P F alpha gamma M
      hK hL hQ hP hF halpha hgamma hM)
  let U₀ := ZeroTrace.zeroExtendH10 hΩopen.measurableSet u
  have hbaseEq : (W : WkpAmbientOn n 2 2 V) (baseIndex n 2) =
      restrictDerivLp (subset_univ V) (wkpCoordinateCLM (baseIndex n 1) U₀) := by
    apply Lp.ext
    exact hb.trans (restrictDerivLp_apply_ae (subset_univ V)
      (wkpCoordinateCLM (baseIndex n 1) U₀)).symm
  have hbase : ‖(W : WkpAmbientOn n 2 2 V) (baseIndex n 2)‖ ≤ ‖u‖ := by
    rw [hbaseEq]
    exact (norm_restrictDerivLp_le (subset_univ V) _).trans
      ((wkpCoordinateCLM_norm_le (baseIndex n 1) U₀).trans_eq
        (ZeroTrace.norm_zeroExtendH10 hΩopen.measurableSet u))
  have hfirst (i : Fin n) :
      ‖(W : WkpAmbientOn n 2 2 V) (firstDerivIndex n 2 (by norm_num) i)‖ ≤ ‖u‖ := by
    have heq : (W : WkpAmbientOn n 2 2 V) (firstDerivIndex n 2 (by norm_num) i) =
        restrictDerivLp (subset_univ V) (wkpCoordinateCLM (singleDerivIndex n i) U₀) := by
      apply Lp.ext
      exact (hd i).trans (restrictDerivLp_apply_ae (subset_univ V)
        (wkpCoordinateCLM (singleDerivIndex n i) U₀)).symm
    rw [heq]
    exact (norm_restrictDerivLp_le (subset_univ V) _).trans
      ((wkpCoordinateCLM_norm_le (singleDerivIndex n i) U₀).trans_eq
        (ZeroTrace.norm_zeroExtendH10 hΩopen.measurableSet u))
  have hscaledU : h ^ 2 * ‖u‖ ≤ M := by
    calc
      _ ≤ h ^ 2 * (M / h) := mul_le_mul_of_nonneg_left huBound (sq_nonneg h)
      _ = h * M := by field_simp [hh.ne'] <;> ring
      _ ≤ M := by nlinarith [mul_le_mul_of_nonneg_right hh1 hM]
  have hlow : M ≤ (1 + C₁) * S := by
    have hMS : M ≤ S := le_add_of_nonneg_left hF
    exact hMS.trans (le_mul_of_one_le_left hS (by linarith))
  have hcoord (d : DerivIndex n 2) :
      h ^ 2 * ‖(W : WkpAmbientOn n 2 2 V) d‖ ≤ (1 + C₁) * S := by
    refine DerivIndex.inductionOnOrderTwo
      (fun d ↦ h ^ 2 * ‖(W : WkpAmbientOn n 2 2 V) d‖ ≤ (1 + C₁) * S) ?_ ?_ ?_ d
    · exact ((mul_le_mul_of_nonneg_left hbase (sq_nonneg h)).trans hscaledU).trans hlow
    · intro i
      exact ((mul_le_mul_of_nonneg_left (hfirst i) (sq_nonneg h)).trans hscaledU).trans hlow
    · intro d i k hdk
      exact (hsecond d i k hdk).trans (by change C₁ * S ≤ (1 + C₁) * S; nlinarith)
  refine ⟨W, hb, hd, ?_⟩
  calc
    h ^ 2 * ‖W‖ ≤ h ^ 2 * ∑ d, ‖(W : WkpAmbientOn n 2 2 V) d‖ :=
      mul_le_mul_of_nonneg_left (PiLp.norm_le_sum_norm (W : WkpAmbientOn n 2 2 V)) (sq_nonneg h)
    _ = ∑ d, h ^ 2 * ‖(W : WkpAmbientOn n 2 2 V) d‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ _d : DerivIndex n 2, (1 + C₁) * S := Finset.sum_le_sum (fun d _ ↦ hcoord d)
    _ = (Fintype.card (DerivIndex n 2) : ℝ) * ((1 + C₁) * S) := by simp
    _ ≤ uniformH2FullConstant n K L Q P alpha * (F + M) := by
      dsimp only [uniformH2FullConstant, C₁, S, gamma]
      nlinarith [add_nonneg hF hM]

end WeightedCalderon.Friedrichs
