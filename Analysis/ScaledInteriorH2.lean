module

public import ScaledLocalization
public import ScaledEllipticity
public import TestJetAlgebra

/-!
# Uniform actual interior H2 estimate for the full scaled weak equation

This constructs the H2 representative from a genuine H1 weak solution,
with an L2 remainder only. The H1 budget, normalized principal forcing,
cutoff forcing and H2 budget are all proved by the imported actual energy
and weak derivative theorems. The displayed common coefficient caps and
fixed cutoffs determine a constant independent of h.
Author: Codex AI; analytic foundations and cutoff
proof reuse attributed to PDEAtlas Team and Mathlib, Apache-2.0.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev Distributions
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω N : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

def scaledInteriorH2Constant (hN : IsOpen N)
    (ρ : NativeTest n) (hρN : tsupport ρ.toFun ⊆ N)
    (K L B C Q₁ P₁ Q₂ P₂ D alpha : ℝ) : ℝ :=
  let C₁ := 1 + n * caccioppoliBudget n K B C Q₁ P₁ alpha
  uniformH2FullConstant n K L Q₂ P₂ alpha *
    (‖testFunctionLpTop (n := n) (Ω := N) ρ‖ * (1 + n * B * C₁ + C) +
      cutoffForcingConstant hN ρ * D * C₁ + ‖cutoffH1ToH10 hN ρ hρN‖ * C₁)

theorem exists_interior_h2_full_scaled_L2_estimate
    (hΩ : IsOpen Ω) (hN : IsOpen N) (hNΩ : N ⊆ Ω)
    (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (A : Fin n → Fin n → W^{1,∞}(ℝ^n))
    (a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (Lip : Fin n → Fin n → NNReal) (ha : ∀ i j, LipschitzWith (Lip i j) (a i j))
    (hrep : ∀ i j, (wkpBaseCoordinateCLM (A i j) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] a i j)
    {alpha : ℝ} (halpha : 0 < alpha)
    (hEll : AEUniformlyElliptic (fun i j ↦ wkpBaseCoordinateCLM (A i j)) alpha)
    (b : Fin n → DerivLp n ∞ Ω) (c : DerivLp n ∞ Ω)
    (f : DerivLp n 2 Ω) (u : H¹(Ω))
    (hu : IsInteriorWeakFullDivergenceSolution
      (fun i j ↦ h ^ 2 • restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM (A i j))) b c f u)
    (χ : NativeTest n) (hχΩ : tsupport χ.toFun ⊆ Ω) (hχone : ∀ x ∈ N, χ.toFun x = 1)
    (ρ : NativeTest n) (hρN : tsupport ρ.toFun ⊆ N)
    (η : NativeTest n) (hηN : tsupport η.toFun ⊆ N)
    (V : Set (EuclideanSpace ℝ (Fin n))) (hV : MeasurableSet V) (hVN : V ⊆ N)
    (hρone : ∀ x ∈ V, ρ.toFun x = 1) (hηone : ∀ x ∈ V, η.toFun x = 1)
    (K L B C Q₁ P₁ Q₂ P₂ D : ℝ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hQ₁ : 0 ≤ Q₁) (hP₁ : 0 ≤ P₁) (hQ₂ : 0 ≤ Q₂) (hP₂ : 0 ≤ P₂) (hD : 0 ≤ D)
    (hAK : ∀ i j, ‖wkpBaseCoordinateCLM (A i j)‖ ≤ K)
    (hLip : ∀ i j, (Lip i j : ℝ) ≤ L / h) (hAD : ∀ i j, ‖A i j‖ ≤ D / h)
    (hb : ∀ i, ‖b i‖ ≤ h * B) (hc : ‖c‖ ≤ C)
    (hχQ : ‖testFunctionLpTop (n := n) (Ω := Ω) χ‖ ≤ Q₁)
    (hdχP : ∀ i, ‖partialTestFunctionLpTop (n := n) (Ω := Ω) χ i‖ ≤ P₁)
    (hηQ : ‖testFunctionLpTop (n := n) (Ω := univ) η‖ ≤ Q₂)
    (hdηP : ∀ i, ‖partialTestFunctionLpTop (n := n) (Ω := univ) η i‖ ≤ P₂) :
    ∃ W : WkpSpaceOn n 2 2 V,
      baseRepresentative W =ᵐ[domainMeasure n V] baseRepresentative u ∧
      h ^ 2 * ‖W‖ ≤ scaledInteriorH2Constant hN ρ hρN K L B C Q₁ P₁ Q₂ P₂ D alpha *
        (‖f‖ + ‖wkpBaseCoordinateCLM u‖) := by
  let R := ‖f‖ + ‖wkpBaseCoordinateCLM u‖
  let C₁ := 1 + n * caccioppoliBudget n K B C Q₁ P₁ alpha
  have hR : 0 ≤ R := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁, caccioppoliBudget]; positivity
  have hEllΩ : AEUniformlyElliptic
      (fun i j ↦ restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM (A i j))) alpha := by
    refine ⟨halpha, ?_⟩
    filter_upwards [ae_mono (domainMeasure_le (subset_univ Ω)) hEll.2,
      ae_all_iff.2 (fun i : Fin n ↦ ae_all_iff.2 (fun j : Fin n ↦
        restrictDerivLp_apply_ae (subset_univ Ω) (wkpBaseCoordinateCLM (A i j))))] with x hx hcoeff
    intro ξ
    simpa only [hcoeff] using hx ξ
  have hphys := aeUniformlyElliptic_pos_smul
    (fun i j ↦ restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM (A i j)))
    hEllΩ (pow_pos hh 2)
  have hphysK (i j : Fin n) :
      ‖h ^ 2 • restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM (A i j))‖ ≤ h ^ 2 * K := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
    exact mul_le_mul_of_nonneg_left
      ((norm_restrictDerivLp_le (subset_univ Ω) _).trans (hAK i j)) (sq_nonneg h)
  have hH1 := scaled_interior_h1_estimate hΩ h hh hh1 _ b c alpha halpha hphys χ hχΩ
    N hN.measurableSet hNΩ hχone K B C Q₁ P₁ hK hB hC hQ₁ hP₁ hphysK hb hc hχQ hdχP f u hu
  let uN := restrictCLM hN.measurableSet hNΩ u
  let fN := restrictDerivLp hNΩ f
  let bN := fun i ↦ restrictDerivLp hNΩ (b i)
  let cN := restrictDerivLp hNΩ c
  have hcomp (q : DerivLp n ∞ univ) :
      restrictDerivLp hNΩ (restrictDerivLp (subset_univ Ω) q) = restrictDerivLp (subset_univ N) q := by
    exact DFunLike.congr_fun (restrictDerivLp_comp hNΩ (subset_univ Ω)) q
  have huN : IsInteriorWeakFullDivergenceSolution
      (fun i j ↦ h ^ 2 • restrictDerivLp (subset_univ N) (wkpBaseCoordinateCLM (A i j))) bN cN fN uN := by
    simpa only [map_smul, hcomp] using hu.restrict hN hNΩ
  have hbN (i : Fin n) : ‖bN i‖ ≤ h * B := (norm_restrictDerivLp_le hNΩ _).trans (hb i)
  have hcN : ‖cN‖ ≤ C := (norm_restrictDerivLp_le hNΩ _).trans hc
  have hfN : ‖fN‖ ≤ R := (norm_restrictDerivLp_le hNΩ _).trans (le_add_of_nonneg_right (norm_nonneg _))
  have huN0 : ‖wkpBaseCoordinateCLM uN‖ ≤ R := by
    rw [wkpBaseCoordinateCLM_restrictCLM]
    exact (norm_restrictDerivLp_le hNΩ _).trans (le_add_of_nonneg_left (norm_nonneg _))
  have huNBudget : h * ‖uN‖ ≤ C₁ * R := hH1
  let F₁ := (1 + n * B * C₁ + C) * R
  let M₁ := C₁ * R
  have hF₁ : 0 ≤ F₁ := by dsimp [F₁]; positivity
  have hM₁ : 0 ≤ M₁ := mul_nonneg hC₁ hR
  let g := normalizedPrincipalForcing h bN cN fN uN
  have hg := normalized_principal_equation h hh.ne' _ bN cN fN uN huN
  have hgNorm : ‖g‖ ≤ F₁ / h ^ 2 := by
    have hbnd := norm_normalizedPrincipalForcing_le h hh bN cN fN uN
      B C R M₁ R hB hC hR hM₁ hR hbN hcN hfN huNBudget huN0
    have heq : R + n * B * M₁ + C * R = F₁ := by dsimp [M₁, F₁]; ring
    simpa only [heq] using hbnd
  obtain ⟨W, hW, hnorm⟩ := exists_interior_h2_scaled_localized hN h hh hh1 A a Lip ha hrep
    halpha hEll g uN hg ρ hρN η hηN V hV hηone K L Q₂ P₂ D hK hL hQ₂ hP₂ hD
    hAK hLip hAD hηQ hdηP F₁ M₁ hF₁ hM₁ hgNorm huNBudget
  have huNAE : baseRepresentative uN =ᵐ[domainMeasure n V] baseRepresentative u := by
    exact ae_mono (domainMeasure_le hVN)
      (restrictCLM_apply_ae hN.measurableSet hNΩ u (baseIndex n 1))
  refine ⟨W, hW.trans ((zeroExtend_cutoff_base_ae_on hN uN ρ hρN V hV hVN hρone).trans huNAE), ?_⟩
  exact hnorm.trans_eq (by dsimp [scaledInteriorH2Constant, F₁, M₁, C₁, R]; ring)

end WeightedCalderon.Friedrichs
