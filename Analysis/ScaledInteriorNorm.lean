module

public import ScaledInteriorH2
public import ScaledGraphNorm

/-!
# Full actual semiclassical H2 interior norm estimate

The base row and h-scaled first rows are retained, and the proved h²H2
bound controls the second rows. The result is the actual sum of all scaled
Sobolev rows, with a displayed h-independent coefficient/cutoff constant.
Author: Codex AI; analytic foundations and native
weak derivative calculus reuse PDEAtlas Team and Mathlib, Apache-2.0.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev Distributions
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω N : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

def scaledInteriorFullNormConstant (hN : IsOpen N)
    (ρ : NativeTest n) (hρN : tsupport ρ.toFun ⊆ N)
    (K L B C Q₁ P₁ Q₂ P₂ D alpha : ℝ) : ℝ :=
  (Fintype.card (DerivIndex n 2) : ℝ) *
    (1 + (1 + n * caccioppoliBudget n K B C Q₁ P₁ alpha) +
      scaledInteriorH2Constant hN ρ hρN K L B C Q₁ P₁ Q₂ P₂ D alpha)
theorem exists_interior_full_scaled_h2_norm_estimate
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
    (V : Set (EuclideanSpace ℝ (Fin n))) (hV : IsOpen V) (hVN : V ⊆ N)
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
      scaledGraphSum h W ≤ scaledInteriorFullNormConstant hN ρ hρN K L B C Q₁ P₁ Q₂ P₂ D alpha *
        (‖f‖ + ‖wkpBaseCoordinateCLM u‖) := by
  obtain ⟨W, hW, hW2⟩ := exists_interior_h2_full_scaled_L2_estimate hΩ hN hNΩ h hh hh1
    A a Lip ha hrep halpha hEll b c f u hu χ hχΩ hχone ρ hρN η hηN
    V hV.measurableSet hVN hρone hηone K L B C Q₁ P₁ Q₂ P₂ D
    hK hL hB hC hQ₁ hP₁ hQ₂ hP₂ hD hAK hLip hAD hb hc hχQ hdχP hηQ hdηP
  let R := ‖f‖ + ‖wkpBaseCoordinateCLM u‖
  let C₁ := 1 + n * caccioppoliBudget n K B C Q₁ P₁ alpha
  let C₂ := scaledInteriorH2Constant hN ρ hρN K L B C Q₁ P₁ Q₂ P₂ D alpha
  have hR : 0 ≤ R := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hEllΩ : AEUniformlyElliptic
      (fun i j ↦ restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM (A i j))) alpha := by
    refine ⟨halpha, ?_⟩
    filter_upwards [ae_mono (domainMeasure_le (subset_univ Ω)) hEll.2,
      ae_all_iff.2 (fun i : Fin n ↦ ae_all_iff.2 (fun j : Fin n ↦
        restrictDerivLp_apply_ae (subset_univ Ω) (wkpBaseCoordinateCLM (A i j))))] with x hx hcoeff
    intro ξ
    simpa only [hcoeff] using hx ξ
  have hphys := aeUniformlyElliptic_pos_smul
    (fun i j ↦ restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM (A i j))) hEllΩ (pow_pos hh 2)
  have hphysK (i j : Fin n) :
      ‖h ^ 2 • restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM (A i j))‖ ≤ h ^ 2 * K := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
    exact mul_le_mul_of_nonneg_left
      ((norm_restrictDerivLp_le (subset_univ Ω) _).trans (hAK i j)) (sq_nonneg h)
  have hH1 := scaled_interior_h1_estimate hΩ h hh hh1 _ b c alpha halpha hphys χ hχΩ
    N hN.measurableSet hNΩ hχone K B C Q₁ P₁ hK hB hC hQ₁ hP₁ hphysK hb hc hχQ hdχP f u hu
  let uN := restrictCLM hN.measurableSet hNΩ u
  have huNAE : baseRepresentative uN =ᵐ[domainMeasure n V] baseRepresentative u :=
    ae_mono (domainMeasure_le hVN) (restrictCLM_apply_ae hN.measurableSet hNΩ u (baseIndex n 1))
  have hbaseN : baseRepresentative W =ᵐ[domainMeasure n V] baseRepresentative uN :=
    hW.trans huNAE.symm
  have huN0 : ‖wkpBaseCoordinateCLM uN‖ ≤ R := by
    rw [wkpBaseCoordinateCLM_restrictCLM]
    exact (norm_restrictDerivLp_le hNΩ _).trans (le_add_of_nonneg_left (norm_nonneg _))
  have hM : 0 ≤ C₁ * R := (mul_nonneg hh.le (norm_nonneg uN)).trans hH1
  have hH : 0 ≤ C₂ * R := (mul_nonneg (sq_nonneg h) (norm_nonneg W)).trans hW2
  have hnorm := scaledGraphSum_h2_bound_of_base_ae hV hVN h hh.le W uN hbaseN
    R (C₁ * R) (C₂ * R) hR hM hH huN0 hH1 hW2
  refine ⟨W, hW, hnorm.trans_eq ?_⟩
  dsimp only [scaledInteriorFullNormConstant, C₁, C₂, R]
  ring

end WeightedCalderon.Friedrichs
