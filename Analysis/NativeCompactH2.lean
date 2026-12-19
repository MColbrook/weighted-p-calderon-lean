module

public import NativeWordEquation
public import ScaledInteriorNorm

/-!
# Concrete uniform H2 estimate for the actual compact-test operator

The weak equation is proved for each test in NativeWordEquation. The
actual elliptic H2 theorem is then applied and its improved graph is
identified with the true test derivatives. The conclusion retains the
base and h-gradient rows. No PDE estimate or weak equation is a premise.
All coefficient caps and ellipticity are literal bounds on actual graphs.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Profile

variable {n : ℕ} {Ω N : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

theorem native_compact_h2_estimate
    (hΩ : IsOpen Ω) (hN : IsOpen N) (hNΩ : N ⊆ Ω)
    (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (F : FullLinearCoefficientIndex n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ t β, (J t β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (F t))
    (A : Fin n → Fin n → W^{1,∞}(ℝ^n))
    (Lip : Fin n → Fin n → NNReal)
    (ha : ∀ i j, LipschitzWith (Lip i j) (F (.inr (.inr (i,j)))))
    (hrep : ∀ i j, (wkpBaseCoordinateCLM (A i j) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      F (.inr (.inr (i,j))))
    {alpha : ℝ} (halpha : 0 < alpha)
    (hEll : AEUniformlyElliptic (fun i j ↦ wkpBaseCoordinateCLM (A i j)) alpha)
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
    (hb : ∀ j, ‖nativeDivergenceDrift (Ω := Ω) h
      (fun i j ↦ J (.inr (.inr (i,j)))) (fun j ↦ J (.inr (.inl j))) j‖ ≤ h * B)
    (hc : ‖restrictDerivLp (subset_univ Ω) (J (.inl ()) [])‖ ≤ C)
    (hχQ : ‖testFunctionLpTop (n := n) (Ω := Ω) χ‖ ≤ Q₁)
    (hdχP : ∀ i, ‖partialTestFunctionLpTop (n := n) (Ω := Ω) χ i‖ ≤ P₁)
    (hηQ : ‖testFunctionLpTop (n := n) (Ω := univ) η‖ ≤ Q₂)
    (hdηP : ∀ i, ‖partialTestFunctionLpTop (n := n) (Ω := univ) η i‖ ≤ P₂)
    (φ : NativeTest n) (hφ : tsupport φ.toFun ⊆ V) :
    scaledNativeTestSum h 2 φ ≤
      |scaledInteriorFullNormConstant hN ρ hρN K L B C Q₁ P₁ Q₂ P₂ D alpha| *
        (‖nativeTestJetLinear [] (nativeWordOperatorLinear h F hF fullLinearDerivativeWord φ)‖ +
          ‖nativeTestJetLinear [] φ‖) := by
  have hGraph (i j : Fin n) : J (.inr (.inr (i,j))) [] = wkpBaseCoordinateCLM (A i j) := by
    apply Lp.ext
    have hj := hJ (.inr (.inr (i,j))) []
    simp only [PDE.iteratedPartialDeriv] at hj
    exact hj.trans (by simpa only [domainMeasure, Measure.restrict_univ] using (hrep i j).symm)
  let b := nativeDivergenceDrift (Ω := Ω) h
    (fun i j ↦ J (.inr (.inr (i,j)))) (fun j ↦ J (.inr (.inl j)))
  let c := -restrictDerivLp (subset_univ Ω) (J (.inl ()) [])
  let f := -domainJetRow Ω [] (nativeWordOperatorLinear h F hF fullLinearDerivativeWord φ)
  let u := nativeTestH1 Ω φ
  have hu : IsInteriorWeakFullDivergenceSolution
      (fun i j ↦ h ^ 2 • restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM (A i j))) b c f u := by
    simpa only [hGraph] using native_fullWord_compact_fullWeak hΩ h F hF J hJ φ
  obtain ⟨W, hW, hnorm⟩ := exists_interior_full_scaled_h2_norm_estimate hΩ hN hNΩ h hh hh1
    A (fun i j ↦ F (.inr (.inr (i,j)))) Lip ha hrep halpha hEll b c f u hu
    χ hχΩ hχone ρ hρN η hηN V hV hVN hρone hηone K L B C Q₁ P₁ Q₂ P₂ D
    hK hL hB hC hQ₁ hP₁ hQ₂ hP₂ hD hAK hLip hAD hb
    (by simpa only [c, norm_neg] using hc) hχQ hdχP hηQ hdηP
  have huAE : baseRepresentative u =ᵐ[domainMeasure n V] φ.toFun := by
    have heq : (wkpBaseCoordinateCLM u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] φ.toFun := by
      rw [nativeTestH1_base]
      exact domainJetRow_ae [] φ
    exact ae_mono (domainMeasure_le (hVN.trans hNΩ)) heq
  have hWφ : baseRepresentative W =ᵐ[domainMeasure n V] φ.toFun := hW.trans huAE
  rw [scaledNativeTestSum_eq_graphSum_of_base_ae hV h 2 φ hφ W hWφ]
  have hf : ‖f‖ ≤ ‖nativeTestJetLinear [] (nativeWordOperatorLinear h F hF fullLinearDerivativeWord φ)‖ := by
    simpa only [f, norm_neg, domainJetRow] using
      norm_restrictDerivLp_le (subset_univ Ω) (nativeTestJetLinear [] (nativeWordOperatorLinear h F hF fullLinearDerivativeWord φ))
  have hu0 : ‖wkpBaseCoordinateCLM u‖ ≤ ‖nativeTestJetLinear [] φ‖ := by
    rw [nativeTestH1_base]
    exact norm_restrictDerivLp_le (subset_univ Ω) _
  exact hnorm.trans ((mul_le_mul_of_nonneg_right (le_abs_self _)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (add_le_add hf hu0) (abs_nonneg _)))

end WeightedCalderon.Friedrichs
