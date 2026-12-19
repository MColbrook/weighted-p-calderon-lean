module

public import NativeEllipticAllOrders
public import NativeSobolevDensity

/-!
# Concrete all-order estimate on actual cutoff Sobolev graphs

The genuine bounded differential operator and fixed-support density pass
the actual compact elliptic estimate to every actual H^{k+2} graph after
one fixed compact cutoff. All constants retain the full semiclassical
row sums, and no Sobolev estimate or inverse is an input.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation
open WeightedCalderon.Profile

variable {n : ℕ} {Ω N : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

theorem native_elliptic_sobolev_cutoff_all_orders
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
    (Kjet : ℕ → FullLinearCoefficientIndex n → ℝ) (hKjet : ∀ r t, 0 ≤ Kjet r t)
    (hjets : ∀ r t β, β.length ≤ r → h ^ β.length * ‖J t β‖ ≤ Kjet r t)
    (μ : Approximation.Mollifier n) (k : ℕ)
    (ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ V)
    (U : WkpSpaceOn n (k + 2) 2 univ) :
    scaledGraphSum h (higherOrderCutoffCLM (by omega : 0 < k + 2) isOpen_univ ψ U) ≤
      compactTestEstimateConstant n
        |scaledInteriorFullNormConstant hN ρ hρN K L B C Q₁ P₁ Q₂ P₂ D alpha| Kjet k *
        (scaledGraphSum h (nativeSobolevWordOperator h k F hF J hJ
          fullLinearDerivativeWord fullLinearDerivativeWord_length
          (higherOrderCutoffCLM (by omega : 0 < k + 2) isOpen_univ ψ U)) +
          ‖wkpBaseCoordinateCLM (higherOrderCutoffCLM (by omega : 0 < k + 2) isOpen_univ ψ U)‖) := by
  apply scaled_cutoff_sobolev_estimate_of_test_estimate μ h k
    (nativeSobolevWordOperator h k F hF J hJ fullLinearDerivativeWord fullLinearDerivativeWord_length)
    (nativeWordOperatorLinear h F hF fullLinearDerivativeWord)
    (fun φ ↦ nativeSobolevWordOperator_on_test h k F hF J hJ fullLinearDerivativeWord fullLinearDerivativeWord_length φ)
    V ψ hψ _ ?_ U
  intro φ hφ
  exact native_elliptic_compact_all_orders hΩ hN hNΩ h hh hh1 F hF J hJ A Lip ha hrep halpha hEll
    χ hχΩ hχone ρ hρN η hηN V hV hVN hρone hηone K L B C Q₁ P₁ Q₂ P₂ D
    hK hL hB hC hQ₁ hP₁ hQ₂ hP₂ hD hAK hLip hAD hb hc hχQ hdχP hηQ hdηP
    Kjet hKjet hjets k φ hφ

end WeightedCalderon.Friedrichs
