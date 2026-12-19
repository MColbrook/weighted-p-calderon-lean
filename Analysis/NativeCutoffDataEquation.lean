module

public import NativeMultiplierLocality

/-!
# The actual localized operator has the original forcing plus its commutator

A whole-space high Sobolev graph agreeing with an actual native weak
solution on an open set has exactly the original forcing there. The
proved cutoff locality and actual commutator then give the literal
cutoff equation in H^k. Forcing identification is derived, not assumed.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation
open WeightedCalderon.Profile

variable {n : ℕ} {N : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

theorem native_cutoff_original_data_equation
    (μ : Approximation.Mollifier n) (h : ℝ) (k : ℕ) (hN : IsOpen N)
    (F : FullLinearCoefficientIndex n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ t β, (J t β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (F t))
    (G : WkpSpaceOn n k 2 univ) (u : H¹(N))
    (hu : IsInteriorWeakFullDivergenceSolution
      (fun i j ↦ restrictDerivLp (subset_univ N)
        (h ^ 2 • restrictDerivLp (subset_univ univ) (J (.inr (.inr (i,j))) [])))
      (fun j ↦ restrictDerivLp (subset_univ N) (nativeDivergenceDrift (Ω := univ) h
        (fun i j ↦ J (.inr (.inr (i,j)))) (fun j ↦ J (.inr (.inl j))) j))
      (restrictDerivLp (subset_univ N) (-restrictDerivLp (subset_univ univ) (J (.inl ()) [])))
      (-restrictDerivLp (subset_univ N) (wkpBaseCoordinateCLM G)) u)
    (U : WkpSpaceOn n (k + 2) 2 univ)
    (hbase : baseRepresentative U =ᵐ[domainMeasure n N] baseRepresentative u)
    (ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ N) :
    nativeSobolevWordOperator h k F hF J hJ fullLinearDerivativeWord fullLinearDerivativeWord_length
        (nativeCompactMultiplier (k + 2) ψ U) =
      nativeCompactMultiplier k ψ G + h • nativeSobolevCutoffCommutator h k F hF J hJ ψ
        (lowerOrderCLM (by omega : k + 1 ≤ k + 2) U) := by
  let P := nativeSobolevWordOperator h k F hF J hJ fullLinearDerivativeWord fullLinearDerivativeWord_length
  have hU := nativeSobolevOperator_fullWeak μ h k F hF J hJ U
  have hbase1 : baseRepresentative (lowerOrderCLM (by omega : 1 ≤ k + 2) U) =ᵐ[domainMeasure n N]
      baseRepresentative u := by
    change (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ k + 2) U) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[_] _
    rw [wkpBaseCoordinateCLM_lowerOrderCLM]
    exact hbase
  have hforce := forcing_restrict_eq_of_same_base hN _ _ _
    (-wkpBaseCoordinateCLM (P U)) (-restrictDerivLp (subset_univ N) (wkpBaseCoordinateCLM G))
    (lowerOrderCLM (by omega : 1 ≤ k + 2) U) u hU hu hbase1
  have heq : restrictDerivLp (subset_univ N) (wkpBaseCoordinateCLM (P U)) =
      restrictDerivLp (subset_univ N) (wkpBaseCoordinateCLM G) := by
    apply neg_injective
    simpa only [map_neg] using hforce
  have hae : baseRepresentative (P U) =ᵐ[domainMeasure n N] baseRepresentative G := by
    filter_upwards [restrictDerivLp_apply_ae (subset_univ N) (wkpBaseCoordinateCLM (P U)),
      restrictDerivLp_apply_ae (subset_univ N) (wkpBaseCoordinateCLM G)] with x hx hy
    exact hx.symm.trans ((congrArg (fun z : DerivLp n 2 N ↦ z x) heq).trans hy)
  have hcut := nativeCompactMultiplier_eq_of_base_ae_on hN.measurableSet ψ hψ (P U) G hae
  have hcomm := nativeSobolev_cutoff_commutator μ h k F hF J hJ ψ U
  change P (nativeCompactMultiplier (k + 2) ψ U) - nativeCompactMultiplier k ψ (P U) = _ at hcomm
  rw [hcut] at hcomm
  exact (sub_eq_iff_eq_add.mp hcomm).trans (add_comm _ _)

end WeightedCalderon.Friedrichs
