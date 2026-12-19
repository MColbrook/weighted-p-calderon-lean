module

public import NativeFullAdjointBridge
public import NativeLinearCoefficientBounds

/-!
# The actual source adjoint equation in the constructed native graph coefficients

The all-word coefficient rows and the W1-infinity graph coordinates are
identified by their actual classical representatives. This gives exactly
the graph principal matrix, h² div(A)-h b and -c used by the uniform native
elliptic estimates, with an arbitrary actual H1 state.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest WeightedCalderon.Friedrichs
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

set_option backward.isDefEq.respectTransparency false

theorem fullCoefficient_jet_base_eq_graph
    (F : FullLinearCoefficientIndex n → Space n → ℝ)
    (A : FullLinearCoefficientIndex n → W^{1,∞}(ℝ^n))
    (hA : ∀ t, ∀ α : DerivIndex n 1,
      ((A t : WkpAmbientOn n 1 ∞ Set.univ) α : Space n → ℝ) =ᵐ[volume]
        PDE.iteratedPartialDeriv α.toList (F t))
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ Set.univ)
    (hJ : ∀ t β, (J t β : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n Set.univ]
      PDE.iteratedPartialDeriv β (F t)) (t) :
    J t [] = wkpBaseCoordinateCLM (A t) := by
  apply Lp.ext
  have ha : (wkpBaseCoordinateCLM (A t) : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n Set.univ] F t := by
    simpa only [SobolevSpace.domainMeasure, Measure.restrict_univ, wkpBaseCoordinateCLM_apply,
      baseIndex_toList, PDE.iteratedPartialDeriv] using hA t (baseIndex n 1)
  exact (hJ t []).trans ha.symm

theorem fullCoefficient_jet_first_eq_graph
    (F : FullLinearCoefficientIndex n → Space n → ℝ)
    (A : FullLinearCoefficientIndex n → W^{1,∞}(ℝ^n))
    (hA : ∀ t, ∀ α : DerivIndex n 1,
      ((A t : WkpAmbientOn n 1 ∞ Set.univ) α : Space n → ℝ) =ᵐ[volume]
        PDE.iteratedPartialDeriv α.toList (F t))
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ Set.univ)
    (hJ : ∀ t β, (J t β : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n Set.univ]
      PDE.iteratedPartialDeriv β (F t)) (t) (i : Fin n) :
    J t [i] = wkpCoordinateCLM (singleDerivIndex n i) (A t) := by
  apply Lp.ext
  have ha : (wkpCoordinateCLM (singleDerivIndex n i) (A t) : Space n → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n Set.univ] PDE.partialDeriv i (F t) := by
    simpa only [SobolevSpace.domainMeasure, Measure.restrict_univ, wkpCoordinateCLM_apply,
      singleDerivIndex_toList, PDE.iteratedPartialDeriv] using hA t (singleDerivIndex n i)
  exact (hJ t [i]).trans ha.symm

theorem nativeDivergenceDrift_eq_graph (h : ℝ)
    (F : FullLinearCoefficientIndex n → Space n → ℝ)
    (A : FullLinearCoefficientIndex n → W^{1,∞}(ℝ^n))
    (hA : ∀ t, ∀ α : DerivIndex n 1,
      ((A t : WkpAmbientOn n 1 ∞ Set.univ) α : Space n → ℝ) =ᵐ[volume]
        PDE.iteratedPartialDeriv α.toList (F t))
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ Set.univ)
    (hJ : ∀ t β, (J t β : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n Set.univ]
      PDE.iteratedPartialDeriv β (F t)) :
    nativeDivergenceDrift (Ω := (Ω : Set (Space n))) h
      (fun i j => J (.inr (.inr (i,j)))) (fun j => J (.inr (.inl j))) =
        fun j => restrictDerivLp (subset_univ (Ω : Set (Space n))) (nativeFullLinearDrift h A j) := by
  funext j
  simp only [nativeDivergenceDrift, nativeFullLinearDrift, map_sub, map_smul, map_sum]
  simp_rw [fullCoefficient_jet_base_eq_graph F A hA J hJ,
    fullCoefficient_jet_first_eq_graph F A hA J hJ]

set_option maxHeartbeats 1500000 in
theorem fullWeak_of_actual_graph_adjoint_equation (h : ℝ)
    (F : FullLinearCoefficientIndex n → Space n → ℝ)
    (hF : ∀ t, ContDiff ℝ ∞ (F t))
    (A : FullLinearCoefficientIndex n → W^{1,∞}(ℝ^n))
    (hA : ∀ t, ∀ α : DerivIndex n 1,
      ((A t : WkpAmbientOn n 1 ∞ Set.univ) α : Space n → ℝ) =ᵐ[volume]
        PDE.iteratedPartialDeriv α.toList (F t))
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ Set.univ)
    (hJ : ∀ t β, (J t β : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n Set.univ]
      PDE.iteratedPartialDeriv β (F t))
    (T Pstar : Module.End ℝ (SmoothTest Ω))
    (hT : ∀ ξ : SmoothTest Ω, ∀ x ∈ Ω,
      secondOrderTestOperator h (F (.inl ())) (hF _)
        (fun i => F (.inr (.inl i))) (fun i => hF _)
        (fun i j => F (.inr (.inr (i,j)))) (fun i j => hF _) ξ x = T ξ x)
    (hPstar : ∀ ξ φ : SmoothTest Ω, pairing (T ξ) φ = pairing ξ (Pstar φ))
    (u : H¹((Ω : Set (Space n)))) (f : DerivLp n 2 (Ω : Set (Space n)))
    (heq : ∀ φ : SmoothTest Ω,
      (∫ x : Space n, wkpBaseCoordinateCLM u x * Pstar φ x ∂volume.restrict (Ω : Set (Space n))) =
        ∫ x : Space n, f x * φ x ∂volume.restrict (Ω : Set (Space n))) :
    IsInteriorWeakFullDivergenceSolution
      (fun i j => h ^ 2 • restrictDerivLp (subset_univ (Ω : Set (Space n)))
        (wkpBaseCoordinateCLM (A (.inr (.inr (i,j))))))
      (fun j => restrictDerivLp (subset_univ (Ω : Set (Space n))) (nativeFullLinearDrift h A j))
      (restrictDerivLp (subset_univ (Ω : Set (Space n))) (nativeFullLinearPotential A)) (-f) u := by
  have hw := fullWeak_of_actual_test_adjoint_equation h F hF J hJ T Pstar hT hPstar u f heq
  rw [nativeDivergenceDrift_eq_graph h F A hA J hJ] at hw
  simp_rw [fullCoefficient_jet_base_eq_graph F A hA J hJ] at hw
  simpa only [nativeFullLinearPotential, map_neg] using hw


end WeightedCalderon.Profile
