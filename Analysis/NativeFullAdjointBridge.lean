module

public import TestWordAdjointRows
public import NativeFullWeak

/-!
# The actual source adjoint test equation implies the native full weak equation

For an actual H1 state, the already proved compact-test formal adjoint is
identified with the native adjoint L2 row by genuine test nondegeneracy.
The literal integral equation then feeds the separately proved native H10
density theorem. No C1 representative of the unknown is required.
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

theorem inner_localTestL2_eq_integral (u : LocalL2 Ω) (φ : SmoothTest Ω) :
    ⟪u, localTestL2 φ⟫_ℝ = ∫ x : Space n, u x * φ x ∂volume.restrict (Ω : Set (Space n)) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [localTestL2_coe_ae φ] with x hx
  simp only [hx, RCLike.inner_apply, conj_trivial]
  ring

set_option maxHeartbeats 1500000 in
theorem nativeFormalAdjointRow_eq_actual_test_adjoint (h : ℝ)
    (F : FullLinearCoefficientIndex n → Space n → ℝ)
    (hF : ∀ t, ContDiff ℝ ∞ (F t))
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ Set.univ)
    (hJ : ∀ t β, (J t β : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n Set.univ]
      PDE.iteratedPartialDeriv β (F t))
    (T Pstar : Module.End ℝ (SmoothTest Ω))
    (hT : ∀ ξ : SmoothTest Ω, ∀ x ∈ Ω,
      secondOrderTestOperator h (F (.inl ())) (hF _)
        (fun i => F (.inr (.inl i))) (fun i => hF _)
        (fun i j => F (.inr (.inr (i,j)))) (fun i j => hF _) ξ x = T ξ x)
    (hPstar : ∀ ξ φ : SmoothTest Ω, pairing (T ξ) φ = pairing ξ (Pstar φ))
    (φ : SmoothTest Ω) :
    nativeFormalAdjointRow (Ω := (Ω : Set (Space n))) h
      (fun i j => F (.inr (.inr (i,j))))
      (fun i j => (hF _).of_le (by exact_mod_cast le_top))
      (fun j => F (.inr (.inl j)))
      (fun j => (hF _).of_le (by exact_mod_cast le_top))
      (restrictDerivLp (subset_univ (Ω : Set (Space n))) (J (.inl ()) [])) (asNativeFullTest φ) =
        localTestL2 (Pstar φ) := by
  rw [nativeFormalAdjointRow_eq_fullCoefficientTestAdjoint h F hF J hJ φ,
    fullCoefficientTestAdjoint_eq_any h F hF T Pstar hT hPstar φ]

set_option maxHeartbeats 1500000 in
theorem fullWeak_of_actual_test_adjoint_equation (h : ℝ)
    (F : FullLinearCoefficientIndex n → Space n → ℝ)
    (hF : ∀ t, ContDiff ℝ ∞ (F t))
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
      (fun i j => h ^ 2 • restrictDerivLp (subset_univ (Ω : Set (Space n))) (J (.inr (.inr (i,j))) []))
      (nativeDivergenceDrift (Ω := (Ω : Set (Space n))) h
        (fun i j => J (.inr (.inr (i,j)))) (fun j => J (.inr (.inl j))))
      (-(restrictDerivLp (subset_univ (Ω : Set (Space n))) (J (.inl ()) []))) (-f) u := by
  apply fullWeak_of_nativeFormalAdjoint Ω.isOpen h u
    (fun i j => F (.inr (.inr (i,j))))
    (fun i j => (hF _).of_le (by exact_mod_cast le_top))
    (fun i j => J (.inr (.inr (i,j)))) (fun i j => hJ (.inr (.inr (i,j))))
    (fun j => F (.inr (.inl j)))
    (fun j => (hF _).of_le (by exact_mod_cast le_top))
    (fun j => J (.inr (.inl j))) (fun j => hJ (.inr (.inl j)))
  intro φ hφ
  let ψ : SmoothTest Ω := ⟨(φ : Space n → ℝ), φ.contDiff, φ.hasCompactSupport, hφ⟩
  have hψ : asNativeFullTest ψ = φ := by ext x; rfl
  have hr := nativeFormalAdjointRow_eq_actual_test_adjoint h F hF J hJ T Pstar hT hPstar ψ
  rw [hψ] at hr
  rw [hr]
  have hb : domainJetRow (Ω : Set (Space n)) [] φ = localTestL2 ψ := by
    apply Lp.ext
    filter_upwards [domainJetRow_ae (Ω := (Ω : Set (Space n))) [] φ, localTestL2_coe_ae ψ]
      with x hx hy
    rw [hx, hy]
    rfl
  rw [hb, inner_localTestL2_eq_integral, inner_localTestL2_eq_integral]
  exact heq ψ


end WeightedCalderon.Profile
