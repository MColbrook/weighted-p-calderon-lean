module

public import UniformFamilyWeak
public import NativeFullAdjointBridge

/-!
# The actual source adjoint is the literal tested equation of the family

This identification concerns an arbitrary original L2 class. It does not
require an H1 graph or differentiability of the unknown.
Author: Codex AI; actual adjoint uniqueness reused
from Codex AI, Mathlib/PDEAtlas Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev InnerProductSpace ContDiff
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Profile WeightedCalderon.CompactTest WeightedCalderon.WeakProblem

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

set_option backward.isDefEq.respectTransparency false

abbrev FamilyAdjointEquation (W : UniformEllipticFamily n) (s : SmallParameter W.radius)
    {U : Set (Space n)} (u f : DerivLp n 2 U) : Prop :=
  ∀ φ : NativeTest n, tsupport φ.toFun ⊆ U →
    ⟪u, nativeFormalAdjointRow (s : ℝ)
      (fun i j ↦ W.coefficient s (.inr (.inr (i,j)))) (fun i j ↦ W.smooth s _)
      (fun j ↦ W.coefficient s (.inr (.inl j))) (fun j ↦ W.smooth s _)
      (restrictDerivLp (subset_univ U) (W.jets s (.inl ()) [])) φ⟫_ℝ =
        ⟪f, domainJetRow U [] φ⟫_ℝ

theorem familyAdjointEquation_of_actual_adjoint
    (W : UniformEllipticFamily n) (s : SmallParameter W.radius)
    (T Pstar : Module.End ℝ (SmoothTest Ω))
    (hT : ∀ ξ : SmoothTest Ω, ∀ x ∈ Ω,
      secondOrderTestOperator (s : ℝ) (W.coefficient s (.inl ())) (W.smooth s _)
        (fun i ↦ W.coefficient s (.inr (.inl i))) (fun i ↦ W.smooth s _)
        (fun i j ↦ W.coefficient s (.inr (.inr (i,j)))) (fun i j ↦ W.smooth s _) ξ x = T ξ x)
    (hPstar : ∀ ξ φ : SmoothTest Ω, pairing (T ξ) φ = pairing ξ (Pstar φ))
    (u f : LocalL2 Ω)
    (heq : ∀ φ : SmoothTest Ω,
      (∫ x : Space n, u x * Pstar φ x ∂volume.restrict (Ω : Set (Space n))) =
        ∫ x : Space n, f x * φ x ∂volume.restrict (Ω : Set (Space n))) :
    FamilyAdjointEquation W s u f := by
  intro φ hφ
  let ψ : SmoothTest Ω := ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, hφ⟩
  have hψ : asNativeFullTest ψ = φ := by ext x; rfl
  have hr := nativeFormalAdjointRow_eq_actual_test_adjoint (s : ℝ)
    (W.coefficient s) (W.smooth s) (W.jets s) (W.jets_rows s) T Pstar hT hPstar ψ
  rw [hψ] at hr
  rw [hr]
  have hb : domainJetRow (Ω : Set (Space n)) [] φ = localTestL2 ψ := by
    apply Lp.ext
    filter_upwards [domainJetRow_ae (Ω := (Ω : Set (Space n))) [] φ, localTestL2_coe_ae ψ] with x hx hy
    rw [hx, hy]
    rfl
  rw [hb, inner_localTestL2_eq_integral, inner_localTestL2_eq_integral]
  exact heq ψ

end WeightedCalderon.Friedrichs
