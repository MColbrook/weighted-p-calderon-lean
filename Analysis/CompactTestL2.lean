module

public import CompactTestCalculus
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The actual compact-test domain as a subspace of real L2

The embedding sends a genuine smooth compactly supported function to its
actual Lebesgue L2 class. It is injective by continuity and full support of
Lebesgue measure. Its inner product is the previously proved integral pairing.
No incompatible norm is put on the LF topology of the test-function space.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

abbrev AmbientL2 (n : ℕ) := Lp ℝ 2 (volume : Measure (Space n))

theorem memL2 (φ : SmoothTest Ω) : MemLp (φ : Space n → ℝ) 2 volume :=
  φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport

def toL2 : SmoothTest Ω →ₗ[ℝ] AmbientL2 n where
  toFun φ := (memL2 φ).toLp (φ : Space n → ℝ)
  map_add' φ ψ := by
    change (memL2 (φ + ψ)).toLp ((φ : Space n → ℝ) + (ψ : Space n → ℝ)) = _
    exact MemLp.toLp_add (memL2 φ) (memL2 ψ)
  map_smul' c φ := by
    change (memL2 (c • φ)).toLp (c • (φ : Space n → ℝ)) = _
    exact MemLp.toLp_const_smul c (memL2 φ)

theorem toL2_coe_ae (φ : SmoothTest Ω) :
    (toL2 φ : Space n → ℝ) =ᵐ[volume] (φ : Space n → ℝ) :=
  (memL2 φ).coeFn_toLp

theorem toL2_injective : Function.Injective (toL2 (Ω := Ω)) := by
  intro φ ψ h
  have hclasses : (toL2 φ : Space n → ℝ) =ᵐ[volume] (toL2 ψ : Space n → ℝ) :=
    Filter.Eventually.of_forall (fun x => congrArg (fun f : AmbientL2 n => f x) h)
  have hae : (φ : Space n → ℝ) =ᵐ[volume] (ψ : Space n → ℝ) :=
    (toL2_coe_ae φ).symm.trans (hclasses.trans (toL2_coe_ae ψ))
  exact DFunLike.coe_injective (Measure.eq_of_ae_eq hae φ.continuous ψ.continuous)

theorem toL2_inner (φ ψ : SmoothTest Ω) :
    ⟪toL2 φ, toL2 ψ⟫_ℝ = pairing φ ψ := by
  rw [L2.inner_def]
  unfold pairing
  apply integral_congr_ae
  filter_upwards [toL2_coe_ae φ, toL2_coe_ae ψ] with x hx hy
  simp [hx, hy, mul_comm]

theorem toL2_norm_sq (φ : SmoothTest Ω) : ‖toL2 φ‖ ^ 2 = pairing φ φ := by
  rw [← real_inner_self_eq_norm_sq, toL2_inner]

def testSubspace (Ω : TopologicalSpace.Opens (Space n)) : Submodule ℝ (AmbientL2 n) :=
  (toL2 (Ω := Ω)).range

def testEquiv (Ω : TopologicalSpace.Opens (Space n)) : SmoothTest Ω ≃ₗ[ℝ] testSubspace Ω :=
  LinearEquiv.ofInjective (toL2 (Ω := Ω)) toL2_injective

@[simp] theorem testEquiv_coe (φ : SmoothTest Ω) :
    (testEquiv Ω φ : AmbientL2 n) = toL2 φ := rfl

def domainOperator (T : SmoothTest Ω →ₗ[ℝ] SmoothTest Ω) :
    testSubspace Ω →ₗ[ℝ] testSubspace Ω :=
  (testEquiv Ω).toLinearMap.comp (T.comp (testEquiv Ω).symm.toLinearMap)

@[simp] theorem domainOperator_apply (T : SmoothTest Ω →ₗ[ℝ] SmoothTest Ω)
    (φ : SmoothTest Ω) :
    domainOperator T (testEquiv Ω φ) = testEquiv Ω (T φ) := by
  simp [domainOperator]

theorem domainOperator_inner (T : SmoothTest Ω →ₗ[ℝ] SmoothTest Ω)
    (φ ψ : SmoothTest Ω) :
    ⟪domainOperator T (testEquiv Ω φ), testEquiv Ω ψ⟫_ℝ = pairing (T φ) ψ := by
  change ⟪(domainOperator T (testEquiv Ω φ) : AmbientL2 n),
    (testEquiv Ω ψ : AmbientL2 n)⟫_ℝ = _
  rw [domainOperator_apply, testEquiv_coe, testEquiv_coe, toL2_inner]

end

end WeightedCalderon.CompactTest
