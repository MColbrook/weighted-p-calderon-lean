module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# A genuine bounded dual solution operator from a coercive adjoint estimate

This is the functional-analytic construction in source Proposition 3.3.
It constructs the real bounded linear operator on a Hilbert space, using
the actual closure of the adjoint range and a proved continuous extension.
The operator-specific adjoint estimate and interior regularity are separate
obligations; this general theorem does not assert them for the paper's PDE.

Existing Lean proofs reused: Mathlib continuous extension from dense ranges
and Hilbert adjoints, Apache-2.0, at the project's immutable Mathlib pin.
-/

@[expose] public section

namespace WeightedCalderon.AdjointRange

open Set
open scoped InnerProductSpace

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def rangeClosure (D : Submodule ℝ H) (T : D →ₗ[ℝ] H) : ClosedSubmodule ℝ H where
  toSubmodule := T.range.topologicalClosure
  isClosed' := Submodule.isClosed_topologicalClosure _

def rangeEmbedding (D : Submodule ℝ H) (T : D →ₗ[ℝ] H) : D →ₗ[ℝ] rangeClosure D T :=
  (Submodule.inclusion (Submodule.le_topologicalClosure T.range)).comp T.rangeRestrict

omit [CompleteSpace H] in
theorem rangeEmbedding_dense (D : Submodule ℝ H) (T : D →ₗ[ℝ] H) :
    DenseRange (rangeEmbedding D T) := by
  have hi : DenseRange (Submodule.inclusion (Submodule.le_topologicalClosure T.range)) :=
    (denseRange_inclusion_iff (Submodule.le_topologicalClosure T.range)).2 (by
      intro x hx
      exact hx)
  have hs : Function.Surjective T.rangeRestrict := by
    rintro ⟨y, hy⟩
    obtain ⟨v, hv⟩ := hy
    exact ⟨v, Subtype.ext hv⟩
  exact hi.comp hs.denseRange (by
    change Continuous (Set.inclusion (Submodule.le_topologicalClosure T.range))
    exact continuous_inclusion _)

/-- Extension of the actual inverse relation Tv ↦ v to the closed range.
It is a genuine bounded linear map whenever the coercive bound holds. -/
def inverseOnClosure (D : Submodule ℝ H) (T : D →ₗ[ℝ] H) : rangeClosure D T →L[ℝ] H :=
  D.subtype.extendOfNorm (rangeEmbedding D T)

theorem inverseOnClosure_apply (D : Submodule ℝ H) (T : D →ₗ[ℝ] H) (C : ℝ)
    (hbound : ∀ v : D, ‖(v : H)‖ ≤ C * ‖T v‖) (v : D) :
    inverseOnClosure D T (rangeEmbedding D T v) = (v : H) := by
  exact LinearMap.extendOfNorm_eq (rangeEmbedding_dense D T) ⟨C, hbound⟩ v

theorem inverseOnClosure_bound (D : Submodule ℝ H) (T : D →ₗ[ℝ] H) (C : ℝ)
    (hbound : ∀ v : D, ‖(v : H)‖ ≤ C * ‖T v‖) (w : rangeClosure D T) :
    ‖inverseOnClosure D T w‖ ≤ C * ‖w‖ :=
  LinearMap.norm_extendOfNorm_apply_le (rangeEmbedding_dense D T) C hbound w

/-- Taking the Hilbert adjoint gives the source's canonical real linear
solution operator, with values in the actual closed adjoint range. -/
def dualRightInverse (D : Submodule ℝ H) (T : D →ₗ[ℝ] H) : H →L[ℝ] H :=
  (rangeClosure D T).toSubmodule.subtypeL.comp (inverseOnClosure D T).adjoint

theorem dualRightInverse_pairing (D : Submodule ℝ H) (T : D →ₗ[ℝ] H) (C : ℝ)
    (hbound : ∀ v : D, ‖(v : H)‖ ≤ C * ‖T v‖) (f : H) (v : D) :
    ⟪dualRightInverse D T f, T v⟫_ℝ = ⟪f, (v : H)⟫_ℝ := by
  change ⟪(inverseOnClosure D T).adjoint f, rangeEmbedding D T v⟫_ℝ = _
  rw [ContinuousLinearMap.adjoint_inner_left, inverseOnClosure_apply D T C hbound v]

theorem dualRightInverse_bound (D : Submodule ℝ H) (T : D →ₗ[ℝ] H) (C : ℝ)
    (hC : 0 ≤ C) (hbound : ∀ v : D, ‖(v : H)‖ ≤ C * ‖T v‖) (f : H) :
    ‖dualRightInverse D T f‖ ≤ C * ‖f‖ := by
  let w := (inverseOnClosure D T).adjoint f
  change ‖w‖ ≤ C * ‖f‖
  have hsq : ‖w‖ * ‖w‖ ≤ (C * ‖f‖) * ‖w‖ := by
    calc
      _ = ⟪w, w⟫_ℝ := by rw [real_inner_self_eq_norm_sq, pow_two]
      _ = ⟪f, inverseOnClosure D T w⟫_ℝ :=
        ContinuousLinearMap.adjoint_inner_left _ w f
      _ ≤ ‖f‖ * ‖inverseOnClosure D T w‖ := real_inner_le_norm _ _
      _ ≤ ‖f‖ * (C * ‖w‖) :=
        mul_le_mul_of_nonneg_left (inverseOnClosure_bound D T C hbound w) (norm_nonneg _)
      _ = _ := by ring
  by_cases hw : w = 0
  · simpa only [hw, norm_zero] using mul_nonneg hC (norm_nonneg f)
  · exact le_of_mul_le_mul_right hsq (norm_pos_iff.mpr hw)

theorem exists_dualRightInverse (D : Submodule ℝ H) (T : D →ₗ[ℝ] H) (C : ℝ)
    (hC : 0 ≤ C) (hbound : ∀ v : D, ‖(v : H)‖ ≤ C * ‖T v‖) :
    ∃ R : H →L[ℝ] H, ‖R‖ ≤ C ∧
      (∀ f, ‖R f‖ ≤ C * ‖f‖) ∧
      ∀ f : H, ∀ v : D, ⟪R f, T v⟫_ℝ = ⟪f, (v : H)⟫_ℝ := by
  refine ⟨dualRightInverse D T, ?_, dualRightInverse_bound D T C hC hbound,
    dualRightInverse_pairing D T C hbound⟩
  exact (dualRightInverse D T).opNorm_le_bound hC
    (dualRightInverse_bound D T C hC hbound)

end

end WeightedCalderon.AdjointRange
