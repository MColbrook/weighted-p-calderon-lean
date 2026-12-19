module
public import OriginalHolderNonlinearModel
public import FullHolderZeroBoundaryClosedDomainReading
/-! Canonical original-domain application of the genuine full-zero-jet
C2 realization, retaining every frontier value and actual first jet.
The genuine smooth source atlas is constructed internally. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open WeightedCalderon.WeakProblem
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem originalHolderZero_actual_compact_C2_reading
    {m : ℕ} (D : SmoothBoundedDomain (m+1)) (a : ℝ)
    (v : OriginalHolderZero D a) :
    ∃ H : Space (m+1) → ℝ,
      ContDiff ℝ 2 H ∧ HasCompactSupport H ∧
      (∀ x : closure (D.carrier : Set (Space (m+1))),
        H x=holderScalarValue _ v.val.val.1 x) ∧
      (∀ x : closure (D.carrier : Set (Space (m+1))),fderiv ℝ H x=
        ∑ i : Fin (m+1),holderScalarValue _ (v.val.val.2.1 i) x •
          (EuclideanSpace.proj i : Space (m+1) →L[ℝ] ℝ)) ∧
      EqOn H (fun _ => 0) (frontier (D.carrier : Set (Space (m+1)))) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  exact fullHolderZero_exists_actual_compact_C2_scalar (n := m+1)
    (U := (D.carrier : Set (Space (m+1)))) (A := sourceBoundarySmoothAtlas D)
    (fun i => (source_boundary_atlas_forward_smooth D i).of_le (by simp))
    (fun i => (source_boundary_atlas_inverse_smooth D i).of_le (by simp))
    (originalHolderClosureRetraction D)
    (fun x hx => originalHolderClosureRetraction_coe D hx) a v

end WeightedCalderon.HolderBanach
end
