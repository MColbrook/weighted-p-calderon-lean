module
public import FullHolderClosedDomainC2Reading
public import FullHolderCoordinateJetReadings
/-! A genuine full closed C2alpha zero-frontier jet constructs one compact
ambient C2 scalar with its actual first derivative and zero at EVERY
frontier point. No original PDE or background model is used. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

theorem fullHolderZero_exists_actual_compact_C2_scalar
    {n : ℕ} [Fact (0 < n)] {U : Set (EuclideanSpace ℝ (Fin n))}
    [A : SobolevSpace.Boundary.C1ExtensionAtlas n U]
    (hChart : ∀ i,ContDiff ℝ 2 (A.chart i))
    (hInv : ∀ i,ContDiff ℝ 2 (A.chart i).symm)
    (r : EuclideanSpace ℝ (Fin n) → closure U)
    (hR : ∀ x∈U,(r x : EuclideanSpace ℝ (Fin n))=x) (a : ℝ)
    (v : fullHolder2ZeroBoundary (closure U) n r U A.isOpen a
      {x | (x : EuclideanSpace ℝ (Fin n))∈frontier U}) :
    ∃ H : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 2 H ∧ HasCompactSupport H ∧
      (∀ x : closure U,H x=holderScalarValue _ v.val.val.1 x) ∧
      (∀ x : closure U,fderiv ℝ H x=
        ∑ i : Fin n,holderScalarValue _ (v.val.val.2.1 i) x •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∧
      EqOn H (fun _ => 0) (frontier U) := by
  obtain ⟨H,hH,hHc,hRead,hDRead,hSecondRead⟩ :=
    fullHolder2_exists_actual_compact_C2_scalar (n := n) (U := U) (hU := A)
      hChart hInv r hR a v.val
  refine ⟨H,hH,hHc,hRead,hDRead,?_⟩
  intro x hx
  exact (hRead ⟨x,frontier_subset_closure hx⟩).trans
    (v.property ⟨x,frontier_subset_closure hx⟩ hx)

end WeightedCalderon.HolderBanach
end
