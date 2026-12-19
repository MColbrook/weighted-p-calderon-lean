module
public import ActualRelativeScalarHolderSuccessor
public import ActualCoordinateScalarJet
public import PDE.Analysis.Calculus.HalfSpaceGluing

/-! A genuine C1 SCALAR agreeing with an actual closed-halfspace scalar
and its TRUE within derivative has the same ACTUAL gradient. This is a
within-germ/unique-derivative proof, not integration of an arbitrary vector.
Codex AI; attributed Mathlib true within derivative
congruence, Riesz isometry and pinned coordinate-halfspace unique derivatives. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter
open scoped Topology ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_closed_halfspace_scalar_gradient_reading
    {n : ℕ} (i : Fin n) (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U)
    (Z v : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hZ : ContDiff ℝ 1 Z) (hEq : EqOn Z v (U∩{x | 0≤x i}))
    (hJet : ∀ x∈U∩{x | 0≤x i},
      HasFDerivWithinAt v (innerSL ℝ (G x)) {y | 0≤y i} x) :
    EqOn (gradient Z) G (U∩{x | 0≤x i}) := by
  intro x hx
  let H : Set (EuclideanSpace ℝ (Fin n)) := {y | 0≤y i}
  have hGerm : Z =ᶠ[𝓝[H] x] v := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx.1),
      self_mem_nhdsWithin] with y hyU hyH
    exact hEq ⟨hyU,hyH⟩
  have hTrue : HasFDerivWithinAt Z (innerSL ℝ (G x)) H x :=
    (hJet x hx).congr_of_eventuallyEq hGerm (hEq hx)
  have hUnique : UniqueDiffWithinAt ℝ H x :=
    PDE.Analysis.uniqueDiffOn_coordinateHalfSpace i x hx.2
  have hClassical : HasFDerivWithinAt Z (fderiv ℝ Z x) H x :=
    (hZ.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
  have hD : fderiv ℝ Z x=innerSL ℝ (G x) :=
    (hClassical.fderivWithin hUnique).symm.trans (hTrue.fderivWithin hUnique)
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ Z x)=G x
  rw [hD]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_apply (G x)

end WeightedCalderon.CriticalRegularity
