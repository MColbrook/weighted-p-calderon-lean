module
public import ActualLocalHalfspaceScalarExtension
public import ActualCoordinateScalarJet
import Mathlib.Tactic

/-! An actual continuous scalar with a genuine closed-halfspace derivative
has one ambient C1 scalar extension agreeing on a smaller physical halfball.
The finite scalar reflection theorem is applied after deriving every value
and derivative budget from compactness. No arbitrary vector extension is
declared to be a scalar derivative. Mathlib and independently AI-reviewed
project scalar reflection proofs reused with attribution. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric SobolevSpace
open scoped NNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_ambient_C1_scalar_of_closed_halfspace_jet
    {m : ℕ} (P : EuclideanSpace ℝ (Fin (m+1))) (hP : P (Fin.last m)=0)
    (R : ℝ) (hR : 0 < R)
    (v : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (J : EuclideanSpace ℝ (Fin (m+1)) →
      EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] ℝ)
    (hJ : Continuous J) (C a : ℝ≥0) (ha : 0 < a) (ha1 : a < 1)
    (hHolder : HolderOnWith C a J (ball P R ∩ {x | 0 ≤ x (Fin.last m)}))
    (hJet : ∀ x ∈ ball P R ∩ {x | 0 ≤ x (Fin.last m)},
      HasFDerivWithinAt v (J x) {y | 0 ≤ y (Fin.last m)} x) :
    ∃ (g : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (A : ℝ≥0),
      ContDiff ℝ 1 g ∧
      EqOn g v (closedBall P (R/8) ∩ {x | 0 ≤ x (Fin.last m)}) ∧
      HolderWith A a (fderiv ℝ g) ∧ HasFDerivAt g (J P) P := by
  let K : Set (EuclideanSpace ℝ (Fin (m+1))) :=
    closedBall P (R/2) ∩ {x | 0 ≤ x (Fin.last m)}
  have hHalf : IsClosed {x : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ x (Fin.last m)} :=
    isClosed_le continuous_const (EuclideanSpace.proj (Fin.last m)).continuous
  have hK : IsCompact K := (isCompact_closedBall P (R/2)).of_isClosed_subset
    (isClosed_closedBall.inter hHalf) inter_subset_left
  obtain ⟨N0,hN0⟩ := hK.exists_bound_of_continuousOn hJ.continuousOn
  let N : ℝ≥0 := Real.toNNReal (max N0 0)
  have hN : ∀ x ∈ K,‖J x‖ ≤ (N : ℝ) := by
    intro x hx
    change ‖J x‖ ≤ (Real.toNNReal (max N0 0) : ℝ)
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hN0 x hx).trans (le_max_left _ _)
  have hSmall : ball P (R/2) ∩ {x | 0 ≤ x (Fin.last m)} ⊆
      ball P R ∩ {x | 0 ≤ x (Fin.last m)} := by
    intro x hx
    exact ⟨(ball_subset_ball (by linarith only [hR] : R/2 ≤ R)) hx.1,hx.2⟩
  obtain ⟨A,hExt⟩ := exists_uniform_actual_local_halfspace_scalar_C1_holder_extension
    P hP (R/2) (by positivity) ‖v P‖₊ N C a ha ha1.le
  obtain ⟨g,hg,hEq,hgHolder,hgP⟩ :=
    hExt v J le_rfl
      (fun x hx => hN x ⟨ball_subset_closedBall hx.1,hx.2⟩)
      (hHolder.mono hSmall) (fun x hx => hJet x (hSmall hx))
  refine ⟨g,A,hg,?_,hgHolder,hgP⟩
  simpa only [show R/2/4=R/8 by ring] using hEq

end WeightedCalderon.CriticalRegularity
