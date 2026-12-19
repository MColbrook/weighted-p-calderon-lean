module
public import ActualSmoothShiftedChartSourceJoint
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
/-! Literal joint state matrix and tangential load, with the exact minus
position derivative and Kronecker scalar source. Their genuine joint infinity
regularity is derived on the actual open flux room. No coefficient or
differentiated-source regularity is postulated.
Attributed Mathlib actual open-set derivative and coordinate calculus, and
project literal chart/source definitions reused; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)

def actualJointStateCoefficient (B : X × X → X) (i j : Fin n) (q : X × X) : ℝ :=
  fderiv ℝ B q (0,EuclideanSpace.single j 1) i

def actualJointTangentialLoad (B : X × X → X) (f : X × X → ℝ)
    (k i : Fin n) (q : X × X) : ℝ :=
  -fderiv ℝ B q (EuclideanSpace.single k 1,0) i-
    (if i=k then f q else 0)

theorem actual_joint_flux_derivative_coordinate_smooth_on_open
    (B : X × X → X) (O : Set (X × X)) (hO : IsOpen O)
    (hB : ContDiffOn ℝ ∞ B O) (v : X × X) (i : Fin n) :
    ContDiffOn ℝ ∞ (fun q => fderiv ℝ B q v i) O := by
  have hDB : ContDiffOn ℝ ∞ (fderiv ℝ B) O :=
    hB.fderiv_of_isOpen hO (by simp)
  have hD : ContDiffOn ℝ ∞ (fun q => fderiv ℝ B q v) O :=
    hDB.clm_apply contDiffOn_const
  have hP : ContDiff ℝ ∞ (fun z : X => z i) := contDiff_piLp_apply 2
  intro q hq
  exact hP.contDiffAt.comp_contDiffWithinAt q (hD q hq)

theorem actual_joint_state_coefficient_smooth_on_open
    (B : X × X → X) (O : Set (X × X)) (hO : IsOpen O)
    (hB : ContDiffOn ℝ ∞ B O) (i j : Fin n) :
    ContDiffOn ℝ ∞ (actualJointStateCoefficient B i j) O :=
  actual_joint_flux_derivative_coordinate_smooth_on_open B O hO hB
    (0,EuclideanSpace.single j 1) i

theorem actual_joint_tangential_load_smooth_on_open
    (B : X × X → X) (f : X × X → ℝ) (O : Set (X × X)) (hO : IsOpen O)
    (hB : ContDiffOn ℝ ∞ B O) (hf : ContDiffOn ℝ ∞ f O) (k i : Fin n) :
    ContDiffOn ℝ ∞ (actualJointTangentialLoad B f k i) O := by
  have hPosition := actual_joint_flux_derivative_coordinate_smooth_on_open
    B O hO hB (EuclideanSpace.single k 1,0) i
  have hDelta : ContDiffOn ℝ ∞ (fun q => if i=k then f q else 0) O := by
    by_cases hik : i=k
    · simpa only [hik,ite_true] using hf
    · simpa only [hik,ite_false] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : X × X => (0 : ℝ)) O)
  exact hPosition.neg.sub hDelta

end WeightedCalderon.CriticalRegularity
