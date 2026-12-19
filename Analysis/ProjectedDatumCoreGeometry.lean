module
public import PhysicalProjectedDatumDerivative
import Mathlib.Tactic

/-! Exact own-projection geometry and true tangent datum germ identities.
Only the flat zero-normal inclusion is an isometry. A genuine cutoff-one germ
identifies its actual tangent datum with the literal uncut smooth chart datum.
Codex AI; attributed Mathlib Euclidean and germ calculus. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric
open SobolevSpace.Trace.HalfSpace
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

theorem norm_join_tangential_zero {m : ℕ}
    (z : EuclideanSpace ℝ (Fin m)) :
    ‖joinTangentialNormal (z,0)‖=‖z‖ := by
  have hh : ‖joinTangentialNormal (z,0)‖^2=‖z‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_castSucc]
    simp
  nlinarith only [hh,norm_nonneg (joinTangentialNormal (z,0)),norm_nonneg z]

theorem dist_join_tangential_zero {m : ℕ}
    (z w : EuclideanSpace ℝ (Fin m)) :
    dist (joinTangentialNormal (z,0)) (joinTangentialNormal (w,0))=dist z w := by
  rw [dist_eq_norm,dist_eq_norm]
  have hh : joinTangentialNormal (z,0)-joinTangentialNormal (w,0)=
      joinTangentialNormal (z-w,0) := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  rw [hh,norm_join_tangential_zero]

theorem smooth_tangent_datum_eq_of_actual_germ {n : ℕ}
    (f g : EuclideanSpace ℝ (Fin n) → ℝ)
    (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) (h : f=ᶠ[nhds x] g) :
    smoothTangentDatumField f j x=smoothTangentDatumField g j x := by
  apply PiLp.ext
  intro i
  by_cases hi : i=j
  · simp only [smoothTangentDatumField,PiLp.toLp_apply,if_pos hi]
  · simp only [smoothTangentDatumField,PiLp.toLp_apply,if_neg hi]
    change fderiv ℝ f x (EuclideanSpace.single i 1)=fderiv ℝ g x (EuclideanSpace.single i 1)
    rw [h.fderiv_eq]

theorem actual_cutoff_tangent_datum_eq {n : ℕ}
    (f η : EuclideanSpace ℝ (Fin n) → ℝ)
    (j : Fin n) (x : EuclideanSpace ℝ (Fin n))
    (hη : η=ᶠ[nhds x] 1) :
    smoothTangentDatumField (fun y => η y*f y) j x=smoothTangentDatumField f j x := by
  apply smooth_tangent_datum_eq_of_actual_germ
  filter_upwards [hη] with y hy
  rw [show η y=1 from hy,one_mul]

end WeightedCalderon.CriticalRegularity
