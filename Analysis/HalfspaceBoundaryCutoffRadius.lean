module

public import HalfspaceBoundaryCutoffL1

/-! Constructed radial flat-boundary cutoffs with actual radius L1 budgets.
One D1,D2 is chosen BEFORE every boundary center and every pair of radii.
The actual smooth cutoff retains support, unit core, range, first/second
derivative bounds and zero inward derivative on the whole flat face.
Its squared and first-derivative-product boundary L1 norms are bounded
using the genuine boundary-ball volume R^m times the actual unit-ball
measure. No cutoff, boundary norm, radius budget or numerical integration
certificate is supplied. No reflected PDE is inferred.
Reuse attributed actual radial cutoff and flat measure proofs.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_flat_cutoff_boundary_budgets {m : ℕ} :
    ∃ D1 D2 : ℝ,0<D1 ∧ 0<D2 ∧
      ∀ (z : EuclideanSpace ℝ (Fin m)) (r R : ℝ),0<r → r<R →
      ∃ η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ),
        tsupport η.toFun⊆ball (joinTangentialNormal (z,0)) R ∧
        (∀ x∈closedBall (joinTangentialNormal (z,0)) r,η.toFun x=1) ∧
        (∀ x,0≤η.toFun x ∧ η.toFun x≤1) ∧
        (∀ (i : Fin (m+1)) x,|PDE.partialDeriv i η.toFun x|≤D1/(R-r)) ∧
        (∀ (i j : Fin (m+1)) x,
          |PDE.partialDeriv j (PDE.partialDeriv i η.toFun) x|≤D2/(R-r)^2) ∧
        (∀ y : EuclideanSpace ℝ (Fin m),
          PDE.partialDeriv (Fin.last m) η.toFun (joinTangentialNormal (y,0))=0) ∧
        (∫ y : EuclideanSpace ℝ (Fin m),
          |smoothBoundaryValue (squaredCutoff η).toFun y|)≤
            R^m*volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) ∧
        (∀ i : Fin (m+1),(∫ y : EuclideanSpace ℝ (Fin m),
          |smoothBoundaryValue (nativeCutoffDerivativeProduct η i).toFun y|)≤
            (D1/(R-r))*R^m*volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1)) := by
  obtain ⟨D1,D2,hD1,hD2,hcut⟩ :=
    exists_ball_cutoffs_with_second_bounds_and_flat_normal_zero (n := m+1)
  refine ⟨D1,D2,hD1,hD2,?_⟩
  intro z r R hr hrR
  obtain ⟨η,hsupp,hcore,hrange,hfirst,hsecond,hflat⟩ :=
    hcut (joinTangentialNormal (z,0)) r R hr hrR
  have hη : ∀ x,|η.toFun x|≤1 := fun x => by
    rw [abs_of_nonneg (hrange x).1]
    exact (hrange x).2
  have hgap : 0≤D1/(R-r) := div_nonneg hD1.le (sub_pos.mpr hrR).le
  have hvol := euclidean_boundary_ball_real_volume z R (hr.trans hrR)
  refine ⟨η,hsupp,hcore,hrange,hfirst,hsecond,?_,?_,?_⟩
  · intro y
    apply hflat (Fin.last m)
    · exact joinTangentialNormal_last (z,0)
    · exact joinTangentialNormal_last (y,0)
  · have hh := halfspace_boundary_squaredCutoff_L1_bound η z R hsupp hη
    rwa [hvol] at hh
  · intro i
    have hh := halfspace_boundary_cutoffDerivativeProduct_L1_bound η z R (D1/(R-r))
      hgap hsupp hη hfirst i
    rw [hvol] at hh
    simpa only [mul_assoc] using hh

end WeightedCalderon.CriticalRegularity
