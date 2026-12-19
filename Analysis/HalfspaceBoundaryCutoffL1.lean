module

public import HalfspaceBoundaryMeasureBudget
public import HalfspaceSecondOrderCutoffs

/-! Genuine boundary L1 budgets for the actual compact cutoff and its
derivative products. The real flat isometry transfers the given physical
ball support to the true boundary ball. Actual smooth compact traces are
integrable; their real pointwise caps yield the literal L1 estimate.
No supplied surface measure, boundary norm or radius estimate is assumed.
The radius-power formula is the actual Lebesgue/Haar identity.
Reuse attributed flat geometry, compact trace and Bochner proofs.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

theorem halfspace_boundary_test_L1_bound {m : ℕ}
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (z : EuclideanSpace ℝ (Fin m)) (R B : ℝ) (hB : 0≤B)
    (hsupp : tsupport η.toFun⊆ball (joinTangentialNormal (z,0)) R)
    (hbound : ∀ x,|η.toFun x|≤B) :
    (∫ y : EuclideanSpace ℝ (Fin m),|smoothBoundaryValue η.toFun y|)≤
      B*volume.real (ball z R) := by
  let g := smoothBoundaryValue η.toFun
  have hg : Integrable g :=
    (smoothBoundaryValue_continuous η.contDiff.continuous).integrable_of_hasCompactSupport
      (smoothBoundaryValue_hasCompactSupport η.hasCompactSupport)
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin m))) (ball z R)<∞ :=
    lt_of_le_of_lt (measure_mono ball_subset_closedBall)
      ((isCompact_closedBall z R).measure_lt_top)
  apply integral_abs_le_bound_mul_real_measure_of_support volume g hg (ball z R) B hB hvol
  · intro y hy
    exact hbound _
  · intro y hy
    change η.toFun (joinTangentialNormal (y,0))=0
    by_contra hne
    have hh := hsupp (subset_tsupport η.toFun hne)
    apply hy
    simpa only [mem_ball,halfspace_flat_boundary_dist] using hh

private theorem squaredCutoff_tsupport_subset {n : ℕ}
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) :
    tsupport (squaredCutoff η).toFun⊆tsupport η.toFun := by
  apply closure_minimal ?_ isClosed_closure
  intro x hx
  apply subset_tsupport η.toFun
  intro hz
  apply hx
  change η.toFun x*η.toFun x=0
  rw [hz,zero_mul]

private theorem cutoffDerivativeProduct_tsupport_subset {n : ℕ}
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (i : Fin n) :
    tsupport (nativeCutoffDerivativeProduct η i).toFun⊆tsupport η.toFun := by
  apply closure_minimal ?_ isClosed_closure
  intro x hx
  apply subset_tsupport η.toFun
  intro hz
  apply hx
  change η.toFun x*PDE.partialDeriv i η.toFun x=0
  rw [hz,zero_mul]

theorem halfspace_boundary_squaredCutoff_L1_bound {m : ℕ}
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (z : EuclideanSpace ℝ (Fin m)) (R : ℝ)
    (hsupp : tsupport η.toFun⊆ball (joinTangentialNormal (z,0)) R)
    (hη : ∀ x,|η.toFun x|≤1) :
    (∫ y : EuclideanSpace ℝ (Fin m),
      |smoothBoundaryValue (squaredCutoff η).toFun y|)≤volume.real (ball z R) := by
  have hh := halfspace_boundary_test_L1_bound (squaredCutoff η) z R 1 (by norm_num)
    ((squaredCutoff_tsupport_subset η).trans hsupp) (fun x => by
      change |η.toFun x*η.toFun x|≤1
      rw [abs_mul]
      exact (mul_le_mul (hη x) (hη x) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  simpa only [one_mul] using hh

theorem halfspace_boundary_cutoffDerivativeProduct_L1_bound {m : ℕ}
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (z : EuclideanSpace ℝ (Fin m)) (R K : ℝ) (hK : 0≤K)
    (hsupp : tsupport η.toFun⊆ball (joinTangentialNormal (z,0)) R)
    (hη : ∀ x,|η.toFun x|≤1)
    (hD : ∀ (i : Fin (m+1)) x,|PDE.partialDeriv i η.toFun x|≤K)
    (i : Fin (m+1)) :
    (∫ y : EuclideanSpace ℝ (Fin m),
      |smoothBoundaryValue (nativeCutoffDerivativeProduct η i).toFun y|)≤
        K*volume.real (ball z R) := by
  apply halfspace_boundary_test_L1_bound (nativeCutoffDerivativeProduct η i) z R K hK
    ((cutoffDerivativeProduct_tsupport_subset η i).trans hsupp)
  intro x
  change |η.toFun x*PDE.partialDeriv i η.toFun x|≤K
  rw [abs_mul]
  exact (mul_le_mul (hη x) (hD i x) (abs_nonneg _) zero_le_one).trans_eq (one_mul K)

end WeightedCalderon.CriticalRegularity
