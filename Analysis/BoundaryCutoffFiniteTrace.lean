module
public import BoundaryLiftCutoffProduct

/-! Actual physical fractional cutoffs respect true frontier equality
and finite smooth partitions on the boundary support of a cutoff.
These are identities on EVERY genuine physical H1/2 datum, proved from
actual surface L2 representatives and injectivity; no classical boundary
value of an arbitrary datum or trace-decomposition certificate is used.
New Codex AI assembly, retaining attribution to the
actual geometric trace, compact surface multiplier and Mathlib Lp maps. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

 theorem physicalBoundaryCutoff_eq_of_frontier_eq
    (D : SmoothBoundedDomain (m+1)) (χ ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (heq : EqOn χ.toFun ρ.toFun (frontier (D.carrier : Set (Space (m+1))))) :
    physicalBoundaryCutoff D χ.toFun χ.contDiff χ.hasCompactSupport=
      physicalBoundaryCutoff D ρ.toFun ρ.contDiff ρ.hasCompactSupport := by
  apply ContinuousLinearMap.ext
  intro F
  apply physicalBoundaryValueTwo_injective D
  rw [physicalBoundaryCutoff_value,physicalBoundaryCutoff_value]
  apply Lp.ext
  have hfront : ∀ᵐ x ∂SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure
      (D.carrier : Set (Space (m+1))),x∈frontier (D.carrier : Set (Space (m+1))) :=
    ae_restrict_mem isClosed_frontier.measurableSet
  filter_upwards [compactSurfaceMultiplier_apply_ae D χ.toFun χ.contDiff.continuous χ.hasCompactSupport
    (physicalBoundaryValueTwo D F),compactSurfaceMultiplier_apply_ae D ρ.toFun ρ.contDiff.continuous
    ρ.hasCompactSupport (physicalBoundaryValueTwo D F),hfront] with x hχ hρ hx
  rw [hχ,hρ,heq hx]

 theorem physicalBoundaryCutoff_finite_partition
    (D : SmoothBoundedDomain (m+1)) (N : ℕ)
    (η : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (χ : Fin N → 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hsum : ∀ x∈frontier (D.carrier : Set (Space (m+1)))∩tsupport η.toFun,
      ∑ i,(χ i).toFun x=1) :
    physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport=
      ∑ i,physicalBoundaryCutoff D (TestFunction.mul η (χ i)).toFun
        (TestFunction.mul η (χ i)).contDiff (TestFunction.mul η (χ i)).hasCompactSupport := by
  classical
  apply ContinuousLinearMap.ext
  intro F
  apply physicalBoundaryValueTwo_injective D
  simp only [ContinuousLinearMap.sum_apply,map_sum,physicalBoundaryCutoff_value]
  let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
  let value := physicalBoundaryValueTwo D F
  let M (i : Fin N) : Lp ℝ 2 ν := compactSurfaceMultiplier D (TestFunction.mul η (χ i)).toFun
    (TestFunction.mul η (χ i)).contDiff.continuous (TestFunction.mul η (χ i)).hasCompactSupport value
  change compactSurfaceMultiplier D η.toFun η.contDiff.continuous η.hasCompactSupport value=∑ i,M i
  apply Lp.ext
  have hfront : ∀ᵐ x ∂ν,x∈frontier (D.carrier : Set (Space (m+1))) :=
    ae_restrict_mem isClosed_frontier.measurableSet
  have hMi : ∀ᵐ x ∂ν,∀ i : Fin N,
      M i x=(TestFunction.mul η (χ i)).toFun x*value x :=
    ae_all_iff.mpr (fun i => compactSurfaceMultiplier_apply_ae D (TestFunction.mul η (χ i)).toFun
      (TestFunction.mul η (χ i)).contDiff.continuous (TestFunction.mul η (χ i)).hasCompactSupport value)
  have hsumAe : (((∑ i,M i : Lp ℝ 2 ν)) : Space (m+1) → ℝ) =ᵐ[ν]
      fun x => ∑ i,M i x := by
    simpa using Lp.coeFn_fun_finsetSum Finset.univ M
  filter_upwards [compactSurfaceMultiplier_apply_ae D η.toFun η.contDiff.continuous η.hasCompactSupport value,
    hMi,hsumAe,hfront] with x hη hMx hsumx hx
  rw [hη,hsumx]
  simp_rw [hMx]
  change η.toFun x*value x=∑ i,(η.toFun x*(χ i).toFun x)*value x
  rw [← Finset.sum_mul,← Finset.mul_sum]
  by_cases hz : η.toFun x=0
  · simp only [hz,zero_mul]
  · rw [hsum x ⟨hx,subset_tsupport η.toFun hz⟩,mul_one]

end WeightedCalderon.GreenSource
