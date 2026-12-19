module
public import SmoothBoundaryLiftEquation
public import NativeLpNestedCutoff

/-! True cutoff locality of the constructed smooth-matrix boundary load.
Its actual AE support follows from the literal compact negative-divergence
forcing. A true cutoff equal to one on that support fixes the L2 source
and is absorbed in all load products, including actual H10 graph cutoffs.
No support, load or graph-equality certificate is introduced.
New Codex AI assembly, reusing actual compact
forcing and attributed native cutoff/Lp product representatives. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

 theorem matrixBoundaryForcingLp_cutoff_eq_self
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G)
    (btest ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (N : Set (Space (m+1))) (hψone : EqOn ψ.toFun (fun _ => 1) N)
    (hb : tsupport btest.toFun ⊆ N) :
    mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ)
      (matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG btest)=
      matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG btest := by
  apply Lp.ext
  filter_upwards [mulLpLeft_apply_ae (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ)
      (matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG btest),
    testFunctionLpTop_apply_ae (Ω := (D.carrier : Set (Space (m+1)))) ψ,
    matrixBoundaryForcingLp_supported D G hG btest N hb] with x hm hψx hFx
  rw [hm,hψx]
  by_cases hx : x∈N
  · rw [hψone hx,one_mul]
  · rw [hFx hx,mul_zero]

 theorem matrixBoundaryLoad_absorbs_cutoff
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G)
    (atest ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (N : Set (Space (m+1))) (hψone : EqOn ψ.toFun (fun _ => 1) N)
    (ha : tsupport atest.toFun ⊆ N) (q : Space (m+1) → ℝ) :
    (fun x => matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG atest x*(ψ.toFun x*q x))
      =ᵐ[domainMeasure D.carrier]
        fun x => matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG atest x*q x := by
  filter_upwards [matrixBoundaryForcingLp_supported D G hG atest N ha] with x hFx
  by_cases hx : x∈N
  · rw [hψone hx,one_mul]
  · rw [hFx hx,zero_mul,zero_mul]

 theorem matrixBoundaryLoad_cutoffH10_product
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G)
    (atest ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (N : Set (Space (m+1))) (hψone : EqOn ψ.toFun (fun _ => 1) N)
    (ha : tsupport atest.toFun ⊆ N) (u : H¹₀((D.carrier : Set (Space (m+1))))) :
    (fun x => matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG atest x*
      baseCoordCLM (cutoffH10 D.carrier.isOpen ψ u) x)
      =ᵐ[domainMeasure D.carrier]
        fun x => matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG atest x*baseCoordCLM u x := by
  have hcut : (fun x => matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG atest x*
      baseCoordCLM (cutoffH10 D.carrier.isOpen ψ u) x)
      =ᵐ[domainMeasure D.carrier]
        fun x => matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG atest x*(ψ.toFun x*baseCoordCLM u x) := by
    filter_upwards [cutoffCLM_base_apply_ae ψ u.val] with x hx
    change baseCoordCLM (cutoffH10 D.carrier.isOpen ψ u) x=ψ.toFun x*baseCoordCLM u x at hx
    rw [hx]
  exact hcut.trans (matrixBoundaryLoad_absorbs_cutoff D G hG atest ψ N hψone ha _)

end WeightedCalderon.GreenSource
