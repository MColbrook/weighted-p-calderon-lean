module
public import BoundaryLoadCutoffLocality
public import WindowInverseDifferenceKernel
public import SingularInverseDifferenceKernel

/-! True load localization of the SAME canonical weighted/SPD and
singular/SPD inverse differences. The constructed negative-divergence
loads are fixed by genuine plateau cutoffs, and actual cutoff-state base
identities identify the load products with the original canonical inverse
difference. No inverse matching/readout or support certificate is supplied.
New Codex AI assembly, reusing actual canonical
source cutoff representatives and same-cutoff inverse-difference proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev Distributions ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier,0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier,γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  C hp hC γ a hγm hγnonneg hγC ha
local notation "etest" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha
local notation "edense" => testEmbedding_denseRange D C hp hC γ a hγm hγnonneg hγC ha
local notation "Y" => DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))

 theorem windowSPDCutoffDifference_boundary_load_localization
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier,I (etest φ)=testRestriction D V hV φ)
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hχ : tsupport χ.toFun ⊆ V)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    {α : ℝ} (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hχψ : ∀ x ∈ tsupport ψ.toFun,χ.toFun x=1)
    (N : Set (Space (m+1))) (hψone : EqOn ψ.toFun (fun _ => 1) N)
    (atest btest : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (haN : tsupport atest.toFun ⊆ N) (hbN : tsupport btest.toFun ⊆ N) :
    let F := matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG
    let R := windowSPDCutoffDifference D C hp hC γ a hγm hγnonneg hγC ha V hV I hi χ hχ G hG hA
    let T := windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha V I
    let S := matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
      (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
    let MF := mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ) (F btest)
    (fun x => F atest x*baseCoordCLM (cutoffH10 D.carrier.isOpen ψ (R MF)) x)
      =ᵐ[domainMeasure D.carrier]
        fun x => F atest x*(wkpBaseCoordinateCLM (I (T (F btest))) x-baseCoordCLM (S (F btest)) x) := by
  let F := matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG
  let R := windowSPDCutoffDifference D C hp hC γ a hγm hγnonneg hγC ha V hV I hi χ hχ G hG hA
  have hMF := matrixBoundaryForcingLp_cutoff_eq_self D G hG btest ψ N hψone hbN
  have hr := windowSPDCutoffDifference_smaller_readout D C hp hC γ a hγm hγnonneg hγC ha
    V hV I hi χ hχ G hG hA ψ hχψ (F btest)
  dsimp only at hr ⊢
  rw [hMF] at hr ⊢
  filter_upwards [hr,cutoffCLM_base_apply_ae ψ (R (F btest)).val,
    matrixBoundaryForcingLp_supported D G hG atest N haN] with x hx hc hFx
  change baseCoordCLM (cutoffH10 D.carrier.isOpen ψ (R (F btest))) x=ψ.toFun x*baseCoordCLM (R (F btest)) x at hc
  by_cases hn : x∈N
  · rw [hc,hx,hψone hn,one_mul]
  · rw [hFx hn,zero_mul,zero_mul]

end WeightedCalderon.SuperquadraticSource

namespace WeightedCalderon.SingularSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev Distributions ContDiff Topology
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
local notation "Y" => DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))

 theorem singularSPDCutoffDifference_boundary_load_localization
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    {α : ℝ} (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hχψ : ∀ x ∈ tsupport ψ.toFun,χ.toFun x=1)
    (N : Set (Space (m+1))) (hψone : EqOn ψ.toFun (fun _ => 1) N)
    (atest btest : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (haN : tsupport atest.toFun ⊆ N) (hbN : tsupport btest.toFun ⊆ N) :
    let F := matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG
    let R := singularSPDCutoffDifference D hp hp2 γ a hγ ha χ G hG hA
    let S1 := actualSingularSource D hp hp2 γ a hγ ha
    let S0 := matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
      (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
    let MF := mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ) (F btest)
    (fun x => F atest x*baseCoordCLM (cutoffH10 D.carrier.isOpen ψ (R MF)) x)
      =ᵐ[domainMeasure D.carrier]
        fun x => F atest x*(baseCoordCLM (S1 (F btest)) x-baseCoordCLM (S0 (F btest)) x) := by
  let F := matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG
  let R := singularSPDCutoffDifference D hp hp2 γ a hγ ha χ G hG hA
  have hMF := matrixBoundaryForcingLp_cutoff_eq_self D G hG btest ψ N hψone hbN
  have hr := singularSPDCutoffDifference_smaller_readout D hp hp2 γ a hγ ha χ G hG hA ψ hχψ (F btest)
  dsimp only at hr ⊢
  rw [hMF] at hr ⊢
  filter_upwards [hr,cutoffCLM_base_apply_ae ψ (R (F btest)).val,
    matrixBoundaryForcingLp_supported D G hG atest N haN] with x hx hc hFx
  change baseCoordCLM (cutoffH10 D.carrier.isOpen ψ (R (F btest))) x=ψ.toFun x*baseCoordCLM (R (F btest)) x at hc
  by_cases hn : x∈N
  · rw [hc,hx,hψone hn,one_mul]
  · rw [hFx hn,zero_mul,zero_mul]

end WeightedCalderon.SingularSource
