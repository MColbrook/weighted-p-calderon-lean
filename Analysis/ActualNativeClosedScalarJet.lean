module
public import NativeContinuousGradientClassicalScalar
public import ActualLocalLinearTangentialCommutator
import Mathlib.Tactic
/-! Actual closed continuous readings of native H1/H2 rows have their
TRUE interior derivatives. Real Tietze extensions are only auxiliary
continuous fields; weak-to-classical mollification proves the actual
derivative identities. No C1/C2 or derivative certificate is assumed.
Pinned Mathlib real Euclidean/Tietze and PDEAtlas weak differentiation,
plus attributed reviewed project assemblies, are reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev InnerProductSpace Topology
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_innerSL_coordinate_sum {n : ℕ} (g : Fin n → ℝ) :
    innerSL ℝ (WithLp.toLp 2 g)=
      ∑ i : Fin n,g i •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
  ext v
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,mul_comm]

theorem actual_native_H1_classical_of_closed_readings
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (U : H1SpaceOn n Ω)
    (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hv : ContinuousOn v (closure Ω))
    (hG : ∀ i,ContinuousOn (G i) (closure Ω))
    (hRep : v =ᵐ[domainMeasure n Ω] wkpBaseCoordinateCLM U)
    (hGrad : ∀ i,G i =ᵐ[domainMeasure n Ω]
      wkpCoordinateCLM (singleDerivIndex n i) U) :
    ContDiffOn ℝ 1 v Ω ∧
      ∀ x∈Ω,HasFDerivAt v
        (∑ i : Fin n,G i x •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
  classical
  obtain ⟨w,hw,hRead⟩ :=
    exists_actual_continuous_real_extension (closure Ω) isClosed_closure v hv
  have hExt (i : Fin n) :=
    exists_actual_continuous_real_extension (closure Ω) isClosed_closure (G i) (hG i)
  choose Ge hGe hGeRead using hExt
  have hwRep : w =ᵐ[domainMeasure n Ω] wkpBaseCoordinateCLM U := by
    filter_upwards [hRep,ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
    exact (hRead (subset_closure hxΩ)).trans hx
  have hGeRep (i : Fin n) : Ge i =ᵐ[domainMeasure n Ω]
      wkpCoordinateCLM (singleDerivIndex n i) U := by
    filter_upwards [hGrad i,ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
    exact (hGeRead i (subset_closure hxΩ)).trans hx
  have hNative := actual_native_scalar_classical_of_continuous_representatives
    hΩ U w Ge hw hGe hwRep hGeRep
  refine ⟨hNative.1.congr (fun x hx => (hRead (subset_closure hx)).symm),?_⟩
  intro x hx
  have hd := hNative.2 x hx
  have hTuple : WithLp.toLp 2 (fun i => Ge i x)=WithLp.toLp 2 (fun i => G i x) :=
    congrArg (WithLp.toLp 2) (funext (fun i => hGeRead i (subset_closure hx)))
  rw [hTuple,actual_innerSL_coordinate_sum] at hd
  have heq : v =ᶠ[𝓝 x] w := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact (hRead (subset_closure hy)).symm
  exact hd.congr_of_eventuallyEq heq

theorem actual_native_H2_closed_gradient_derivative
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (U : WkpSpaceOn n 2 2 Ω)
    (G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (H : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hGC : ∀ i,ContinuousOn (G i) (closure Ω))
    (hHC : ∀ i j,ContinuousOn (H i j) (closure Ω))
    (hGRead : ∀ i,G i =ᵐ[domainMeasure n Ω]
      wkpCoordinateCLM (singleDerivIndex n i) (lowerOrderCLM (by omega : 1≤2) U))
    (hHRead : ∀ i j,H i j =ᵐ[domainMeasure n Ω]
      wkpCoordinateCLM (singleDerivIndex n j) (h2FirstDerivativeFamily U i)) :
    ∀ i,ContDiffOn ℝ 1 (G i) Ω ∧
      ∀ x∈Ω,HasFDerivAt (G i)
        (∑ j : Fin n,H i j x •
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
  intro i
  apply actual_native_H1_classical_of_closed_readings hΩ (h2FirstDerivativeFamily U i)
    (G i) (H i) (hGC i) (hHC i)
  · simpa only [h2FirstDerivativeFamily_base] using! hGRead i
  · exact hHRead i

end WeightedCalderon.CriticalRegularity
