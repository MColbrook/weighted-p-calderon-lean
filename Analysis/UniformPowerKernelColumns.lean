module
public import NewtonianKernelMatrixCorrection
public import NewtonianDominatedColumns
import Mathlib.Tactic

/-! True fixed-column measurability and uniform compact L1 mass from a
continuous off-diagonal reading and actual inverse-power cap. Every column
is proved separately by punctured continuity and atomlessness; no column
property is inferred from joint L1. New assembly Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric TopologicalSpace CalderonN
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem offDiagonal_fixed_column_aestronglyMeasurable
    (S B : Set E) (hB : MeasurableSet B) (hBS : B⊆S)
    (G : E×E → ℝ) (hG : ContinuousOn G (OffDiagonal S))
    (q : E) (hq : q∈B) :
    AEStronglyMeasurable (fun x => G (x,q)) (volume.restrict B) := by
  have hGrow : ContinuousOn (fun x : E => G (x,q)) (B\{q}) :=
    hG.comp (continuous_id.prodMk continuous_const).continuousOn (by
      intro x hx
      exact ⟨hBS hx.1,hBS hq,fun h => hx.2 (mem_singleton_iff.mpr h)⟩)
  exact punctured_continuous_aestronglyMeasurable B hB q (fun x => G (x,q)) hGrow

theorem exists_uniform_power_kernel_column_mass
    (hn : 1≤n) (k : ℕ) (hk : k<n)
    (S : Set E) (R : ℝ) (hR : 0≤R)
    (hBS : closedBall (0 : E) R⊆S)
    (G : E×E → ℝ) (hG : ContinuousOn G (OffDiagonal S))
    (Cg : ℝ) (hCg : 0≤Cg)
    (hGPow : ∀ x∈closedBall (0 : E) R,∀ q∈closedBall (0 : E) R,x≠q →
      |G (x,q)|≤Cg/dist x q^k) :
    ∃ I≥0,∀ q∈closedBall (0 : E) R,
      IntegrableOn (fun x => G (x,q)) (closedBall (0 : E) R) ∧
      (∫ x in closedBall (0 : E) R,‖G (x,q)‖)≤Cg*I := by
  obtain ⟨I,hI,hMass⟩ := exists_uniform_inverse_distance_closedBall_mass hn k hk R hR
  refine ⟨I,hI,?_⟩
  intro q hq
  have hMeas := offDiagonal_fixed_column_aestronglyMeasurable S
    (closedBall (0 : E) R) measurableSet_closedBall hBS G hG q hq
  have hInt := power_dominated_measurable_load_integrableOn_closedBall
    hn k hk R hR q hq (fun x => G (x,q)) hMeas Cg hCg
    (fun x hx hxq => hGPow x hx q hq hxq)
  refine ⟨hInt,?_⟩
  calc
    _ ≤∫ x in closedBall (0 : E) R,Cg*((dist x q)^k)⁻¹ := by
      apply integral_mono_ae hInt.norm (((hMass q hq).1).const_mul Cg)
      filter_upwards [self_mem_ae_restrict measurableSet_closedBall,
        ae_restrict_of_ae (volume.ae_ne q)] with x hx hxq
      simpa only [Real.norm_eq_abs,div_eq_mul_inv] using hGPow x hx q hq hxq
    _ =Cg*(∫ x in closedBall (0 : E) R,((dist x q)^k)⁻¹) := integral_const_mul _ _
    _ ≤Cg*I := mul_le_mul_of_nonneg_left (hMass q hq).2 hCg

end WeightedCalderon.DistributionRegularity
