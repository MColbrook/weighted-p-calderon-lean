module
public import ChartSourceAEBounds

/-! Actual physical-domain first log budgets transported through the true
inverse chart. Only actual upper-halfspace target points are used, via
the proved chartOnOmega quasi-measure-preserving map; no boundary values
or coefficient extension budget is inferred. Codex AI; attributed
actual_inverse_chart_source_predicate_ae and Mathlib restricted AE. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem actual_inverse_chart_first_log_budget_ae
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hKt : K ⊆ (A.chart a).target)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (J0 J1 : ℝ)
    (hb0 : ∀ x ∈ Ω,|b x| ≤ J0)
    (hb1 : ∀ x ∈ Ω,‖gradient b x‖ ≤ J1) :
    ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ K →
      |b ((A.chart a).symm y)| ≤ J0 ∧
        ‖gradient b ((A.chart a).symm y)‖ ≤ J1 := by
  have hP : ∀ᵐ x ∂domainMeasure n Ω,
      |b x| ≤ J0 ∧ ‖gradient b x‖ ≤ J1 :=
    (ae_restrict_mem A.isOpen.measurableSet).mono
      (fun x hx => ⟨hb0 x hx,hb1 x hx⟩)
  have ht := actual_inverse_chart_source_predicate_ae A a
    (fun x => |b x| ≤ J0 ∧ ‖gradient b x‖ ≤ J1) hP
  exact ht.mono (fun y hy hK => hy (hKt hK))

end WeightedCalderon.CriticalRegularity
