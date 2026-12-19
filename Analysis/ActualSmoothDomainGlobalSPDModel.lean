module
public import CompactSmoothMetricExtension
public import NativeMatrixGradientForm
/-! The original smooth SPD field near the ENTIRE closed domain gives
ONE genuinely global smooth SPD model, preserving the SAME native
coefficient classes and agreement on an open neighbourhood.
The accepted compact metric cutoff extension and real native AE
readings are reused with attribution. No model certificate is an input.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_smooth_domain_global_SPD_model
    {n : ℕ} (D : SmoothBoundedDomain n)
    (O : Set (Space n)) (hO : IsOpen O)
    (hClosed : closure (D.carrier : Set (Space n))⊆O)
    (a : CalderonN.MetricField n) (ha : CalderonN.SmoothMetric O a)
    (B : Fin n → Fin n → DerivLp n ∞ (D.carrier : Set (Space n)))
    (hB : ∀ i j,(B i j : Space n → ℝ)
      =ᵐ[domainMeasure n (D.carrier : Set (Space n))] (fun x => a x i j)) :
    ∃ (V : Set (Space n)) (G : CalderonN.MetricField n),
      IsOpen V ∧ closure (D.carrier : Set (Space n))⊆V ∧ V⊆O ∧
      CalderonN.SmoothMetric univ G ∧ EqOn G a V ∧
      ∀ i j,(B i j : Space n → ℝ)
        =ᵐ[domainMeasure n (D.carrier : Set (Space n))] (fun x => G x i j) := by
  obtain ⟨V,G,hV,hKV,hVO,hG,hEq⟩ :=
    WeightedCalderon.ConductivityMetric.exists_global_smoothMetric_near_compact
      O hO a ha (closure (D.carrier : Set (Space n))) D.bounded.isCompact_closure hClosed
  refine ⟨V,G,hV,hKV,hVO,hG,hEq,?_⟩
  intro i j
  filter_upwards [hB i j,ae_restrict_mem D.carrier.isOpen.measurableSet] with x hbx hxD
  exact hbx.trans (congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j)
    (hEq (hKV (subset_closure hxD)))).symm

end WeightedCalderon.CriticalRegularity
