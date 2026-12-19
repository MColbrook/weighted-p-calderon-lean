module
public import ActualNativeChartH2FluxIdentification
/-! Actual almost-everywhere inverse-chart transport, restricted to the true
physical-domain chart. This permits reading an original Lp source through the
chart inverse without asserting pointwise equality of arbitrary Lp values.
The physical side relation and genuine quasi-measure-preserving inverse
are used explicitly. PDEAtlas/Mathlib change of variables reused; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem actual_native_chart_inverse_target_ae_transport
    {n : ℕ} [Fact (0<n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin hΩ.N)
    {V : Type*} (F f : EuclideanSpace ℝ (Fin n) → V)
    (hF : F=ᵐ[domainMeasure n Ω] f) :
    ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y∈(hΩ.chart a).target →
      F ((hΩ.chart a).symm y)=f ((hΩ.chart a).symm y) := by
  let E := SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a
  have hSource : E.source⊆Ω := fun _ hx => hx.2
  have hLocal : (fun y => F (E.symm y))=ᵐ[domainMeasure n E.target]
      fun y => f (E.symm y) :=
    (quasiMeasurePreserving_partialHomeomorph (E := E.symm)
      (hΩ.chart_symm_contDiff a) (hΩ.chart_contDiff a)).ae_eq_comp
        (ae_restrict_of_ae_restrict_of_subset hSource hF)
  have hImp := (ae_restrict_iff' E.open_target.measurableSet).mp hLocal
  filter_upwards [ae_restrict_of_ae hImp,
    ae_restrict_mem (HalfSpace.isOpen_upper n).measurableSet] with y hy hyU hyT
  apply hy
  rw [SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ_target_eq_target_inter_upper]
  exact ⟨hyT,hyU⟩

end WeightedCalderon.CriticalRegularity
