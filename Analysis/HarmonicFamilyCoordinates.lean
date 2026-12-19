module

public import SourceChartSecondJetRange
public import CompactKernelLocalMetricPullback

/-! A genuine smooth chart whose actual components are actual harmonic
members of a linear scalar family is a true harmonic coordinate chart.
Every member of the same family remains harmonic for the true pulled metric.
This abstracts the already checked compact-source chart proof without
changing that accepted proof. It applies to actual finite Green poles.
Reuse: root's actual compact-source reconstruction and attributed pinned
BSD-3-Clause OpenAICalderon metric/Laplace covariance. Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter Set TopologicalSpace
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem harmonic_source_family_chart
    {T : Type*} [AddCommGroup T] [Module ℝ T]
    {U : Set Y} (hU : IsOpen U)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric U g)
    (u : T →ₗ[ℝ] (Y → ℝ)) (hu : ∀ a,CalderonN.Harmonic U g (u a))
    (c : Fin (m+1) → T) (e : OpenPartialHomeomorph Y Y)
    (heU : e.source ⊆ U)
    (hEq : ∀ x ∈ e.source,∀ i,e x i = u (c i) x)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target) :
    CalderonN.SmoothMetric e.target (CalderonN.pullbackMetric g e.symm) ∧
    CalderonN.HarmonicCoordinates e.target (CalderonN.pullbackMetric g e.symm) ∧
    (∀ a,CalderonN.Harmonic e.target (CalderonN.pullbackMetric g e.symm)
      (u a ∘ e.symm)) := by
  have hgs : CalderonN.SmoothMetric e.source g :=
    ⟨fun i j => (hg.1 i j).mono heU,fun x hx => hg.2 x (heU hx)⟩
  have hJac : ∀ x ∈ e.target,(CalderonN.coordinateJacobian e.symm x).det ≠ 0 :=
    fun x hx => CalderonN.coordinateJacobian_det_ne_zero
      (fderiv_bijective_of_smooth_local_chart hes he hx)
  have hMetric := smoothMetric_pullbackMetric_of_contDiffOn
    e.open_target hg hes (fun x hx => heU (e.map_target hx)) hJac
  have hSource (a : T) : CalderonN.Harmonic e.target
      (CalderonN.pullbackMetric g e.symm) (u a ∘ e.symm) := by
    have hs : CalderonN.Harmonic e.source g (u a) :=
      ⟨(hu a).1.mono heU,fun x hx => (hu a).2 x (heU hx)⟩
    exact WeightedCalderon.ConductivityMetric.harmonic_pullback_of_contDiffOn
      e.open_source e.open_target g hgs e.symm hes
      (fun x hx => e.map_target hx) hJac _ hs
  refine ⟨hMetric,?_,hSource⟩
  intro i
  have hi := hSource (c i)
  have hCoord : EqOn (fun x : Y => x i) (u (c i) ∘ e.symm) e.target := by
    intro x hx
    have h := hEq (e.symm x) (e.map_target hx) i
    rwa [e.right_inv hx] at h
  exact ⟨hi.1.congr hCoord,fun x hx =>
    (CalderonN.laplace_congrOn e.open_target (fun _ _ => rfl) hCoord hx).trans
      (hi.2 x hx)⟩

end WeightedCalderon.GreenSource
end
