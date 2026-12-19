module

public import SmoothSecondJetRealizationAtPoint

/-! Full actual harmonic second-jet realizability is invariant under a genuine
smooth local chart. Every target jet is realized by a global smooth function;
its actual composition is extended by a supported smooth germ, the proved
local Laplace covariance gives the true original harmonic jet, and the original
source range realizes that jet. The actual second derivative chain rule then
transports it back. No chart-jet range conclusion is supplied as a premise.
The generic original range premise is discharged by actual Green sources in
applications. Reuses pinned BSD-3-Clause OpenAICalderon source-jet calculus,
PDEAtlas's Apache-2.0 actual compact smooth extension, and the separately
proved local covariance and second-jet composition results.
Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter Set TopologicalSpace
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem exists_source_secondJet_in_smooth_chart
    {S : Type*} [AddCommGroup S] [Module ℝ S]
    {Ω : Set Y} (hΩ : IsOpen Ω)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric Ω g)
    (u : S →ₗ[ℝ] (Y → ℝ)) (hu : ∀ a, ContDiffOn ℝ ∞ (u a) Ω)
    (e : OpenPartialHomeomorph Y Y) (heΩ : e.source ⊆ Ω)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {P : Y} (hP : P ∈ e.source)
    (hRange : (CalderonPatch.sourceSecondJet hΩ (heΩ hP) u hu).range =
      (CalderonPatch.laplaceOnSecondJet g P).ker)
    (v : CalderonPatch.ScalarSecondJet (m+1))
    (hv : CalderonPatch.laplaceOnSecondJet (CalderonN.pullbackMetric g e.symm) (e P) v = 0) :
    ∃ a : S, CalderonPatch.smoothSecondJet e.open_target (e.map_source hP)
      (u a ∘ e.symm) ((hu a).comp hes (fun x hx => heΩ (e.map_target hx))) = v := by
  let z := e P
  have hz : z ∈ e.target := e.map_source hP
  let g' := CalderonN.pullbackMetric g e.symm
  obtain ⟨q,hq,hqjet⟩ := exists_global_smooth_secondJet_at_point e.open_target hz v
  have hZeroq : CalderonN.laplace g' q z = 0 := by
    rw [← CalderonPatch.smoothSecondJet_laplace e.open_target hz g' q hq.contDiffOn,
      hqjet]
    exact hv
  let w : Y → ℝ := q ∘ e
  have hw : ContDiffOn ℝ ∞ w e.source :=
    hq.contDiffOn.comp he (fun _ _ => mem_univ _)
  have hgs : CalderonN.SmoothMetric e.source g :=
    ⟨fun i j => (hg.1 i j).mono heΩ,fun x hx => hg.2 x (heΩ hx)⟩
  have hJac : (CalderonN.coordinateJacobian e.symm z).det ≠ 0 :=
    CalderonN.coordinateJacobian_det_ne_zero
      (fderiv_bijective_of_smooth_local_chart hes he hz)
  have hCov := WeightedCalderon.ConductivityMetric.laplace_pullbackMetric_of_contDiffOn
    e.open_source e.open_target g hgs e.symm hes
      (fun x hx => e.map_target hx) w hw z hz hJac
  have hEqTarget : EqOn (w ∘ e.symm) q e.target := by
    intro x hx
    change q (e (e.symm x)) = q x
    rw [e.right_inv hx]
  have hZeroW : CalderonN.laplace g w P = 0 := by
    calc
      _ = CalderonN.laplace g' (w ∘ e.symm) z := by
        simpa only [z,e.left_inv hP] using hCov.symm
      _ = CalderonN.laplace g' q z :=
        CalderonN.laplace_congrOn e.open_target (fun _ _ => rfl) hEqTarget hz
      _ = 0 := hZeroq
  have hwTop : ContDiffOn ℝ (⊤ : ℕ∞) w e.source := hw
  obtain ⟨r,hr,_,hwr⟩ :=
    hwTop.exists_contDiff_compactSupport_eventuallyEq e.open_source hP
  have hZeroR : CalderonN.laplace g r P = 0 :=
    (WeightedCalderon.ConductivityMetric.laplace_congr_germs g g w r P
      Filter.EventuallyEq.rfl hwr).symm.trans hZeroW
  have hKer : CalderonPatch.smoothSecondJet hΩ (heΩ hP) r hr.contDiffOn ∈
      (CalderonPatch.laplaceOnSecondJet g P).ker :=
    LinearMap.mem_ker.mpr
      ((CalderonPatch.smoothSecondJet_laplace hΩ (heΩ hP) g r hr.contDiffOn).trans hZeroR)
  obtain ⟨a,ha⟩ := LinearMap.mem_range.mp (hRange.symm ▸ hKer)
  rw [CalderonPatch.sourceSecondJet_apply] at ha
  have hPhys : CalderonPatch.smoothSecondJet e.open_source hP (u a) ((hu a).mono heΩ) =
      CalderonPatch.smoothSecondJet e.open_source hP w hw := by
    calc
      _ = CalderonPatch.smoothSecondJet hΩ (heΩ hP) (u a) (hu a) :=
        CalderonPatch.smoothSecondJet_congr_germ e.open_source hΩ hP (heΩ hP)
          ((hu a).mono heΩ) (hu a) Filter.EventuallyEq.rfl
      _ = CalderonPatch.smoothSecondJet hΩ (heΩ hP) r hr.contDiffOn := ha
      _ = _ := CalderonPatch.smoothSecondJet_congr_germ hΩ e.open_source (heΩ hP) hP
        hr.contDiffOn hw hwr.symm
  have hPhys' :
      CalderonPatch.smoothSecondJet e.open_source (e.map_target hz)
        (u a) ((hu a).mono heΩ) =
      CalderonPatch.smoothSecondJet e.open_source (e.map_target hz) w hw := by
    simpa only [z,e.left_inv hP] using hPhys
  have hComp := smoothSecondJet_comp_congr e.open_source e.open_target hes
    (fun x hx => e.map_target hx) ((hu a).mono heΩ) hw hz hPhys'
  have hFinal :
      CalderonPatch.smoothSecondJet e.open_target hz (w ∘ e.symm)
        (hw.comp hes (fun x hx => e.map_target hx)) =
      CalderonPatch.smoothSecondJet e.open_target hz q hq.contDiffOn := by
    apply CalderonPatch.smoothSecondJet_congr_germ
    exact Filter.mem_of_superset (e.open_target.mem_nhds hz)
      (fun x hx => hEqTarget hx)
  exact ⟨a,hComp.trans (hFinal.trans hqjet)⟩

end WeightedCalderon.GreenSource
end
