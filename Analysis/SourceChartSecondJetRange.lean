module

public import SourceSecondJetInSmoothChart
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Actual full source-jet range and finite Hessian frames in smooth harmonic
coordinates. The source labels are unchanged under chart composition.
The full range is proved using actual Laplace covariance and actual second-jet
transport, not assumed in the new chart. Finite source labels are selected by
the genuine finite-dimensional linear-independent spanning theorem.
Reuses pinned BSD-3-Clause OpenAICalderon SourceJetRange and the finite
basis argument of FrontierFromSources, with Mathlib linear algebra.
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
variable {S : Type*} [AddCommGroup S] [Module ℝ S]

def sourceFamilyInChart (u : S →ₗ[ℝ] (Y → ℝ)) (e : OpenPartialHomeomorph Y Y) :
    S →ₗ[ℝ] (Y → ℝ) where
  toFun a := u a ∘ e.symm
  map_add' a b := by
    funext x
    change u (a+b) (e.symm x) = u a (e.symm x)+u b (e.symm x)
    rw [map_add]
    rfl
  map_smul' c a := by
    funext x
    change u (c • a) (e.symm x) = c * u a (e.symm x)
    rw [map_smul]
    rfl

theorem sourceFamilyInChart_smooth
    {Ω : Set Y} (u : S →ₗ[ℝ] (Y → ℝ)) (hu : ∀ a, ContDiffOn ℝ ∞ (u a) Ω)
    (e : OpenPartialHomeomorph Y Y) (heΩ : e.source ⊆ Ω)
    (hes : ContDiffOn ℝ ∞ e.symm e.target) (a : S) :
    ContDiffOn ℝ ∞ (sourceFamilyInChart u e a) e.target :=
  (hu a).comp hes (fun x hx => heΩ (e.map_target hx))

theorem sourceSecondJet_range_in_smooth_chart
    {Ω : Set Y} (hΩ : IsOpen Ω)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric Ω g)
    (u : S →ₗ[ℝ] (Y → ℝ)) (hu : ∀ a, ContDiffOn ℝ ∞ (u a) Ω)
    (e : OpenPartialHomeomorph Y Y) (heΩ : e.source ⊆ Ω)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {P : Y} (hP : P ∈ e.source)
    (hRange : (CalderonPatch.sourceSecondJet hΩ (heΩ hP) u hu).range =
      (CalderonPatch.laplaceOnSecondJet g P).ker) :
    (CalderonPatch.sourceSecondJet e.open_target (e.map_source hP)
      (sourceFamilyInChart u e) (sourceFamilyInChart_smooth u hu e heΩ hes)).range =
        (CalderonPatch.laplaceOnSecondJet (CalderonN.pullbackMetric g e.symm) (e P)).ker := by
  ext v
  constructor
  · rintro ⟨a,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [CalderonPatch.sourceSecondJet_apply,CalderonPatch.smoothSecondJet_laplace]
    have hOrig : CalderonN.laplace g (u a) P = 0 := by
      have ha := LinearMap.mem_ker.mp (hRange ▸ LinearMap.mem_range_self _ a)
      rw [CalderonPatch.sourceSecondJet_apply,CalderonPatch.smoothSecondJet_laplace] at ha
      exact ha
    have hJac := CalderonN.coordinateJacobian_det_ne_zero
      (fderiv_bijective_of_smooth_local_chart hes he (e.map_source hP))
    have hc := WeightedCalderon.ConductivityMetric.laplace_pullbackMetric_of_contDiffOn
      hΩ e.open_target g hg e.symm hes
      (fun x hx => heΩ (e.map_target hx)) (u a) (hu a) (e P) (e.map_source hP) hJac
    change CalderonN.laplace (CalderonN.pullbackMetric g e.symm) (u a ∘ e.symm) (e P) = 0
    exact hc.trans (by simpa only [e.left_inv hP] using hOrig)
  · intro hv
    obtain ⟨a,ha⟩ := exists_source_secondJet_in_smooth_chart hΩ hg u hu e heΩ he hes
      hP hRange v (LinearMap.mem_ker.mp hv)
    refine ⟨a,?_⟩
    rw [CalderonPatch.sourceSecondJet_apply]
    exact ha

theorem hessianSpan_in_smooth_harmonic_chart
    {Ω : Set Y} (hΩ : IsOpen Ω)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric Ω g)
    (u : S →ₗ[ℝ] (Y → ℝ)) (hu : ∀ a, ContDiffOn ℝ ∞ (u a) Ω)
    (e : OpenPartialHomeomorph Y Y) (heΩ : e.source ⊆ Ω)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {P : Y} (hP : P ∈ e.source)
    (hRange : (CalderonPatch.sourceSecondJet hΩ (heΩ hP) u hu).range =
      (CalderonPatch.laplaceOnSecondJet g P).ker)
    (hCoord : CalderonN.HarmonicCoordinates e.target (CalderonN.pullbackMetric g e.symm))
    (H : CalderonN.Mat (m+1)) :
    H ∈ Submodule.span ℝ (range fun a => CalderonN.hessian (u a ∘ e.symm) (e P)) ↔
      H.transpose = H ∧ (((CalderonN.pullbackMetric g e.symm) (e P))⁻¹ * H).trace = 0 :=
  CalderonPatch.hessianSpan_of_harmonicJetRange e.open_target (e.map_source hP) hCoord
    (sourceFamilyInChart u e) (sourceFamilyInChart_smooth u hu e heΩ hes)
    (sourceSecondJet_range_in_smooth_chart hΩ hg u hu e heΩ he hes hP hRange) H

theorem exists_finite_hessian_basis_of_span
    {T : Type*} (g : CalderonN.MetricField (m+1)) (u : T → Y → ℝ) (z : Y)
    (hSpan : ∀ H : CalderonN.Mat (m+1),
      H ∈ Submodule.span ℝ (range fun a => CalderonN.hessian (u a) z) ↔
        H.transpose = H ∧ ((g z)⁻¹ * H).trace = 0) :
    ∃ (k : ℕ) (a : Fin k → T),
      LinearIndependent ℝ (fun i => CalderonN.hessian (u (a i)) z) ∧
      (∀ H : CalderonN.Mat (m+1),
        H ∈ Submodule.span ℝ (range fun i => CalderonN.hessian (u (a i)) z) ↔
          H.transpose = H ∧ ((g z)⁻¹ * H).trace = 0) := by
  classical
  let L : T → CalderonN.Mat (m+1) := fun a => CalderonN.hessian (u a) z
  obtain ⟨ι,a,_,hsp,hLI⟩ := exists_linearIndependent' (K := ℝ) L
  let _ : Finite ι := hLI.finite
  let _ : Fintype ι := Fintype.ofFinite ι
  let d := Fintype.equivFin ι
  refine ⟨Fintype.card ι,a ∘ d.symm,hLI.comp d.symm d.symm.injective,?_⟩
  intro H
  have hRange : range (L ∘ (a ∘ d.symm)) = range (L ∘ a) :=
    d.symm.surjective.range_comp (L ∘ a)
  change H ∈ Submodule.span ℝ (range (L ∘ (a ∘ d.symm))) ↔ _
  rw [hRange,hsp]
  exact hSpan H

theorem exists_finite_source_hessian_frame_in_smooth_chart
    {Ω : Set Y} (hΩ : IsOpen Ω)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric Ω g)
    (u : S →ₗ[ℝ] (Y → ℝ)) (hu : ∀ a, ContDiffOn ℝ ∞ (u a) Ω)
    (e : OpenPartialHomeomorph Y Y) (heΩ : e.source ⊆ Ω)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {P : Y} (hP : P ∈ e.source)
    (hRange : (CalderonPatch.sourceSecondJet hΩ (heΩ hP) u hu).range =
      (CalderonPatch.laplaceOnSecondJet g P).ker)
    (hCoord : CalderonN.HarmonicCoordinates e.target (CalderonN.pullbackMetric g e.symm)) :
    ∃ (k : ℕ) (a : Fin k → S),
      LinearIndependent ℝ (fun i => CalderonN.hessian (u (a i) ∘ e.symm) (e P)) ∧
      (∀ H : CalderonN.Mat (m+1),
        H ∈ Submodule.span ℝ (range fun i => CalderonN.hessian (u (a i) ∘ e.symm) (e P)) ↔
          H.transpose = H ∧
            (((CalderonN.pullbackMetric g e.symm) (e P))⁻¹ * H).trace = 0) :=
  exists_finite_hessian_basis_of_span (CalderonN.pullbackMetric g e.symm)
    (fun a => u a ∘ e.symm) (e P)
    (hessianSpan_in_smooth_harmonic_chart hΩ hg u hu e heΩ he hes hP hRange hCoord)

end WeightedCalderon.GreenSource
end
