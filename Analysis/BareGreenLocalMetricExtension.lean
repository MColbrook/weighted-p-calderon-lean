module

public import BareGreenCommonHarmonicHessianFrame
public import Proof.CalderonN.CheckedLocalExtension
public import Proof.CalderonN.LocalChartExtension
public import Proof.CalderonN.ChartGeometry

/-! Local metric continuation from bare genuine Green germs in common harmonic
coordinates. The finite paired Hessian frame is derived, not assumed.
No connectedness of the original neighborhood or potential-smoothness premise
is required. ContainsSmoothSide is the actual regular-level negative-side
condition and includes the manuscript's smooth graph through the origin.
Reuse: the pinned BSD-3-Clause OpenAICalderon checked local-extension theorem,
genuine Green-germ restriction, actual bare-Green finite-pole jet theorem,
and attributed Mathlib topology/linear algebra.
Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter Set TopologicalSpace Metric
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem containsSmoothSide_inter_neighborhood
    {Ω W U : Set Y} (hside : CalderonN.ContainsSmoothSide Ω W)
    (hU : IsOpen U) (h0U : (0 : Y) ∈ U) :
    CalderonN.ContainsSmoothSide U (W ∩ U) := by
  obtain ⟨V,s,hV,h0V,hVΩ,hs,hs0,hDs,hneg⟩ := hside
  refine ⟨V ∩ U,s,hV.inter hU,⟨h0V,h0U⟩,inter_subset_right,
    hs.mono inter_subset_left,hs0,hDs,?_⟩
  intro x hx
  exact ⟨hneg ⟨hx.1.1,hx.2⟩,hx.1.2⟩

theorem bareGreenGerm_local_metric_extension_common_harmonic
    (hn : 3 ≤ m+1) {Ω W : Set Y}
    (hΩ : IsOpen Ω) (hW : IsOpen W) (hWΩ : W ⊆ Ω)
    (hside : CalderonN.ContainsSmoothSide Ω W)
    {g₁ g₂ : CalderonN.MetricField (m+1)}
    (hg₁ : CalderonN.SmoothMetric Ω g₁) (hg₂ : CalderonN.SmoothMetric Ω g₂)
    (hCoord₁ : CalderonN.HarmonicCoordinates Ω g₁)
    (hCoord₂ : CalderonN.HarmonicCoordinates Ω g₂)
    {G₁ G₂ : Y × Y → ℝ}
    (hG₁ : CalderonN.GreenGerm Ω g₁ G₁) (hG₂ : CalderonN.GreenGerm Ω g₂ G₂)
    (hMetric : EqOn g₁ g₂ W)
    (hGreen : EqOn G₁ G₂ (CalderonN.OffDiagonal W)) :
    ∃ r > 0,ball (0 : Y) r ⊆ Ω ∧ EqOn g₁ g₂ (ball 0 r) := by
  classical
  by_cases h0W : (0 : Y) ∈ W
  · obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hW 0 h0W
    exact ⟨r,hr,hball.trans hWΩ,fun x hx => hMetric (hball hx)⟩
  have h0Ω : (0 : Y) ∈ Ω := by
    obtain ⟨V,s,hV,h0V,hVΩ,hs,hs0,hDs,hneg⟩ := hside
    exact hVΩ h0V
  obtain ⟨R,hR,hBΩ⟩ := Metric.isOpen_iff.mp hΩ 0 h0Ω
  let B : Set Y := ball 0 R
  let S : Set Y := W ∩ B
  have hB : IsOpen B := isOpen_ball
  have h0B : (0 : Y) ∈ B := mem_ball_self hR
  have hConnB : IsConnected B := (convex_ball (0 : Y) R).isConnected ⟨0,h0B⟩
  have hS : IsOpen S := hW.inter hB
  have hSB : S ⊆ B := inter_subset_right
  have hsideB : CalderonN.ContainsSmoothSide B S :=
    containsSmoothSide_inter_neighborhood hside hB h0B
  have hSne : S.Nonempty := by
    by_contra hn
    have hempty : S = ∅ := not_nonempty_iff_eq_empty.mp hn
    simpa only [hempty,closure_empty,mem_empty_iff_false] using hsideB.mem_closure
  have h0S : (0 : Y) ∉ S := fun hx => h0W hx.1
  have hgB₁ : CalderonN.SmoothMetric B g₁ :=
    ⟨fun i j => (hg₁.1 i j).mono hBΩ,fun x hx => hg₁.2 x (hBΩ hx)⟩
  have hgB₂ : CalderonN.SmoothMetric B g₂ :=
    ⟨fun i j => (hg₂.1 i j).mono hBΩ,fun x hx => hg₂.2 x (hBΩ hx)⟩
  have hcB₁ : CalderonN.HarmonicCoordinates B g₁ :=
    fun i => ⟨(hCoord₁ i).1.mono hBΩ,fun x hx => (hCoord₁ i).2 x (hBΩ hx)⟩
  have hGB₁ : CalderonN.GreenGerm B g₁ G₁ :=
    CalderonN.GreenGerm.restrict_congr_metric hΩ hB hBΩ hg₁
      (fun _ _ => rfl) hG₁
  have hGB₂ : CalderonN.GreenGerm B g₂ G₂ :=
    CalderonN.GreenGerm.restrict_congr_metric hΩ hB hBΩ hg₂
      (fun _ _ => rfl) hG₂
  have hGS : EqOn G₁ G₂ (CalderonN.OffDiagonal S) :=
    fun p hp => hGreen ⟨hp.1.1,hp.2.1.1,hp.2.2⟩
  obtain ⟨k,a,ℓ,b,U,hU,h0U,ha,hUB,hAvoid,hH₁,hH₂,hPairs,hLI,hSpan⟩ :=
    exists_bareGreenGerm_common_harmonic_hessian_frame (by omega)
      hB hConnB hSB hgB₁ hgB₂ hcB₁ hGB₁ hGB₂ hGS
      hS hSne Subset.rfl (0 : Y) h0B h0S
  have hUΩ : U ⊆ Ω := hUB.trans hBΩ
  have hgU₁ : CalderonN.SmoothMetric U g₁ :=
    ⟨fun i j => (hg₁.1 i j).mono hUΩ,fun x hx => hg₁.2 x (hUΩ hx)⟩
  have hgU₂ : CalderonN.SmoothMetric U g₂ :=
    ⟨fun i j => (hg₂.1 i j).mono hUΩ,fun x hx => hg₂.2 x (hUΩ hx)⟩
  have hcU₁ : CalderonN.HarmonicCoordinates U g₁ :=
    fun i => ⟨(hCoord₁ i).1.mono hUΩ,fun x hx => (hCoord₁ i).2 x (hUΩ hx)⟩
  have hcU₂ : CalderonN.HarmonicCoordinates U g₂ :=
    fun i => ⟨(hCoord₂ i).1.mono hUΩ,fun x hx => (hCoord₂ i).2 x (hUΩ hx)⟩
  have hGU₁ : CalderonN.GreenGerm U g₁ G₁ :=
    CalderonN.GreenGerm.restrict_congr_metric hΩ hU hUΩ hg₁
      (fun _ _ => rfl) hG₁
  have hGU₂ : CalderonN.GreenGerm U g₂ G₂ :=
    CalderonN.GreenGerm.restrict_congr_metric hΩ hU hUΩ hg₂
      (fun _ _ => rfl) hG₂
  have hsideU : CalderonN.ContainsSmoothSide U (S ∩ U) :=
    containsSmoothSide_inter_neighborhood hsideB hU h0U
  obtain ⟨r,hr,hrU,hEq⟩ := CalderonN.localMetricExtension hn
    hU (hS.inter hU) inter_subset_right hsideU hgU₁ hgU₂ hcU₁ hcU₂ hGU₁ hGU₂
    (fun x hx => hMetric hx.1.1)
    (fun p hp => hGreen ⟨hp.1.1.1,hp.2.1.1.1,hp.2.2⟩)
    hH₁ hH₂ hPairs hSpan
  exact ⟨r,hr,hrU.trans hUΩ,hEq⟩

end WeightedCalderon.GreenSource
end
