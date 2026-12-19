module

public import BareGreenLocalMetricExtension

/-! Literal smooth-graph version of the manuscript's local metric theorem.
The horizontal projection drops ONLY the last Euclidean coordinate. The graph
function is smooth on an open neighborhood of zero, has q(0)=0 and Dq(0)=0,
and its negative graph side on an explicit neighborhood N is contained in the known matching set.
The actual defining function and its nonzero normal derivative are proved.
Reuse: the reviewed bare-Green common-harmonic local continuation and
Mathlib continuous-linear-map calculus. Author: Codex AI primary Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Set Metric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

def graphHorizontalProjection (m : ℕ) :
    CalderonN.X (m+1) →L[ℝ] CalderonN.X m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i : Fin m =>
      PiLp.proj 2 (fun _ : Fin (m+1) => ℝ) i.castSucc))

theorem containsSmoothSide_of_literal_graph
    {Ω W N : Set Y} (hN : IsOpen N) (h0N : (0 : Y) ∈ N) (hNΩ : N ⊆ Ω)
    {Q : Set (CalderonN.X m)} (hQ : IsOpen Q) (h0Q : (0 : CalderonN.X m) ∈ Q)
    (q : CalderonN.X m → ℝ) (hq : ContDiffOn ℝ ∞ q Q)
    (hq0 : q 0 = 0) (hDq0 : fderiv ℝ q 0 = 0)
    (hKnown : {x ∈ N | x (Fin.last m) < q (graphHorizontalProjection m x)} ⊆ W) :
    CalderonN.ContainsSmoothSide Ω W := by
  let V : Set Y := N ∩ (graphHorizontalProjection m) ⁻¹' Q
  let L : Y →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (m+1) => ℝ) (Fin.last m)
  let s : Y → ℝ := fun x => L x - q (graphHorizontalProjection m x)
  have hV : IsOpen V := hN.inter (hQ.preimage (graphHorizontalProjection m).continuous)
  have h0V : (0 : Y) ∈ V := ⟨h0N,by simpa only [mem_preimage,map_zero] using h0Q⟩
  have hs : ContDiffOn ℝ ∞ s V :=
    L.contDiff.contDiffOn.sub
      (hq.comp (graphHorizontalProjection m).contDiff.contDiffOn (fun x hx => hx.2))
  have hqd : HasFDerivAt q (0 : CalderonN.X m →L[ℝ] ℝ) 0 := by
    simpa only [hDq0] using
      ((hq.contDiffAt (hQ.mem_nhds h0Q)).differentiableAt (by simp)).hasFDerivAt
  have hcomp : HasFDerivAt (fun x : Y => q (graphHorizontalProjection m x)) (0 : Y →L[ℝ] ℝ) 0 := by
    have hqAt : HasFDerivAt q (0 : CalderonN.X m →L[ℝ] ℝ)
        (graphHorizontalProjection m (0 : Y)) := by
      simpa only [map_zero] using hqd
    simpa only [ContinuousLinearMap.zero_comp,Function.comp_def] using
      hqAt.comp (0 : Y) ((graphHorizontalProjection m).hasFDerivAt (x := (0 : Y)))
  have hDs : fderiv ℝ s 0 = L := by
    have hd := ((L.hasFDerivAt (x := (0 : Y))).sub hcomp).fderiv
    simp only [sub_zero] at hd
    convert hd using 1
  refine ⟨V,s,hV,h0V,(fun x hx => hNΩ hx.1),hs,?_,?_,?_⟩
  · simp only [s,map_zero,hq0,sub_self]
  · intro hzero
    have he := congrArg (fun A : Y →L[ℝ] ℝ => A (CalderonN.axis (Fin.last m)))
      (hDs.symm.trans hzero)
    simp [L,CalderonN.axis,PiLp.single_apply] at he
  · intro x hx
    apply hKnown
    exact ⟨hx.1.1,sub_neg.mp hx.2⟩

theorem paper_local_metric_extension_literal_graph
    (hn : 3 ≤ m+1) {Ω W : Set Y}
    (hΩ : IsOpen Ω) (_h0Ω : (0 : Y) ∈ Ω)
    (hW : IsOpen W) (hWΩ : W ⊆ Ω)
    {N : Set Y} (hN : IsOpen N) (h0N : (0 : Y) ∈ N) (hNΩ : N ⊆ Ω)
    {Q : Set (CalderonN.X m)} (hQ : IsOpen Q) (h0Q : (0 : CalderonN.X m) ∈ Q)
    (q : CalderonN.X m → ℝ) (hq : ContDiffOn ℝ ∞ q Q)
    (hq0 : q 0 = 0) (hDq0 : fderiv ℝ q 0 = 0)
    (hKnown : {x ∈ N | x (Fin.last m) < q (graphHorizontalProjection m x)} ⊆ W)
    {g₁ g₂ : CalderonN.MetricField (m+1)}
    (hg₁ : CalderonN.SmoothMetric Ω g₁) (hg₂ : CalderonN.SmoothMetric Ω g₂)
    (hCoord₁ : CalderonN.HarmonicCoordinates Ω g₁)
    (hCoord₂ : CalderonN.HarmonicCoordinates Ω g₂)
    {G₁ G₂ : Y × Y → ℝ}
    (hG₁ : CalderonN.GreenGerm Ω g₁ G₁) (hG₂ : CalderonN.GreenGerm Ω g₂ G₂)
    (hMetric : EqOn g₁ g₂ W)
    (hGreen : EqOn G₁ G₂ (CalderonN.OffDiagonal W)) :
    ∃ r > 0,ball (0 : Y) r ⊆ Ω ∧ EqOn g₁ g₂ (ball 0 r) :=
  bareGreenGerm_local_metric_extension_common_harmonic hn hΩ hW hWΩ
    (containsSmoothSide_of_literal_graph hN h0N hNΩ hQ h0Q q hq hq0 hDq0 hKnown)
    hg₁ hg₂ hCoord₁ hCoord₂ hG₁ hG₂ hMetric hGreen

end WeightedCalderon.GreenSource
end
