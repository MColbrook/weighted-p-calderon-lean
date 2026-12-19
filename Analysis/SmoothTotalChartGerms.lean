module
public import ActualEuclideanNormalGradientChart
public import Proof.CalderonN.CompactSmoothExtension
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! Actual LOCAL smooth partial charts admit smaller true partial charts with
globally smooth total forward/inverse representatives. Compact singleton germ
extensions construct BOTH maps. The new source/target are genuine restrictions
of the old homeomorphism, and inverse identities are PROVED before the new
partial homeomorphism is formed. True source/target germs and boundedness are
retained; no local-to-global invertibility assertion is made.
Codex AI; attributed OpenAICalderon compact smooth
extension and Mathlib partial-homeomorphism structure/restriction reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_smooth_total_chart_germ_near_point
    {n : ℕ}
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)))
    (he : ContDiffOn ℝ ∞ (fun x => e x) e.source)
    (hei : ContDiffOn ℝ ∞ (fun y => e.symm y) e.target)
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ e.source) :
    ∃ E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n)),
      P ∈ E.source ∧ E P = e P ∧
      E.source ⊆ e.source ∧ E.target ⊆ e.target ∧
      Bornology.IsBounded E.source ∧ Bornology.IsBounded E.target ∧
      ContDiff ℝ ∞ (fun x => E x) ∧ ContDiff ℝ ∞ (fun y => E.symm y) ∧
      (∀ x ∈ E.source,(fun z => E z) =ᶠ[nhds x] (fun z => e z)) ∧
      ∀ y ∈ E.target,(fun z => E.symm z) =ᶠ[nhds y] (fun z => e.symm z) := by
  classical
  obtain ⟨F,hF,hFc,VF,hVF,hPF,hVFs,hFEq⟩ :=
    CalderonN.exists_contDiff_extension_near_compact e.open_source isCompact_singleton
      (singleton_subset_iff.mpr hP) he
  obtain ⟨G,hG,hGc,VG,hVG,hQG,hVGt,hGEq⟩ :=
    CalderonN.exists_contDiff_extension_near_compact e.open_target isCompact_singleton
      (singleton_subset_iff.mpr (e.map_source hP)) hei
  let T := VG ∩ ball (e P) 1
  have hT : IsOpen T := hVG.inter isOpen_ball
  let e0 := (e.symm.restrOpen T hT).symm
  let S := VF ∩ ball P 1
  have hS : IsOpen S := hVF.inter isOpen_ball
  let d := e0.restrOpen S hS
  have hSource : d.source = (e.source ∩ e ⁻¹' T) ∩ S := by rfl
  have hTarget : d.target = (e.target ∩ T) ∩ e.symm ⁻¹' S := by rfl
  have hPs : P ∈ d.source := by
    rw [hSource]
    exact ⟨⟨hP,⟨hQG (mem_singleton (e P)),mem_ball_self zero_lt_one⟩⟩,
      hPF (mem_singleton P),mem_ball_self zero_lt_one⟩
  have hds : d.source ⊆ e.source := by
    intro x hx
    exact (hSource ▸ hx).1.1
  have hdt : d.target ⊆ e.target := by
    intro y hy
    exact (hTarget ▸ hy).1.1
  have hFOn : EqOn F (fun x => e x) d.source := by
    intro x hx
    exact hFEq (hSource ▸ hx).2.1
  have hGOn : EqOn G (fun y => e.symm y) d.target := by
    intro y hy
    exact hGEq (hTarget ▸ hy).1.2.1
  have hDOn : EqOn F (fun x => d x) d.source := hFOn
  have hDiOn : EqOn G (fun y => d.symm y) d.target := hGOn
  let E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) := {
    toFun := F
    invFun := G
    source := d.source
    target := d.target
    map_source' := fun x hx => by
      rw [hDOn hx]
      exact d.map_source hx
    map_target' := fun y hy => by
      rw [hDiOn hy]
      exact d.map_target hy
    left_inv' := fun x hx => by
      rw [hDOn hx,hDiOn (d.map_source hx)]
      exact d.left_inv hx
    right_inv' := fun y hy => by
      rw [hDiOn hy,hDOn (d.map_target hy)]
      exact d.right_inv hy
    continuousOn_toFun := hF.continuous.continuousOn
    continuousOn_invFun := hG.continuous.continuousOn
    open_source := d.open_source
    open_target := d.open_target }
  have hEs : E.source = d.source := rfl
  have hEt : E.target = d.target := rfl
  have hEF : (fun x => E x) = F := rfl
  have hEG : (fun y => E.symm y) = G := rfl
  have hBoundS : Bornology.IsBounded E.source := by
    apply Metric.isBounded_ball.subset
    intro x hx
    exact (hSource ▸ hx).2.2
  have hBoundT : Bornology.IsBounded E.target := by
    apply Metric.isBounded_ball.subset
    intro y hy
    exact (hTarget ▸ hy).1.2.2
  refine ⟨E,hPs,hFOn hPs,hds,hdt,hBoundS,hBoundT,hF,hG,?_,?_⟩
  · intro x hx
    filter_upwards [d.open_source.mem_nhds hx] with z hz
    exact hFOn hz
  · intro y hy
    filter_upwards [d.open_target.mem_nhds hy] with z hz
    exact hGOn hz

end WeightedCalderon.CriticalRegularity
