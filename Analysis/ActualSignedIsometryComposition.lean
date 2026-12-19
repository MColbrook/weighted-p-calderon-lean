module
public import SmoothSourceChartMetricTransition
/-! The actual physical isometry is the COMPOSED map Phi after the signed
chart transition. Its real open domains, smooth inverse and true metric
pullback law are constructed from the actual local maps. No derivative-
identity or raw boundary metric equality is assumed.
Codex AI; actual partial-homeomorphism composition
and attributed Frechet metric chain rules reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "Y" => X (m+1)

theorem exists_actual_composed_signed_physical_isometry
    (Φ F0 : OpenPartialHomeomorph Y Y)
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦi : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    (hF0 : ContDiffOn ℝ ∞ F0 F0.source)
    (hF0i : ContDiffOn ℝ ∞ F0.symm F0.target)
    (hSource : F0.source⊆Φ.source) (hTarget : F0.target⊆Φ.source)
    (g1 g2 : MetricField (m+1))
    (hIso : EqOn g1 (pullbackMetric (pullbackMetric g2 Φ) F0) F0.source)
    (P : Y) (hPS : P∈F0.source) (hPT : P∈F0.target)
    (hFix0 : F0 P=P) (hFixΦ : Φ P=P) :
    ∃ F : OpenPartialHomeomorph Y Y,
      F.source=F0.source ∧ F.target=Φ '' F0.target ∧
      (F : Y→Y)=Φ ∘ F0 ∧ (F.symm : Y→Y)=F0.symm ∘ Φ.symm ∧
      P∈F.source ∧ P∈F.target ∧ F P=P ∧
      ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target ∧
      EqOn g1 (pullbackMetric g2 F) F.source := by
  let F : OpenPartialHomeomorph Y Y := F0.trans Φ
  have hFS : F.source=F0.source := by
    ext x
    change (x∈F0.source ∧ F0 x∈Φ.source) ↔ x∈F0.source
    exact ⟨And.left,fun hx => ⟨hx,hTarget (F0.map_source hx)⟩⟩
  have hFT : F.target=Φ '' F0.target := by
    ext y
    change (y∈Φ.target ∧ Φ.symm y∈F0.target) ↔ y∈Φ '' F0.target
    constructor
    · intro hy
      exact ⟨Φ.symm y,hy.2,Φ.right_inv hy.1⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨Φ.map_source (hTarget hx),by
        simpa only [Φ.left_inv (hTarget hx)] using hx⟩
  have hFun : (F : Y→Y)=Φ ∘ F0 := rfl
  have hInv : (F.symm : Y→Y)=F0.symm ∘ Φ.symm := rfl
  have hF : ContDiffOn ℝ ∞ F F.source := by
    rw [hFun,hFS]
    exact hΦ.comp hF0 (fun x hx => hTarget (F0.map_source hx))
  have hFi : ContDiffOn ℝ ∞ F.symm F.target := by
    rw [hInv]
    exact hF0i.comp
      (hΦi.mono (fun x hx => (show x∈Φ.target ∧ Φ.symm x∈F0.target from hx).1))
      (fun x hx => (show x∈Φ.target ∧ Φ.symm x∈F0.target from hx).2)
  have hMetric : EqOn g1 (pullbackMetric g2 F) F.source := by
    intro x hx
    have hx0 : x∈F0.source := hFS ▸ hx
    have hD0 := (hF0.contDiffAt (F0.open_source.mem_nhds hx0)).differentiableAt (by simp)
    have hDΦ := (hΦ.contDiffAt (Φ.open_source.mem_nhds
      (hTarget (F0.map_source hx0)))).differentiableAt (by simp)
    rw [hFun,pullbackMetric_comp_point g2 hD0 hDΦ]
    exact hIso hx0
  refine ⟨F,hFS,hFT,hFun,hInv,hFS.symm ▸ hPS,?_,?_,hF,hFi,hMetric⟩
  · rw [hFT]
    exact ⟨P,hPT,hFixΦ⟩
  · change Φ (F0 P)=P
    rw [hFix0,hFixΦ]

end WeightedCalderon.GreenSource
