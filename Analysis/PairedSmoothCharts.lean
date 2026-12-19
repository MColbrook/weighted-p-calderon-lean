module

public import SourceClosureJets
public import CompactKernelSourceCoordinates

/-! Actual paired smooth charts at a closure contact of an open agreement
region. The second derivative is invertible because the true first derivatives
agree at the contact; it is not supplied as an assumption. Both actual charts
are restricted to one common open target. Their genuine overlap image is open,
has the contact in its closure, and has equal actual inverse maps.
Reuse: Mathlib smooth inverse function theorem, OpenPartialHomeomorph target
restriction and closure-image continuity. Author: Codex AI primary Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter Set TopologicalSpace
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem restrict_smooth_chart_to_open_target
    (e : OpenPartialHomeomorph Y Y)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {B : Set Y} (hB : IsOpen B) (hBe : B ⊆ e.target) :
    ∃ a : OpenPartialHomeomorph Y Y,
      a.source = e.source ∩ e ⁻¹' B ∧ a.target = B ∧
      (a : Y → Y) = e ∧ (a.symm : Y → Y) = e.symm ∧
      ContDiffOn ℝ ∞ a a.source ∧ ContDiffOn ℝ ∞ a.symm a.target := by
  let a := e.trans (OpenPartialHomeomorph.ofSet B hB)
  have ht : a.target = B := by
    change B ∩ id ⁻¹' e.target = B
    rw [preimage_id]
    exact inter_eq_left.mpr hBe
  have hs : a.source = e.source ∩ e ⁻¹' B := rfl
  have hsub : a.source ⊆ e.source := fun x hx => (hs ▸ hx).1
  have htsub : a.target ⊆ e.target := ht.symm ▸ hBe
  exact ⟨a,hs,ht,rfl,rfl,he.mono hsub,hes.mono htsub⟩

theorem sourceContact_mem_closure_inter
    {W V : Set Y} {P : Y} (hPW : P ∈ closure W) (hV : V ∈ 𝓝 P) :
    P ∈ closure (W ∩ V) := by
  apply mem_closure_iff_nhds.mpr
  intro T hT
  obtain ⟨x,hx,hxW⟩ := mem_closure_iff_nhds.mp hPW (T ∩ V) (inter_mem hT hV)
  exact ⟨x,hx.1,hxW,hx.2⟩

theorem paired_chart_overlap_image
    (e₁ e₂ : OpenPartialHomeomorph Y Y)
    {W : Set Y} (hW : IsOpen W) {P : Y} (hPW : P ∈ closure W)
    (hP₁ : P ∈ e₁.source) (hP₂ : P ∈ e₂.source)
    (hEq : EqOn e₁ e₂ (W ∩ (e₁.source ∩ e₂.source))) :
    let V := e₁ '' (W ∩ (e₁.source ∩ e₂.source))
    IsOpen V ∧ V ⊆ e₁.target ∩ e₂.target ∧
      e₁ P ∈ closure V ∧ EqOn e₁.symm e₂.symm V := by
  let T := W ∩ (e₁.source ∩ e₂.source)
  have hT : IsOpen T := hW.inter (e₁.open_source.inter e₂.open_source)
  have hsub : T ⊆ e₁.source := fun x hx => hx.2.1
  have hPT : P ∈ closure T := sourceContact_mem_closure_inter hPW
    (inter_mem (e₁.open_source.mem_nhds hP₁) (e₂.open_source.mem_nhds hP₂))
  refine ⟨e₁.isOpen_image_of_subset_source hT hsub,?_,
    mem_closure_image (e₁.continuousOn.continuousAt
      (e₁.open_source.mem_nhds hP₁)) hPT,?_⟩
  · rintro y ⟨x,hx,rfl⟩
    refine ⟨e₁.map_source hx.2.1,?_⟩
    rw [hEq hx]
    exact e₂.map_source hx.2.2
  · rintro y ⟨x,hx,rfl⟩
    rw [e₁.left_inv hx.2.1,hEq hx,e₂.left_inv hx.2.2]

theorem exists_paired_smooth_charts_of_closure_agreement
    {Ω W : Set Y} (hΩ : IsOpen Ω) (hW : IsOpen W)
    {P : Y} (hP : P ∈ Ω) (hPW : P ∈ closure W)
    {F₁ F₂ : Y → Y} (hF₁ : ContDiffOn ℝ ∞ F₁ Ω) (hF₂ : ContDiffOn ℝ ∞ F₂ Ω)
    (hEq : EqOn F₁ F₂ W) (hInv : (fderiv ℝ F₁ P).IsInvertible) :
    ∃ e₁ e₂ : OpenPartialHomeomorph Y Y,
      P ∈ e₁.source ∧ P ∈ e₂.source ∧
      e₁.source ⊆ Ω ∧ e₂.source ⊆ Ω ∧
      e₁.target = e₂.target ∧ e₁ P = e₂ P ∧
      EqOn e₁ F₁ e₁.source ∧ EqOn e₂ F₂ e₂.source ∧
      ContDiffOn ℝ ∞ e₁ e₁.source ∧ ContDiffOn ℝ ∞ e₁.symm e₁.target ∧
      ContDiffOn ℝ ∞ e₂ e₂.source ∧ ContDiffOn ℝ ∞ e₂.symm e₂.target ∧
      EqOn e₁ e₂ (W ∩ (e₁.source ∩ e₂.source)) := by
  have hInv₂ := isInvertible_fderiv_of_smooth_eqOn_closure
    hΩ hW hF₁ hF₂ hP hPW hEq hInv
  have hVal := eq_at_closure_of_continuousAt_eqOn hPW
    (hF₁.continuousOn.continuousAt (hΩ.mem_nhds hP))
    (hF₂.continuousOn.continuousAt (hΩ.mem_nhds hP)) hEq
  obtain ⟨a,hPa,haΩ,haF,ha,has⟩ :=
    exists_smooth_local_chart_of_invertible_fderiv hΩ hP hF₁ hInv
  obtain ⟨b,hPb,hbΩ,hbF,hb,hbs⟩ :=
    exists_smooth_local_chart_of_invertible_fderiv hΩ hP hF₂ hInv₂
  have hc : a P = b P := (haF hPa).trans (hVal.trans (hbF hPb).symm)
  let B := a.target ∩ b.target
  have hB : IsOpen B := a.open_target.inter b.open_target
  have hPBa : a P ∈ B := ⟨a.map_source hPa,hc.symm ▸ b.map_source hPb⟩
  have hPBb : b P ∈ B := hc ▸ hPBa
  obtain ⟨e₁,he₁s,he₁t,he₁,he₁i,hs₁,hi₁⟩ :=
    restrict_smooth_chart_to_open_target a ha has hB inter_subset_left
  obtain ⟨e₂,he₂s,he₂t,he₂,he₂i,hs₂,hi₂⟩ :=
    restrict_smooth_chart_to_open_target b hb hbs hB inter_subset_right
  have hPe₁ : P ∈ e₁.source := he₁s.symm ▸ ⟨hPa,hPBa⟩
  have hPe₂ : P ∈ e₂.source := he₂s.symm ▸ ⟨hPb,hPBb⟩
  have hsa : e₁.source ⊆ a.source := fun x hx => (he₁s ▸ hx).1
  have hsb : e₂.source ⊆ b.source := fun x hx => (he₂s ▸ hx).1
  have hE₁ : EqOn e₁ F₁ e₁.source := fun x hx =>
    (congrFun he₁ x).trans (haF (hsa hx))
  have hE₂ : EqOn e₂ F₂ e₂.source := fun x hx =>
    (congrFun he₂ x).trans (hbF (hsb hx))
  refine ⟨e₁,e₂,hPe₁,hPe₂,hsa.trans haΩ,hsb.trans hbΩ,
    he₁t.trans he₂t.symm,?_,hE₁,hE₂,hs₁,hi₁,hs₂,hi₂,?_⟩
  · exact (hE₁ hPe₁).trans (hVal.trans (hE₂ hPe₂).symm)
  · intro x hx
    exact (hE₁ hx.2.1).trans ((hEq hx.1).trans (hE₂ hx.2.2).symm)

end WeightedCalderon.GreenSource
end
