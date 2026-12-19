module

public import GreenUnitBallPotential
public import GreenSourceDilation

/-! Actual bare Green smooth-source potentials for globally smooth
metrics on arbitrary open domains. Genuine Green dilation, exact
Lebesgue Jacobian and translation bring each actual point to the
checked unit-ball solve. The n>=2 range retains the logarithmic
dimension-two normalization. No smooth-potential assumption.
Codex AI; pinned OpenAICalderon/Mathlib reuse. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Set Filter MeasureTheory Metric
open CalderonN
open scoped ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ}

theorem contDiffAt_greenGerm_globalMetric_zero
    (hn : 2 ≤ n) {Ω : Set (X n)} (hΩ : IsOpen Ω)
    {g : MetricField n} (hg : SmoothMetric univ g)
    {G : X n × X n → ℝ} (hG : GreenGerm Ω g G)
    (hzero : (0 : X n) ∈ Ω)
    (f : X n → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Ω) :
    ContDiffAt ℝ ∞ (fun x => ∫ y, G (x,y) * f y) 0 := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hΩ 0 hzero
  let U : Set (X n) := (fun x => r • x) ⁻¹' Ω
  let fd : X n → ℝ := fun x => f (r • x)
  have hlin : ContDiff ℝ ∞ (fun x : X n => r • x) :=
    (r • ContinuousLinearMap.id ℝ (X n)).contDiff
  have hU : IsOpen U := hΩ.preimage hlin.continuous
  have hgm : SmoothMetric Ω g :=
    ⟨fun i j => (hg.1 i j).mono (subset_univ _),
      fun x _ => hg.2 x (mem_univ _)⟩
  have hgd : SmoothMetric univ (dilatedMetric g r) := by
    simpa only [mem_univ,setOf_true] using smoothMetric_dilated hg r
  have hGd := hG.dilated hn hΩ hgm hr
  have hfd : ContDiff ℝ ∞ fd := hf.comp hlin
  have hfdc : HasCompactSupport fd := source_pullback_smul_compact hfc hr.ne'
  have hfds : tsupport fd ⊆ U := by
    rw [source_pullback_smul_tsupport f hr.ne']
    exact fun x hx => hfs hx
  have hunit : ball (0 : X n) 1 ⊆ U := by
    intro x hx
    apply hB
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    have h := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) hr
    simpa only [mul_one] using h
  have hP := contDiffOn_greenGerm_unitBall_potential hU hgd hGd hunit
    fd hfd hfdc hfds
  have hAt : ContDiffAt ℝ ∞
      (fun x => ∫ y, dilatedGreen G r (x,y) * fd y) 0 :=
    (hP 0 (mem_ball_self (by norm_num))).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
  exact contDiffAt_undilate_source_integral G f hr hAt

theorem contDiffAt_greenGerm_globalMetric_potential
    (hn : 2 ≤ n) {Ω : Set (X n)} (hΩ : IsOpen Ω)
    {g : MetricField n} (hg : SmoothMetric univ g)
    {G : X n × X n → ℝ} (hG : GreenGerm Ω g G)
    (f : X n → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Ω) {c : X n} (hc : c ∈ Ω) :
    ContDiffAt ℝ ∞ (fun x => ∫ y, G (x,y) * f y) c := by
  let U : Set (X n) := (c+·) ⁻¹' Ω
  let gt : MetricField n := fun x => g (c+x)
  let Gt : X n × X n → ℝ := fun z => G (c+z.1,c+z.2)
  let ft : X n → ℝ := fun x => f (c+x)
  have hU : IsOpen U := hΩ.preimage (continuous_const.add continuous_id)
  have hgt : SmoothMetric univ gt := by
    simpa only [preimage_univ] using CalderonPatch.smoothMetric_translate hg c
  have hGt : GreenGerm U gt Gt := CalderonPatch.greenGerm_translate hΩ hG c
  have hft : ContDiff ℝ ∞ ft := hf.comp (contDiff_const.add contDiff_id)
  have hftc : HasCompactSupport ft := hfc.comp_homeomorph (Homeomorph.addLeft c)
  have hfts : tsupport ft ⊆ U := by
    rw [show tsupport ft = (c+·) ⁻¹' tsupport f from
      tsupport_comp_eq_preimage f (Homeomorph.addLeft c)]
    exact fun x hx => hfs hx
  have hzero : (0 : X n) ∈ U := by simpa only [U,mem_preimage,add_zero] using hc
  have hp := contDiffAt_greenGerm_globalMetric_zero hn hU hgt hGt hzero
    ft hft hftc hfts
  have heq : (fun x => ∫ y, Gt (x,y) * ft y) =
      (fun x => ∫ y, G (c+x,y) * f y) := by
    funext x
    exact full_source_integral_translate c G f x
  rw [heq] at hp
  have hp' : ContDiffAt ℝ ∞ (fun x => ∫ y, G (c+x,y) * f y) (c-c) := by
    simpa only [sub_self] using hp
  have hcomp := hp'.comp (x := c) (f := fun x : X n => x-c)
    ((contDiff_id.sub (contDiff_const (c := c))).contDiffAt)
  have hfunc : (fun x => ∫ y, G (c+(x-c),y) * f y) =
      (fun x => ∫ y, G (x,y) * f y) := by
    funext x
    have hcanc : c+(x-c) = x := by abel
    rw [hcanc]
  change ContDiffAt ℝ ∞ (fun x => ∫ y, G (c+(x-c),y) * f y) c at hcomp
  rwa [hfunc] at hcomp

theorem contDiffOn_greenGerm_globalMetric_potential
    (hn : 2 ≤ n) {Ω : Set (X n)} (hΩ : IsOpen Ω)
    {g : MetricField n} (hg : SmoothMetric univ g)
    {G : X n × X n → ℝ} (hG : GreenGerm Ω g G)
    (f : X n → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Ω) :
    ContDiffOn ℝ ∞ (fun x => ∫ y, G (x,y) * f y) Ω :=
  fun _ hx => (contDiffAt_greenGerm_globalMetric_potential
    hn hΩ hg hG f hf hfc hfs hx).contDiffWithinAt

end WeightedCalderon.GreenSource
end
