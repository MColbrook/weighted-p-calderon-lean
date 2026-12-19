module

public import GreenGermSourceIntegrability
public import Proof.CalderonN.GreenDilation
public import Proof.CalderonPatch.ChartTranslation
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Actual full-source integrals under translation and positive dilation.
The exact Lebesgue Jacobian and n-2 Green normalization are retained,
including n=2. Smooth compact sources are pulled back by true
homeomorphisms, with their actual support. Codex AI;
pinned OpenAICalderon BSD-3-Clause and Mathlib Apache-2.0 attribution. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Set Filter MeasureTheory
open CalderonN
open scoped ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ}

theorem full_source_integral_translate
    (c : X n) (G : X n × X n → ℝ) (f : X n → ℝ) (x : X n) :
    (∫ y, G (c+x,c+y) * f (c+y)) = ∫ y, G (c+x,y) * f y := by
  let e := (Homeomorph.addLeft c).toMeasurableEquiv
  let H : X n → ℝ := fun y => G (c+x,y) * f y
  have hm : (volume : Measure (X n)).map e = volume := map_add_left_eq_self volume c
  have hi := integral_map_equiv (μ := (volume : Measure (X n))) e H
  rw [hm] at hi
  exact hi.symm

theorem full_source_integral_dilated
    (G : X n × X n → ℝ) (f : X n → ℝ) {s : ℝ} (hs : 0 < s) (x : X n) :
    (∫ y, dilatedGreen G s (x,y) * f (s • y)) =
      (s ^ (n-2) * (s ^ n)⁻¹) * ∫ y, G (s • x,y) * f y := by
  have hi := Measure.integral_comp_smul_of_nonneg
    (volume : Measure (X n)) (fun y => G (s • x,y) * f y) s (hR := hs.le)
  rw [finrank_euclideanSpace_fin,smul_eq_mul] at hi
  calc
    _ = s ^ (n-2) * ∫ y, G (s • x,s • y) * f (s • y) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      dsimp only [dilatedGreen]
      ring
    _ = _ := by rw [hi]; ring

theorem source_pullback_smul_compact
    {f : X n → ℝ} (hf : HasCompactSupport f) {s : ℝ} (hs : s ≠ 0) :
    HasCompactSupport (fun y => f (s • y)) :=
  hf.comp_homeomorph (Homeomorph.smulOfNeZero s hs (α := X n))

theorem source_pullback_smul_tsupport
    (f : X n → ℝ) {s : ℝ} (hs : s ≠ 0) :
    tsupport (fun y => f (s • y)) = (fun y => s • y) ⁻¹' tsupport f :=
  tsupport_comp_eq_preimage f (Homeomorph.smulOfNeZero s hs (α := X n))

theorem contDiffAt_undilate_source_integral
    (G : X n × X n → ℝ) (f : X n → ℝ) {s : ℝ} (hs : 0 < s)
    (h : ContDiffAt ℝ ∞
      (fun x => ∫ y, dilatedGreen G s (x,y) * f (s • y)) 0) :
    ContDiffAt ℝ ∞ (fun x => ∫ y, G (x,y) * f y) 0 := by
  let c := s ^ (n-2) * (s ^ n)⁻¹
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ hs.ne') (inv_ne_zero (pow_ne_zero _ hs.ne'))
  have hzero : ContDiffAt ℝ ∞
      (fun x => ∫ y, dilatedGreen G s (x,y) * f (s • y))
      ((s⁻¹ • ContinuousLinearMap.id ℝ (X n)) 0) := by
    simpa using h
  have hcomp := hzero.comp (x := (0 : X n))
    ((s⁻¹ • ContinuousLinearMap.id ℝ (X n)).contDiff.contDiffAt)
  have heq : (fun x => c⁻¹ *
      (∫ y, dilatedGreen G s (s⁻¹ • x,y) * f (s • y))) =
      (fun x => ∫ y, G (x,y) * f y) := by
    funext x
    rw [full_source_integral_dilated G f hs]
    simp only [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
    change c⁻¹ * (c * _) = _
    rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  have hres : ContDiffAt ℝ ∞
      (fun x => c⁻¹ * (∫ y, dilatedGreen G s (s⁻¹ • x,y) * f (s • y))) 0 :=
    contDiffAt_const.mul hcomp
  rwa [heq] at hres

end WeightedCalderon.GreenSource
end
