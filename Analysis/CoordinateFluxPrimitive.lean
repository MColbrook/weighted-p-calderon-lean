module

public import CappedChartTensorCondition

/-! Genuine coordinate-line primitive control by the actual flux increment.
Actual C1 Frechet/real derivative calculus and the fundamental theorem of
calculus turn a pointwise coordinate condition into the displayed integral
bound. No integral estimate, numerical quadrature, derivative certificate
or PDE assumption is supplied. The actual capped chart application
discharges the pointwise condition separately.
Reuse Mathlib actual CLM calculus and interval-integral FTC.
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

theorem integral_norm_fderiv_coordinate_le_flux_difference {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hF : ContDiff ℝ 1 F) (z : EuclideanSpace ℝ (Fin n)) (k : Fin n)
    (a b C : ℝ) (hab : a≤b)
    (hcond : ∀ t : ℝ,‖fderiv ℝ F (z+t • EuclideanSpace.single k 1)‖≤
      C*(fderiv ℝ F (z+t • EuclideanSpace.single k 1) (EuclideanSpace.single k 1)) k) :
    (∫ t in a..b,‖fderiv ℝ F (z+t • EuclideanSpace.single k 1)‖)≤
      C*((F (z+b • EuclideanSpace.single k 1)) k-(F (z+a • EuclideanSpace.single k 1)) k) := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1
  let π : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj k
  have hc : Continuous (fun t : ℝ => z+t • e) := continuous_const.add (continuous_id.smul continuous_const)
  have hD : Continuous (fun t : ℝ => fderiv ℝ F (z+t • e)) :=
    (hF.continuous_fderiv (by norm_num)).comp hc
  have hE : Continuous (fun t : ℝ => (fderiv ℝ F (z+t • e) e) k) :=
    π.continuous.comp (hD.clm_apply continuous_const)
  have hd (t : ℝ) : HasDerivAt (fun r : ℝ => (F (z+r • e)) k)
      ((fderiv ℝ F (z+t • e) e) k) t := by
    have hl : HasDerivAt (fun r : ℝ => z+r • e) e t := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const e).const_add z
    have hf := (hF.differentiable_one (z+t • e)).hasFDerivAt.comp_hasDerivAt t hl
    simpa only [π,Function.comp_apply] using! π.hasFDerivAt.comp_hasDerivAt t hf
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hE.intervalIntegrable a b)
  have hI := intervalIntegral.integral_mono_on (μ := volume) hab (hD.norm.intervalIntegrable a b)
    ((continuous_const.mul hE).intervalIntegrable a b) (fun t _ => hcond t)
  simp only [Pi.mul_apply] at hI
  rw [intervalIntegral.integral_const_mul,hFTC] at hI
  exact hI

end WeightedCalderon.CriticalRegularity
