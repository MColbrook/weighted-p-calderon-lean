module

public import MetricKernelSourceSmooth

/-! Genuine inverse source-density transport on the SAME fixed compact.
A locally smooth nonvanishing multiplier and its actual reciprocal give
mutually inverse smooth fixed-support sources, even when the multiplier
is arbitrary outside the regular open region. The metric specialization
uses its genuine positive volume density.

Only a linear equivalence is asserted. Continuous jet maps are constructed
independently from genuine compact-kernel integrability in applications.
Reuses Mathlib linear-equivalence/real-field calculus and the actual
fixed-support local product proof. Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Set TopologicalSpace
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

def fixedSupportLocalProductEquiv
    {U : Set Y} (hU : IsOpen U) (K : Compacts Y) (hKU : (K : Set Y) ⊆ U)
    (w : Y → ℝ) (hw : ContDiffOn ℝ ∞ w U) (hwne : ∀ x ∈ U, w x ≠ 0) :
    𝓓_{K}(Y,ℝ) ≃ₗ[ℝ] 𝓓_{K}(Y,ℝ) where
  toFun := fixedSupportLocalProduct hU K hKU w hw
  invFun := fixedSupportLocalProduct hU K hKU (fun x => (w x)⁻¹) (hw.inv hwne)
  left_inv f := by
    ext x
    change (f x * w x) * (w x)⁻¹ = f x
    by_cases hx : x ∈ (K : Set Y)
    · rw [mul_assoc,mul_inv_cancel₀ (hwne x (hKU hx)),mul_one]
    · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport
        (fun ht => hx (f.tsupport_subset ht))
      rw [hfx,zero_mul,zero_mul]
  right_inv f := by
    ext x
    change (f x * (w x)⁻¹) * w x = f x
    by_cases hx : x ∈ (K : Set Y)
    · rw [mul_assoc,inv_mul_cancel₀ (hwne x (hKU hx)),mul_one]
    · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport
        (fun ht => hx (f.tsupport_subset ht))
      rw [hfx,zero_mul,zero_mul]
  map_add' f k := by
    ext x
    change (f x+k x) * w x = f x*w x+k x*w x
    ring
  map_smul' c f := by
    ext x
    change (c*f x) * w x = c*(f x*w x)
    ring

def metricDensitySourceEquiv
    {U : Set Y} (hU : IsOpen U) {g : CalderonN.MetricField (m+1)}
    (hg : CalderonN.SmoothMetric U g) (K : Compacts Y)
    (hKU : (K : Set Y) ⊆ U) : 𝓓_{K}(Y,ℝ) ≃ₗ[ℝ] 𝓓_{K}(Y,ℝ) :=
  fixedSupportLocalProductEquiv hU K hKU (CalderonN.chartVolume g)
    (CalderonN.contDiffOn_metric_volume hg)
    (fun x hx => (Real.sqrt_pos.mpr (hg.2 x hx).det_pos).ne')

theorem metricDensitySourceEquiv_apply
    {U : Set Y} (hU : IsOpen U) {g : CalderonN.MetricField (m+1)}
    (hg : CalderonN.SmoothMetric U g) (K : Compacts Y)
    (hKU : (K : Set Y) ⊆ U) (f : 𝓓_{K}(Y,ℝ)) (x : Y) :
    metricDensitySourceEquiv hU hg K hKU f x =
      f x * CalderonN.chartVolume g x := rfl

theorem metricDensitySourceEquiv_symm_apply
    {U : Set Y} (hU : IsOpen U) {g : CalderonN.MetricField (m+1)}
    (hg : CalderonN.SmoothMetric U g) (K : Compacts Y)
    (hKU : (K : Set Y) ⊆ U) (f : 𝓓_{K}(Y,ℝ)) (x : Y) :
    (metricDensitySourceEquiv hU hg K hKU).symm f x =
      f x * (CalderonN.chartVolume g x)⁻¹ := rfl

end WeightedCalderon.GreenSource
end
