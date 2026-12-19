module
public import ConductivityMetricVolume
public import PartialDirichletTraceMultiplier
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Tactic

/-! A genuinely bounded normalization of EVERY L2 forcing for a positive
bounded density, with actual integrability and the unchanged load pairing.
The measure comparison and L2 inclusion use pinned kernel-checked Mathlib
theorems; no numerical oracle or formal density certificate is supplied.
The metric specialization constructs the density bounds separately.
Codex AI; Mathlib with-density, Lp measure
comparison, Holder multiplication and Bochner integral proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {α : Type*} [MeasurableSpace α]

theorem measure_le_scaled_positive_density
    (μ : Measure α) (ρ : α → ℝ) (c : ℝ) (hc : 0<c)
    (hlo : ∀ᵐ x ∂μ,c≤ρ x) :
    μ ≤ (ENNReal.ofReal c)⁻¹ • μ.withDensity (fun x => ENNReal.ofReal (ρ x)) := by
  have hLow : ENNReal.ofReal c • μ ≤
      μ.withDensity (fun x => ENNReal.ofReal (ρ x)) := by
    rw [←withDensity_const]
    exact withDensity_mono (hlo.mono (fun _ hx => ENNReal.ofReal_le_ofReal hx))
  have hc0 : ENNReal.ofReal c≠0 := ne_of_gt (ENNReal.ofReal_pos.mpr hc)
  calc
    μ = (ENNReal.ofReal c)⁻¹ • (ENNReal.ofReal c • μ) := by
      rw [smul_smul,ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top,one_smul]
    _ ≤ _ := by gcongr

def positiveDensityLoadNormalizer
    (μ : Measure α) (ρ : α → ℝ)
    (hρ : AEStronglyMeasurable ρ μ)
    (c R : ℝ) (hc : 0<c) (hR : 0≤R)
    (hlo : ∀ᵐ x ∂μ,c≤ρ x) (hhi : ∀ᵐ x ∂μ,ρ x≤R) :
    Lp ℝ 2 (μ.withDensity (fun x => ENNReal.ofReal (ρ x))) →L[ℝ] Lp ℝ 2 μ := by
  let hρTop : MemLp ρ ∞ μ := memLp_top_of_bound hρ R (by
    filter_upwards [hlo,hhi] with x hx hy
    simpa only [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤ρ x)] using hy)
  let F : Lp ℝ 2 (μ.withDensity (fun x => ENNReal.ofReal (ρ x))) →L[ℝ] Lp ℝ 2 μ :=
    Lp.LpToLpOfMeasureLeSMul
      (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hc)))
      (measure_le_scaled_positive_density μ ρ c hc hlo)
  exact ((ContinuousLinearMap.lsmul ℝ ℝ).holderL μ ∞ 2 2 (hρTop.toLp ρ)).comp F

theorem positiveDensityLoadNormalizer_apply_ae
    (μ : Measure α) (ρ : α → ℝ)
    (hρ : AEStronglyMeasurable ρ μ)
    (c R : ℝ) (hc : 0<c) (hR : 0≤R)
    (hlo : ∀ᵐ x ∂μ,c≤ρ x) (hhi : ∀ᵐ x ∂μ,ρ x≤R)
    (f : Lp ℝ 2 (μ.withDensity (fun x => ENNReal.ofReal (ρ x)))) :
    (positiveDensityLoadNormalizer μ ρ hρ c R hc hR hlo hhi f : α → ℝ)
      =ᵐ[μ] fun x => ρ x*f x := by
  let hρTop : MemLp ρ ∞ μ := memLp_top_of_bound hρ R (by
    filter_upwards [hlo,hhi] with x hx hy
    simpa only [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤ρ x)] using hy)
  let F : Lp ℝ 2 (μ.withDensity (fun x => ENNReal.ofReal (ρ x))) →L[ℝ] Lp ℝ 2 μ :=
    Lp.LpToLpOfMeasureLeSMul
      (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hc)))
      (measure_le_scaled_positive_density μ ρ c hc hlo)
  have hm : (positiveDensityLoadNormalizer μ ρ hρ c R hc hR hlo hhi f : α → ℝ)
      =ᵐ[μ] (fun x => (hρTop.toLp ρ) x*(F f) x) := by
    exact (ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (hρTop.toLp ρ) (F f)
  have hf := Lp.coeFn_LpToLpOfMeasureLeSMul
    (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hc)))
    (measure_le_scaled_positive_density μ ρ c hc hlo) f
  filter_upwards [hm,hρTop.coeFn_toLp,hf] with x hx hρx hfx
  exact hx.trans (by rw [hρx,hfx])

theorem positiveDensityLoadNormalizer_pairing
    (μ : Measure α) (ρ : α → ℝ)
    (hρ : AEStronglyMeasurable ρ μ)
    (c R : ℝ) (hc : 0<c) (hR : 0≤R)
    (hlo : ∀ᵐ x ∂μ,c≤ρ x) (hhi : ∀ᵐ x ∂μ,ρ x≤R)
    (f : Lp ℝ 2 (μ.withDensity (fun x => ENNReal.ofReal (ρ x))))
    (u : Lp ℝ 2 μ) :
    Integrable (fun x => f x*u x)
      (μ.withDensity (fun x => ENNReal.ofReal (ρ x))) ∧
    (∫ x,positiveDensityLoadNormalizer μ ρ hρ c R hc hR hlo hhi f x*u x ∂μ) =
      ∫ x,f x*u x ∂μ.withDensity (fun x => ENNReal.ofReal (ρ x)) := by
  let N := positiveDensityLoadNormalizer μ ρ hρ c R hc hR hlo hhi
  have hNa := positiveDensityLoadNormalizer_apply_ae μ ρ hρ c R hc hR hlo hhi f
  have hNonneg : ∀ᵐ x ∂μ,0≤ρ x := hlo.mono (fun _ hx => hc.le.trans hx)
  have hm := hρ.aemeasurable.ennreal_ofReal
  have hFinite : ∀ᵐ x ∂μ,ENNReal.ofReal (ρ x)<∞ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hInt : Integrable (fun x => N f x*u x) μ := by
    apply (L2.integrable_inner (𝕜 := ℝ) (N f) u).congr
    filter_upwards with x
    simp [RCLike.inner_apply,mul_comm]
  have hWeighted : Integrable (fun x =>
      (ENNReal.ofReal (ρ x)).toReal • (f x*u x)) μ := by
    apply hInt.congr
    filter_upwards [hNa,hNonneg] with x hNx hρx
    rw [hNx,ENNReal.toReal_ofReal hρx]
    change ρ x*f x*u x=ρ x*(f x*u x)
    ring
  refine ⟨(integrable_withDensity_iff_integrable_smul₀' hm hFinite).mpr hWeighted,?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm hFinite]
  apply integral_congr_ae
  filter_upwards [hNa,hNonneg] with x hNx hρx
  rw [hNx,ENNReal.toReal_ofReal hρx]
  change ρ x*f x*u x=ρ x*(f x*u x)
  ring

end WeightedCalderon.PhysicalExterior
