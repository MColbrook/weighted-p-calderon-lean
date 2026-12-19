module

public import ClampedRadialFlux

/-! The actual derivative and quadratic bounds of the exact radial extension.
The derivative of the integrated log clamp is the actual chi in [0,1],
so its radial longitudinal fraction stays in [0,norm(v)^2]. Consequently
all real p>1 have genuine global positive tensor lower/upper constants,
while band agreement retains the exact original p-flux.
Author: Codex AI. Reuse: attributed true p-flux
calculus and scalar_quadratic_bounds from TensorProof; Mathlib real calculus
and Cauchy--Schwarz. This does not assert a PDE regularity theorem. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.Extension

open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 def clampedRadialTensor (p : ℝ) (ell χ : ℝ → ℝ) (A : ℝ) (z : E) : E →L[ℝ] E :=
  clampedRadialWeight p ell A z • ContinuousLinearMap.id ℝ E+
    ((clampedRadialWeight p ell A z*(p-2)*χ (Real.log (‖z‖^2))/‖z‖^2) • innerSL ℝ z).smulRight z

 theorem hasFDerivAt_clampedRadialFlux_of_ne (p : ℝ) (ell χ : ℝ → ℝ) (A : ℝ)
    (hell : ∀ t,HasDerivAt ell (χ t) t) (z : E) (hz : z≠0) :
    HasFDerivAt (clampedRadialFlux p ell A) (clampedRadialTensor p ell χ A z) z := by
  have hn : ‖z‖^2≠0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hs := (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hl := (Real.hasDerivAt_log hn).comp_hasFDerivAt z hs
  have hc := (hell (Real.log (‖z‖^2))).comp_hasFDerivAt z hl
  have hq := (hc.const_mul ((p-2)/2)).exp
  have hf := hq.smul (hasFDerivAt_id z)
  have heq : clampedRadialFlux p ell A =ᶠ[𝓝 z]
      fun y : E ↦ Real.exp (((p-2)/2)*ell (Real.log (‖y‖^2))) • y := by
    filter_upwards [(isClosed_singleton.isOpen_compl : IsOpen ({0} : Set E)ᶜ).mem_nhds hz]
      with y hy
    have hy0 : y≠0 := by simpa only [mem_compl_iff,mem_singleton_iff] using hy
    simp only [clampedRadialFlux,clampedRadialWeight,clampedLogNormSq,ite_eq_right hy0]
  have hw : clampedRadialWeight p ell A z=Real.exp (((p-2)/2)*ell (Real.log (‖z‖^2))) := by
    simp only [clampedRadialWeight,clampedLogNormSq,ite_eq_right hz]
  convert! hf.congr_of_eventuallyEq heq using 1
  ext v
  simp only [clampedRadialTensor,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
    smul_eq_mul,smul_smul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,
    one_mul,mul_one,Function.comp_apply,id_eq]
  rw [hw]
  congr 1
  congr 1
  field_simp [hn] <;> ring

 theorem hasFDerivAt_clampedRadialFlux (p : ℝ) (ell χ : ℝ → ℝ) (A : ℝ)
    (hell : ∀ t,HasDerivAt ell (χ t) t)
    (hleft : ∀ x,x≤A → ell x=ell A) (z : E) :
    HasFDerivAt (clampedRadialFlux p ell A) (clampedRadialTensor p ell χ A z) z := by
  by_cases hz : z=0
  · subst z
    let c := Real.exp (((p-2)/2)*ell A)
    have heq : clampedRadialFlux (E := E) p ell A =ᶠ[𝓝 0] fun y ↦ c • y := by
      filter_upwards [clampedLogNormSq_eq_const_near_zero (E := E) ell A hleft] with y hy
      simp only [clampedRadialFlux,clampedRadialWeight,hy,c]
    have hc := (c • ContinuousLinearMap.id ℝ E).hasFDerivAt (x := (0 : E))
    convert! hc.congr_of_eventuallyEq heq using 1
    ext v
    simp [clampedRadialTensor,clampedRadialWeight,clampedLogNormSq,c]
  · exact hasFDerivAt_clampedRadialFlux_of_ne p ell χ A hell z hz

 theorem clampedRadialTensor_quadratic (p : ℝ) (ell χ : ℝ → ℝ) (A : ℝ) (z v : E) :
    ⟪v,clampedRadialTensor p ell χ A z v⟫_ℝ =
      clampedRadialWeight p ell A z*(‖v‖^2+
        (p-2)*(χ (Real.log (‖z‖^2))*⟪z,v⟫_ℝ^2/‖z‖^2)) := by
  simp only [clampedRadialTensor,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
    inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm v z,smul_eq_mul]
  ring

 theorem clamped_longitudinal_bounds (χ : ℝ → ℝ) (hχ : ∀ t,0≤χ t ∧ χ t≤1) (z v : E) :
    0≤χ (Real.log (‖z‖^2))*⟪z,v⟫_ℝ^2/‖z‖^2 ∧
      χ (Real.log (‖z‖^2))*⟪z,v⟫_ℝ^2/‖z‖^2≤‖v‖^2 := by
  by_cases hz : z=0
  · simp [hz]
  · obtain ⟨hl,hu⟩ := longitudinal_bounds z v hz
    rw [mul_div_assoc]
    refine ⟨mul_nonneg (hχ _).1 hl,?_⟩
    calc
      _≤1*(⟪z,v⟫_ℝ^2/‖z‖^2) := mul_le_mul_of_nonneg_right (hχ _).2 hl
      _≤‖v‖^2 := by simpa only [one_mul] using hu

 theorem clampedRadialTensor_relative_bounds (p : ℝ) (ell χ : ℝ → ℝ) (A : ℝ)
    (hχ : ∀ t,0≤χ t ∧ χ t≤1) (z v : E) :
    clampedRadialWeight p ell A z*min 1 (p-1)*‖v‖^2≤
      ⟪v,clampedRadialTensor p ell χ A z v⟫_ℝ ∧
    ⟪v,clampedRadialTensor p ell χ A z v⟫_ℝ≤
      clampedRadialWeight p ell A z*max 1 (p-1)*‖v‖^2 := by
  obtain ⟨hl,hu⟩ := clamped_longitudinal_bounds χ hχ z v
  obtain ⟨hlo,hup⟩ := scalar_quadratic_bounds p (‖v‖^2)
    (χ (Real.log (‖z‖^2))*⟪z,v⟫_ℝ^2/‖z‖^2) (sq_nonneg _) hl hu
  rw [clampedRadialTensor_quadratic]
  constructor
  · convert! mul_le_mul_of_nonneg_left hlo (show 0≤clampedRadialWeight p ell A z from (Real.exp_pos _).le) using 1 <;> ring
  · convert! mul_le_mul_of_nonneg_left hup (show 0≤clampedRadialWeight p ell A z from (Real.exp_pos _).le) using 1 <;> ring

 theorem clampedRadialTensor_global_bounds (p : ℝ) (hp : 1<p)
    (ell χ : ℝ → ℝ) (A C : ℝ) (hell : ∀ t,‖ell t‖≤C)
    (hχ : ∀ t,0≤χ t ∧ χ t≤1) (z v : E) :
    (Real.exp (-|(p-2)/2| * C)*min 1 (p-1))*‖v‖^2≤
      ⟪v,clampedRadialTensor p ell χ A z v⟫_ℝ ∧
    ⟪v,clampedRadialTensor p ell χ A z v⟫_ℝ≤
      (Real.exp (|(p-2)/2| * C)*max 1 (p-1))*‖v‖^2 := by
  obtain ⟨hl,hu⟩ := clampedRadialTensor_relative_bounds p ell χ A hχ z v
  obtain ⟨hql,hqu⟩ := clampedRadialWeight_bounds p ell A C hell z
  have hmin : 0≤ min 1 (p-1) := le_min (by norm_num) (sub_nonneg.mpr hp.le)
  have hmax : 0≤ max 1 (p-1) := zero_le_one.trans (le_max_left _ _)
  constructor
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hql hmin) (sq_nonneg _)).trans hl
  · exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqu hmax) (sq_nonneg _))

end WeightedCalderon.Extension
