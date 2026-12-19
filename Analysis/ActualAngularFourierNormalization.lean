module
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
/-! The actual angular Fourier convention required by manuscript D118.
Mathlib uses exp(-2*pi*i<x,eta>); evaluating at eta=xi/(2*pi)
gives the literal angular kernel, i*xi derivative symbol, and the
GENUINE (2*pi)^d Plancherel normalization. No transform or norm certificate.
Codex AI; pinned Mathlib Fourier/Haar proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open MeasureTheory FourierTransform SchwartzMap Filter
open scoped SchwartzMap LineDeriv ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι]
local notation "T" => EuclideanSpace ℝ ι

def actualAngularFourier (f : T → ℂ) (ξ : T) : ℂ :=
  𝓕 f ((2*Real.pi)⁻¹ • ξ)

theorem actualAngularFourier_eq_integral (f : T → ℂ) (ξ : T) :
    actualAngularFourier f ξ =
      ∫ z, Complex.exp (Complex.ofReal (-inner ℝ z ξ)*Complex.I)*f z := by
  unfold actualAngularFourier
  rw [Real.fourier_eq']
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only
    have harg : -2*Real.pi*inner ℝ z ((2*Real.pi)⁻¹ • ξ) = -inner ℝ z ξ := by
      simp only [inner_smul_right]
      field_simp [Real.pi_ne_zero]
      <;> ring
    rw [harg]
    simp only [smul_eq_mul]

theorem actualAngularFourier_lineDeriv (f : 𝓢(T,ℂ)) (v ξ : T) :
    actualAngularFourier (∂_{v} f : 𝓢(T,ℂ)) ξ =
      (Complex.I*Complex.ofReal (inner ℝ ξ v))*actualAngularFourier f ξ := by
  let η : T := (2*Real.pi)⁻¹ • ξ
  have htemp : (fun x : T => inner ℝ x v).HasTemperateGrowth :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  have h := congrArg (fun g : 𝓢(T,ℂ) => g η)
    (SchwartzMap.fourier_lineDerivOp_eq f v)
  simp only [smul_apply,SchwartzMap.smulLeftCLM_apply_apply htemp] at h
  simp only [actualAngularFourier,←SchwartzMap.fourier_coe]
  change (𝓕 (∂_{v} f)) η =
    (Complex.I*Complex.ofReal (inner ℝ ξ v))*(𝓕 f) η
  rw [h]
  have harg : 2*Real.pi*inner ℝ η v = inner ℝ ξ v := by
    dsimp only [η]
    simp only [real_inner_smul_left]
    field_simp [Real.pi_ne_zero]
    <;> ring
  have hcoef : (2*Real.pi*Complex.I : ℂ)*Complex.ofReal (inner ℝ η v) =
      Complex.I*Complex.ofReal (inner ℝ ξ v) := by
    calc
      (2*Real.pi*Complex.I : ℂ)*Complex.ofReal (inner ℝ η v) =
          Complex.I*Complex.ofReal (2*Real.pi*inner ℝ η v) := by push_cast; ring
      _ = _ := by rw [harg]
  simp only [RCLike.real_smul_eq_coe_mul, smul_eq_mul]
  convert congrArg (fun c : ℂ => c*(𝓕 f) η) hcoef using 1 <;> simp [Algebra.algebraMap_eq_smul_one, mul_assoc]

theorem actualAngularFourier_plancherel (f : 𝓢(T,ℂ)) :
    (∫ ξ, ‖actualAngularFourier f ξ‖^2) =
      (2*Real.pi)^(Fintype.card ι)*(∫ z, ‖f z‖^2) := by
  have hscale := MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg
    (volume : Measure T) (fun η : T => ‖(𝓕 f) η‖^2)
      (by positivity : 0 ≤ 2*Real.pi)
  rw [SchwartzMap.integral_norm_sq_fourier] at hscale
  simpa only [actualAngularFourier,←SchwartzMap.fourier_coe,finrank_euclideanSpace,smul_eq_mul] using hscale

theorem actualAngularFourier_semiclassical_frequency (h : ℝ) (ξ : T) :
    h^2*(2*Real.pi)^2*‖(2*Real.pi)⁻¹ • ξ‖^2 = h^2*‖ξ‖^2 := by
  simp only [norm_smul,Real.norm_eq_abs,abs_inv,
    abs_of_pos (by positivity : 0 < 2*Real.pi),mul_pow]
  field_simp [Real.pi_ne_zero]
  <;> ring

end WeightedCalderon.TransverseFourier
end
