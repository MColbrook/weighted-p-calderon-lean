module
public import UniformAffineGradientInterpolation
public import ContinuousPowerHolder
import Mathlib.Tactic
/-! Relative affine-gradient interpolation with the ACTUAL amplitude M.
Codex AI; reuses the accepted uniform interpolation proof, actual
Mathlib Frechet differentiation of scalar multiples and norm/Holder proofs.
The tolerance precedes all functions, affine maps, centers, radii and M>0.
No PDE or unknown gradient floor is assumed to follow from a value bound alone. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem exists_uniform_relative_affine_gradient_tolerance
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C a : ℝ≥0) (ha : 0<a) (τ : ℝ) (hτ : 0<τ) :
    ∃ η : ℝ,0<η ∧
      ∀ (u : E → ℝ) (φ : E →L[ℝ] ℝ) (c : ℝ) (x : E)
        (R M : ℝ) (hR : 0<R) (hM : 0<M),
      (∀ z∈ball x R,DifferentiableAt ℝ u z) →
      HolderOnWith (NNReal.mk ((C : ℝ)*M/R^(a : ℝ)) (by positivity))
        a (fderiv ℝ u) (ball x R) →
      (∀ z∈ball x R,‖u z - c - φ (z - x)‖≤η*M*R) →
      ‖fderiv ℝ u x - φ‖≤τ*M := by
  obtain ⟨η,hη,hUniform⟩ := exists_uniform_affine_gradient_tolerance (E := E) C a ha τ hτ
  refine ⟨η,hη,?_⟩
  intro u φ c x R M hR hM hDiff hHolder hValue
  let w : E → ℝ := fun z => (1/M)*u z
  let ψ : E →L[ℝ] ℝ := (1/M) • φ
  let d : ℝ := (1/M)*c
  have hInv : 0<1/M := one_div_pos.mpr hM
  have hWd (z : E) (hz : z∈ball x R) :
      HasFDerivAt w ((1/M) • fderiv ℝ u z) z := by
    simpa only [w] using (hDiff z hz).hasFDerivAt.const_mul (1/M)
  have hHolderW : HolderOnWith (NNReal.mk ((C : ℝ)/R^(a : ℝ)) (by positivity))
      a (fderiv ℝ w) (ball x R) := by
    apply actual_holderOnWith_of_norm_distance_bound
    intro y hy z hz
    change ‖fderiv ℝ w y-fderiv ℝ w z‖≤((C : ℝ)/R^(a : ℝ))*dist y z^(a : ℝ)
    have hb : ‖fderiv ℝ u y-fderiv ℝ u z‖≤
        ((C : ℝ)*M/R^(a : ℝ))*dist y z^(a : ℝ) := by
      simpa only [dist_eq_norm,NNReal.coe_mk] using hHolder.dist_le hy hz
    calc
      _ = (1/M)*‖fderiv ℝ u y-fderiv ℝ u z‖ := by
        rw [(hWd y hy).fderiv,(hWd z hz).fderiv,←smul_sub,norm_smul,
          Real.norm_eq_abs,abs_of_pos hInv]
      _ ≤ (1/M)*(((C : ℝ)*M/R^(a : ℝ))*dist y z^(a : ℝ)) :=
        mul_le_mul_of_nonneg_left hb hInv.le
      _ = _ := by field_simp [ne_of_gt hM,ne_of_gt (Real.rpow_pos_of_pos hR (a : ℝ))] <;> ring
  have hValueW : ∀ z∈ball x R,‖w z - d - ψ (z - x)‖≤η*R := by
    intro z hz
    have heq : w z - d - ψ (z - x)=(1/M)*(u z - c - φ (z - x)) := by
      simp only [w,d,ψ,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    calc
      _ = (1/M)*‖u z - c - φ (z - x)‖ := by
        rw [heq,norm_mul,Real.norm_eq_abs,abs_of_pos hInv]
      _ ≤ (1/M)*(η*M*R) := mul_le_mul_of_nonneg_left (hValue z hz) hInv.le
      _ = _ := by field_simp [ne_of_gt hM] <;> ring
  have hb := hUniform w ψ d x R hR (fun z hz => (hWd z hz).differentiableAt)
    hHolderW hValueW
  rw [(hWd x (mem_ball_self hR)).fderiv] at hb
  change ‖(1/M) • fderiv ℝ u x-(1/M) • φ‖≤τ at hb
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hInv] at hb
  have hm := mul_le_mul_of_nonneg_left hb hM.le
  have heq : M*((1/M)*‖fderiv ℝ u x - φ‖)=‖fderiv ℝ u x - φ‖ := by field_simp [ne_of_gt hM]
  rw [heq] at hm
  nlinarith only [hm]

end WeightedCalderon.CriticalRegularity
