module

public import GaugeCoordinates
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! A true conformal linear map fixing a hyperplane pointwise is the
identity when its actual normal covector does not reverse an inward
vector. The argument derives the isometry factor from a nonzero fixed
tangent vector and rules out the reflection by the literal one-sided
normal inequality. No derivative identity, orientation or gauge conclusion
is supplied. Author: Codex AI. Reuse: pinned
Mathlib finite-dimensional injective/surjective and Hilbert-adjoint proofs.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1500000 in
theorem conformal_id_of_fixed_hyperplane
    (D : E →L[ℝ] E) (μ : ℝ) (hμ : 0 < μ)
    (hconf : ∀ z : E, D (D.adjoint z) = μ • z)
    (ell : E →L[ℝ] ℝ) (v w : E)
    (hv : ell v = 1) (hw : ell w = 0) (hwne : w ≠ 0)
    (htangent : ∀ z : E, ell z = 0 → D z = z)
    (hinward : 0 ≤ ell (D v)) : D = ContinuousLinearMap.id ℝ E := by
  have hsurj : Function.Surjective D := by
    intro z
    refine ⟨μ⁻¹ • D.adjoint z, ?_⟩
    rw [map_smul,hconf,smul_smul,inv_mul_cancel₀ hμ.ne',one_smul]
  have hinj : Function.Injective D :=
    (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mpr hsurj
  have hAdj (z : E) : D.adjoint (D z) = μ • z := by
    apply hinj
    rw [hconf,map_smul]
  have hinner (x y : E) : ⟪D x,D y⟫_ℝ = μ * ⟪x,y⟫_ℝ := by
    rw [← D.adjoint_inner_right,hAdj,real_inner_smul_right]
  have hscale : ‖w‖ ^ 2 = μ * ‖w‖ ^ 2 := by
    simpa only [htangent w hw,real_inner_self_eq_norm_sq] using hinner w w
  have hμone : μ = 1 := by
    have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hwne)
    nlinarith [hscale]
  have hIso (x y : E) : ⟪D x,D y⟫_ℝ = ⟪x,y⟫_ℝ := by
    rw [hinner,hμone,one_mul]
  let d : E := D v - v
  have hDv : D v = v + d := by dsimp [d]; abel
  have hDx (x : E) : D x = x + (ell x) • d := by
    have hx : ell (x - (ell x) • v) = 0 := by
      simp only [map_sub,map_smul,hv,smul_eq_mul,mul_one,sub_self]
    calc
      _ = D (x - (ell x) • v) + (ell x) • D v := by
        rw [← map_smul,← map_add,sub_add_cancel]
      _ = (x - (ell x) • v) + (ell x) • D v := by rw [htangent _ hx]
      _ = _ := by dsimp only [d]; rw [smul_sub]; abel
  let t : E := d - (ell d) • v
  have ht : ell t = 0 := by
    dsimp only [t]
    simp only [map_sub,map_smul,hv,smul_eq_mul,mul_one,sub_self]
  have horth : ⟪t,d⟫_ℝ = 0 := by
    have hi := hIso t v
    rw [htangent t ht,hDv,inner_add_right] at hi
    linarith
  have hnorm : 2 * ⟪v,d⟫_ℝ + ‖d‖ ^ 2 = 0 := by
    have hi := hIso v v
    rw [hDv,inner_add_left,inner_add_right,inner_add_right,
      real_inner_comm d v,real_inner_self_eq_norm_sq d] at hi
    have hsym : ⟪d,v⟫_ℝ = ⟪v,d⟫_ℝ := real_inner_comm _ _
    linarith
  have htd : ‖d‖ ^ 2 = ell d * ⟪v,d⟫_ℝ := by
    change ⟪d - (ell d) • v,d⟫_ℝ = 0 at horth
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at horth
    linarith
  have hside : 0 ≤ 1 + ell d := by
    simpa only [hDv,map_add,hv] using hinward
  have hprod : ‖d‖ ^ 2 * (2 + ell d) = 0 := by
    have hscaled : ell d * (2 * ⟪v,d⟫_ℝ + ‖d‖ ^ 2) = 0 := by rw [hnorm,mul_zero]
    nlinarith [htd,hscaled]
  have hd0 : d = 0 := by
    have hf : 0 < 2 + ell d := by linarith
    have hsq : ‖d‖ ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_right hf.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  ext x
  rw [hDx,hd0,smul_zero,add_zero]
  rfl

end WeightedCalderon.ConductivityMetric
