module

public import CappedFullNativeStructure

/-!
# Uniform lower ellipticity of the actual normalized singular capped tensor

For 1<p<=2 and the true gradient cap norm(q)<=mu, the nonpositive
constitutive exponent reverses the base inequality. Dividing by the
actual constitutive scale therefore gives the lower quadratic bound
p-1, independently of epsilon,L,mu. The literal native Jacobian inherits
this bound; a genuine smooth compact logarithmic weight supplies one
strictly positive outside constant before all regularization parameters.
This does not assert a global uniform upper bound in the singular range,
negative-part Caccioppoli, or original-gradient continuity.
Reuse: proved actual capped Frechet/Jacobian formulas and Mathlib rpow.
New proof: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set PDE.Analysis SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem normalized_capped_tensor_global_lower_of_le_two
    (p μ ε L : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (hε : 0 < ε) (hL : 0 < L) (a v : E) (ha : ‖a‖ ≤ μ) :
    (p-1)*‖v‖^2 ≤
      ⟪(((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedTensor p 1 ε L a) v,v⟫_ℝ := by
  have hbase := cappedGradientBase_pos ε L hε hL a
  have hμ : 0 ≤ μ := (norm_nonneg a).trans ha
  have hr : (p-2)/2 ≤ 0 := by linarith
  have hσ : 0 < (ε+μ^2)^((p-2)/2) := Real.rpow_pos_of_pos (by positivity) _
  have hb : cappedGradientBase ε L a ≤ ε+μ^2 :=
    (cappedGradientBase_le_epsilon_norm_sq ε L hL a).trans
      (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg a) ha 2))
  have hpow : (ε+μ^2)^((p-2)/2) ≤ cappedGradientBase ε L a^((p-2)/2) :=
    Real.rpow_le_rpow_of_nonpos hbase hb hr
  have hT := (cappedRegularizedTensor_relative_bounds p 1 ε L (by norm_num) hε hL a v).1
  rw [one_mul,min_eq_right (by linarith : p-1 ≤ 1),real_inner_comm] at hT
  have hLower : (ε+μ^2)^((p-2)/2)*(p-1)*‖v‖^2 ≤ ⟪cappedRegularizedTensor p 1 ε L a v,v⟫_ℝ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by linarith)) (sq_nonneg _)).trans hT
  calc
    (p-1)*‖v‖^2 = ((ε+μ^2)^((p-2)/2))⁻¹*((ε+μ^2)^((p-2)/2)*(p-1)*‖v‖^2) := by
      field_simp [hσ.ne']
    _ ≤ ((ε+μ^2)^((p-2)/2))⁻¹*⟪cappedRegularizedTensor p 1 ε L a v,v⟫_ℝ :=
      mul_le_mul_of_nonneg_left hLower (inv_nonneg.mpr hσ.le)
    _ = _ := by simp only [ContinuousLinearMap.smul_apply,inner_smul_left,conj_trivial,smul_eq_mul]

theorem normalized_capped_jacobian_global_lower_of_le_two {n : ℕ}
    (p μ ε L : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (hε : 0 < ε) (hL : 0 < L) (a : EuclideanSpace ℝ (Fin n)) (ha : ‖a‖ ≤ μ)
    (ξ : Fin n → ℝ) :
    (p-1)*(∑ i : Fin n,(ξ i)^2) ≤
      ∑ i : Fin n,∑ j : Fin n,jacobianMatrix (cappedScaleNormalizedFlux p μ ε L) a i j*ξ j*ξ i := by
  have hT := normalized_capped_tensor_global_lower_of_le_two p μ ε L hp hp2 hε hL
    a (WithLp.toLp 2 ξ) ha
  rw [← normalized_capped_jacobian_quadratic p μ ε L hε hL a ξ] at hT
  simpa only [PiLp.norm_sq_eq_of_L2,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs] using hT

theorem normalized_capped_native_global_lower_of_le_two {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))}
    (p μ ε L m : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (hε : 0 < ε) (hL : 0 < L) (hm : 0 < m)
    (γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hγ : ∀ᵐ x ∂domainMeasure n V,m ≤ γ x)
    (hg : ∀ᵐ x ∂domainMeasure n V,‖g x‖ ≤ μ)
    (A : Fin n → Fin n → DerivLp n ∞ V)
    (hA : ∀ i j,(A i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => γ x*jacobianMatrix (cappedScaleNormalizedFlux p μ ε L) (g x) i j) :
    AEUniformlyElliptic A (m*(p-1)) := by
  have hrep := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hA i))
  refine ⟨mul_pos hm (by linarith),?_⟩
  filter_upwards [hrep,hγ,hg] with x hx hγx hgx
  intro ξ
  change (m*(p-1))*(∑ i : Fin n,ξ i*ξ i) ≤ ∑ i : Fin n,∑ j : Fin n,A i j x*ξ j*ξ i
  simp only [← pow_two]
  have hs : 0 ≤ (∑ i : Fin n,(ξ i)^2) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hT := normalized_capped_jacobian_global_lower_of_le_two p μ ε L hp hp2 hε hL (g x) hgx ξ
  calc
    (m*(p-1))*(∑ i : Fin n,(ξ i)^2) = m*((p-1)*(∑ i : Fin n,(ξ i)^2)) := by ring
    _ ≤ γ x*((p-1)*(∑ i : Fin n,(ξ i)^2)) :=
      mul_le_mul_of_nonneg_right hγx (mul_nonneg (by linarith) hs)
    _ ≤ γ x*(∑ i : Fin n,∑ j : Fin n,jacobianMatrix (cappedScaleNormalizedFlux p μ ε L) (g x) i j*ξ j*ξ i) :=
      mul_le_mul_of_nonneg_left hT (hm.le.trans hγx)
    _ = ∑ i : Fin n,∑ j : Fin n,A i j x*ξ j*ξ i := by
      simp only [hx,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem exists_uniform_normalized_capped_native_lower_of_le_two {n : ℕ}
    (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b) :
    ∃ α : ℝ,0 < α ∧ ∀ {V : Set (EuclideanSpace ℝ (Fin n))},
      ∀ μ ε L : ℝ,0 < ε → 0 < L →
      ∀ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      (∀ᵐ x ∂domainMeasure n V,‖g x‖ ≤ μ) →
      ∀ A : Fin n → Fin n → DerivLp n ∞ V,
      (∀ i j,(A i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
        fun x => Real.exp (b x)*jacobianMatrix (cappedScaleNormalizedFlux p μ ε L) (g x) i j) →
      AEUniformlyElliptic A α := by
  obtain ⟨B0,B1,hB0,hB1,hbounds⟩ := smooth_compact_scalar_and_gradient_bounds b hb hbc
  let m := Real.exp (-B0)
  have hm : 0 < m := Real.exp_pos _
  refine ⟨m*(p-1),mul_pos hm (by linarith),?_⟩
  intro V μ ε L hε hL g hg A hA
  apply normalized_capped_native_global_lower_of_le_two p μ ε L m hp hp2 hε hL hm
    (fun x => Real.exp (b x)) g ?_ hg A hA
  apply Filter.Eventually.of_forall
  intro x
  apply Real.exp_le_exp.mpr
  have hx := (abs_le.mp (hbounds x).1).1
  linarith


end WeightedCalderon.CriticalRegularity
