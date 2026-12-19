module

public import ExactC11FluxExtension

/-! True constitutive bounds after subtracting smooth Dirichlet data.
The literal translated flux J(z+g(x))-J(g(x)) vanishes at z=0. Global
Lipschitz bounds for the ACTUAL derivative of J give the parameter
variation proportional to norm(z), which plain Lipschitz J does not give.
Positive actual weights preserve genuine strong monotonicity. These are
structural pointwise bounds for the nonlinear boundary H2 application;
no weak PDE, H2 state or desired regularity estimate is assumed/concluded.
Author: Codex AI. Reuse: Mathlib actual Frechet
chain rule and convex mean-value theorem; the preceding proved exact
annular globally monotone C1,1 flux construction. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.Extension

open MeasureTheory Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem norm_increment_difference_le_of_lipschitz_fderiv (J : E → E)
    (hJ : Differentiable ℝ J) (L : NNReal) (hL : LipschitzWith L (fderiv ℝ J))
    (z v w : E) :
    ‖(J (w+z)-J w)-(J (v+z)-J v)‖≤(L : ℝ)*‖z‖*‖w-v‖ := by
  let H : E → E := fun x ↦ J (x+z)-J x
  have hd (x : E) : HasFDerivAt H (fderiv ℝ J (x+z)-fderiv ℝ J x) x := by
    have hs : HasFDerivAt (fun y : E ↦ y+z) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).add_const z
    have hc := (hJ (x+z)).hasFDerivAt.comp x hs
    change HasFDerivAt ((J ∘ fun y : E ↦ y+z)-J)
      (fderiv ℝ J (x+z)-fderiv ℝ J x) x
    simpa only [ContinuousLinearMap.comp_id] using hc.sub (hJ x).hasFDerivAt
  have hb (x : E) : ‖fderiv ℝ J (x+z)-fderiv ℝ J x‖≤(L : ℝ)*‖z‖ := by
    simpa only [add_sub_cancel_left] using hL.norm_sub_le (x+z) x
  exact (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ ↦ (hd x).hasFDerivWithinAt) (fun x _ ↦ hb x) (mem_univ v) (mem_univ w)

 def shiftedWeightedFlux (J : E → E) (γ : E → ℝ) (g : E → E) (x z : E) : E :=
  γ x • (J (z+g x)-J (g x))

 theorem shiftedWeightedFlux_zero (J : E → E) (γ : E → ℝ) (g : E → E) (x : E) :
    shiftedWeightedFlux J γ g x 0=0 := by
  simp only [shiftedWeightedFlux,zero_add,sub_self,smul_zero]

 theorem shiftedWeightedFlux_strong_monotone (J : E → E) (γ : E → ℝ) (g : E → E)
    (μ c : ℝ) (hμ : 0≤μ) (hc : 0≤c)
    (hJ : ∀ z w,μ*‖z-w‖^2≤⟪J z-J w,z-w⟫_ℝ)
    (hγ : ∀ x,c≤γ x) (x z w : E) :
    (c*μ)*‖z-w‖^2≤⟪shiftedWeightedFlux J γ g x z-shiftedWeightedFlux J γ g x w,z-w⟫_ℝ := by
  have heq : shiftedWeightedFlux J γ g x z-shiftedWeightedFlux J γ g x w=
      γ x • (J (z+g x)-J (w+g x)) := by
    dsimp only [shiftedWeightedFlux]
    rw [← smul_sub]
    congr 1
    abel
  rw [heq,real_inner_smul_left]
  have he := hJ (z+g x) (w+g x)
  rw [add_sub_add_right_eq_sub] at he
  have h1 := mul_le_mul_of_nonneg_left he (hc.trans (hγ x))
  have h2 := mul_le_mul_of_nonneg_right (hγ x) (mul_nonneg hμ (sq_nonneg ‖z-w‖))
  nlinarith only [h1,h2]

 theorem shiftedWeightedFlux_parameter_bound (J : E → E) (hJ : Differentiable ℝ J)
    (K L : NNReal) (hK : LipschitzWith K J) (hL : LipschitzWith L (fderiv ℝ J))
    (γ : E → ℝ) (g : E → E) (Γ Kγ Kg : NNReal)
    (hγ : ∀ x,‖γ x‖≤Γ) (hγLip : LipschitzWith Kγ γ) (hg : LipschitzWith Kg g)
    (x y z : E) :
    ‖shiftedWeightedFlux J γ g y z-shiftedWeightedFlux J γ g x z‖≤
      ((Kγ*K+Γ*L*Kg : NNReal) : ℝ)*‖y-x‖*‖z‖ := by
  let H (w : E) := J (z+g w)-J (g w)
  have hH (w : E) : ‖H w‖≤(K : ℝ)*‖z‖ := by
    simpa only [H,add_sub_cancel_right] using hK.norm_sub_le (z+g w) (g w)
  have hd : ‖H y-H x‖≤(L : ℝ)*‖z‖*((Kg : ℝ)*‖y-x‖) := by
    have he : H y-H x=(J (g y+z)-J (g y))-(J (g x+z)-J (g x)) := by
      dsimp only [H]
      rw [add_comm z (g y),add_comm z (g x)]
    rw [he]
    exact (norm_increment_difference_le_of_lipschitz_fderiv J hJ L hL z (g x) (g y)).trans
      (mul_le_mul_of_nonneg_left (hg.norm_sub_le y x) (by positivity))
  have heq : shiftedWeightedFlux J γ g y z-shiftedWeightedFlux J γ g x z=
      (γ y-γ x) • H y+γ x • (H y-H x) := by
    dsimp only [shiftedWeightedFlux,H]
    simp only [sub_smul,smul_sub]
    abel
  rw [heq]
  calc
    _≤‖(γ y-γ x) • H y‖+‖γ x • (H y-H x)‖ := norm_add_le _ _
    _=‖γ y-γ x‖*‖H y‖+‖γ x‖*‖H y-H x‖ := by rw [norm_smul,norm_smul]
    _≤((Kγ : ℝ)*‖y-x‖)*((K : ℝ)*‖z‖)+
        (Γ : ℝ)*((L : ℝ)*‖z‖*((Kg : ℝ)*‖y-x‖)) := by
      exact add_le_add
        (mul_le_mul (hγLip.norm_sub_le y x) (hH y) (norm_nonneg _) (by positivity))
        (mul_le_mul (hγ x) hd (norm_nonneg _) (NNReal.coe_nonneg Γ))
    _=_ := by push_cast;ring

 theorem shiftedWeightedFlux_variation_bound (J : E → E) (hJ : Differentiable ℝ J)
    (K L : NNReal) (hK : LipschitzWith K J) (hL : LipschitzWith L (fderiv ℝ J))
    (γ : E → ℝ) (g : E → E) (Γ Kγ Kg : NNReal)
    (hγ : ∀ x,‖γ x‖≤Γ) (hγLip : LipschitzWith Kγ γ) (hg : LipschitzWith Kg g)
    (x y z w : E) :
    ‖shiftedWeightedFlux J γ g y w-shiftedWeightedFlux J γ g x z‖≤
      ((Kγ*K+Γ*L*Kg : NNReal) : ℝ)*‖y-x‖*‖z‖+((Γ*K : NNReal) : ℝ)*‖w-z‖ := by
  have heq : shiftedWeightedFlux J γ g y w-shiftedWeightedFlux J γ g y z=
      γ y • (J (w+g y)-J (z+g y)) := by
    dsimp only [shiftedWeightedFlux]
    rw [← smul_sub]
    congr 1
    abel
  have hs : ‖shiftedWeightedFlux J γ g y w-shiftedWeightedFlux J γ g y z‖≤
      ((Γ*K : NNReal) : ℝ)*‖w-z‖ := by
    rw [heq,norm_smul]
    have hb : ‖J (w+g y)-J (z+g y)‖≤(K : ℝ)*‖w-z‖ := by
      simpa only [add_sub_add_right_eq_sub] using hK.norm_sub_le (w+g y) (z+g y)
    exact (mul_le_mul (hγ y) hb (norm_nonneg _) (NNReal.coe_nonneg Γ)).trans_eq (by push_cast;ring)
  have hp := shiftedWeightedFlux_parameter_bound J hJ K L hK hL γ g Γ Kγ Kg hγ hγLip hg x y z
  have he : shiftedWeightedFlux J γ g y w-shiftedWeightedFlux J γ g x z=
      (shiftedWeightedFlux J γ g y w-shiftedWeightedFlux J γ g y z)+
        (shiftedWeightedFlux J γ g y z-shiftedWeightedFlux J γ g x z) := by abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hs hp).trans_eq (by ring))

end WeightedCalderon.Extension
