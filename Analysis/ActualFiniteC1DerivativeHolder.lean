module
public import ActualClosedTangentScalarReading
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
/-! Genuine first-derivative Holder calculus for product and finite coordinate
maps. Derivatives are the ACTUAL Frechet derivatives, identified by the real
chain rule, and all constants are explicit. No derivative-field certificate is
assumed. Mathlib product operator norm, true coordinate CLMs and PiLp finite
norm bound reused with attribution; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

theorem actual_holder_fderiv_product
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (K : Set E) (f : E → F) (g : E → G)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (Cf Cg a : ℝ≥0)
    (hF : HolderOnWith Cf a (fderiv ℝ f) K) (hG : HolderOnWith Cg a (fderiv ℝ g) K) :
    HolderOnWith (Cf+Cg) a (fderiv ℝ (fun x => (f x,g x))) K := by
  have hChain (x : E) : fderiv ℝ (fun x => (f x,g x)) x=
      (fderiv ℝ f x).prod (fderiv ℝ g x) :=
    ((hf.differentiable (by norm_num) x).hasFDerivAt.prodMk
      (hg.differentiable (by norm_num) x).hasFDerivAt).fderiv
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  have hSub : (fderiv ℝ f x).prod (fderiv ℝ g x)-
      (fderiv ℝ f y).prod (fderiv ℝ g y)=
      (fderiv ℝ f x-fderiv ℝ f y).prod (fderiv ℝ g x-fderiv ℝ g y) := by
    ext v <;> rfl
  rw [hChain x,hChain y,hSub,ContinuousLinearMap.opNorm_prod,Prod.norm_def]
  apply max_le
  · have hxy : ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ (Cf : ℝ)*dist x y^(a : ℝ) := by
      simpa only [dist_eq_norm] using! hF.dist_le hx hy
    exact hxy.trans (mul_le_mul_of_nonneg_right
      (by simp only [NNReal.coe_add];exact le_add_of_nonneg_right Cg.coe_nonneg)
      (Real.rpow_nonneg dist_nonneg _))
  · have hxy : ‖fderiv ℝ g x-fderiv ℝ g y‖ ≤ (Cg : ℝ)*dist x y^(a : ℝ) := by
      simpa only [dist_eq_norm] using! hG.dist_le hx hy
    exact hxy.trans (mul_le_mul_of_nonneg_right
      (by simp only [NNReal.coe_add];exact le_add_of_nonneg_left Cf.coe_nonneg)
      (Real.rpow_nonneg dist_nonneg _))

theorem actual_holder_fderiv_finite_coordinate_map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (K : Set E) (g : E → EuclideanSpace ℝ (Fin n)) (hg : ContDiff ℝ 1 g)
    (C a : ℝ≥0)
    (hCoordinates : ∀ i,HolderOnWith C a (fderiv ℝ (fun x => g x i)) K) :
    HolderOnWith ((n : ℝ≥0)*C) a (fderiv ℝ g) K := by
  have hCoord (x v : E) (i : Fin n) :
      fderiv ℝ (fun x => g x i) x v=(fderiv ℝ g x v) i := by
    have hd : HasFDerivAt (fun x => g x i)
        ((EuclideanSpace.proj i).comp (fderiv ℝ g x)) x := by
      simpa only [Function.comp_def] using!
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp x
          (hg.differentiable (by norm_num) x).hasFDerivAt)
    rw [hd.fderiv]
    rfl
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by positivity) (Real.rpow_nonneg dist_nonneg _))
  intro v
  calc
    ‖(fderiv ℝ g x-fderiv ℝ g y) v‖ ≤
        ∑ i : Fin n,‖((fderiv ℝ g x-fderiv ℝ g y) v) i‖ := PiLp.norm_le_sum_norm _
    _ ≤ ∑ i : Fin n,((C : ℝ)*dist x y^(a : ℝ))*‖v‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hxy : ‖fderiv ℝ (fun x => g x i) x-fderiv ℝ (fun x => g x i) y‖ ≤
          (C : ℝ)*dist x y^(a : ℝ) := by
        simpa only [dist_eq_norm] using! (hCoordinates i).dist_le hx hy
      have hEval : ((fderiv ℝ g x-fderiv ℝ g y) v) i=
          (fderiv ℝ (fun x => g x i) x-fderiv ℝ (fun x => g x i) y) v := by
        simp only [ContinuousLinearMap.sub_apply,PiLp.sub_apply,hCoord]
      rw [hEval]
      exact ((fderiv ℝ (fun x => g x i) x-fderiv ℝ (fun x => g x i) y).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hxy (norm_nonneg v))
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        NNReal.coe_mul,NNReal.coe_natCast]
      ring

end WeightedCalderon.CriticalRegularity
