module

public import BoundedHolderOperations
public import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! Actual derivative Holder bounds survive a genuine smooth chart
composition. The chain rule and operator norm split are proved explicitly;
the constant precedes both functions and the set. Codex AI
Codex AI, reusing Mathlib's chain rule, Holder composition
and operator norm inequalities. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

theorem holderOnWith_fderiv_comp_of_actual_bounds
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Cu Cg Mu Mg Lg a : ℝ≥0)
    (u : F → ℝ) (g : E → F) (S : Set E)
    (hDu : ∀ x ∈ S, DifferentiableAt ℝ u (g x))
    (hDg : ∀ x ∈ S, DifferentiableAt ℝ g x)
    (hu : HolderOnWith Cu a (fderiv ℝ u) (g '' S))
    (hg : HolderOnWith Cg a (fderiv ℝ g) S)
    (hLip : LipschitzOnWith Lg g S)
    (hMu : ∀ x ∈ S, ‖fderiv ℝ u (g x)‖ ≤ (Mu : ℝ))
    (hMg : ∀ x ∈ S, ‖fderiv ℝ g x‖ ≤ (Mg : ℝ)) :
    HolderOnWith ((Cu*Lg^(a : ℝ))*Mg+Mu*Cg) a (fderiv ℝ (u ∘ g)) S := by
  have hU : HolderOnWith (Cu*Lg^(a : ℝ)) a (fun x => fderiv ℝ u (g x)) S := by
    simpa only [mul_one,Function.comp_def] using
      hu.comp hLip.holderOnWith (fun x hx => mem_image_of_mem g hx)
  have hchain (x) (hx : x ∈ S) :
      fderiv ℝ (u ∘ g) x = (fderiv ℝ u (g x)).comp (fderiv ℝ g x) :=
    ((hDu x hx).hasFDerivAt.comp x (hDg x hx).hasFDerivAt).fderiv
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  have hUd : ‖fderiv ℝ u (g x)-fderiv ℝ u (g y)‖ ≤
      ((Cu*Lg^(a : ℝ) : ℝ≥0) : ℝ)*dist x y^(a : ℝ) := by
    simpa only [dist_eq_norm] using hU.dist_le hx hy
  have hgd : ‖fderiv ℝ g x-fderiv ℝ g y‖ ≤
      (Cg : ℝ)*dist x y^(a : ℝ) := by
    simpa only [dist_eq_norm] using hg.dist_le hx hy
  have hsplit :
      (fderiv ℝ u (g x)).comp (fderiv ℝ g x)-
          (fderiv ℝ u (g y)).comp (fderiv ℝ g y) =
        (fderiv ℝ u (g x)-fderiv ℝ u (g y)).comp (fderiv ℝ g x)+
          (fderiv ℝ u (g y)).comp (fderiv ℝ g x-fderiv ℝ g y) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply,map_sub]
    ring
  rw [hchain x hx,hchain y hy,hsplit]
  calc
    _ ≤ ‖(fderiv ℝ u (g x)-fderiv ℝ u (g y)).comp (fderiv ℝ g x)‖+
        ‖(fderiv ℝ u (g y)).comp (fderiv ℝ g x-fderiv ℝ g y)‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ u (g x)-fderiv ℝ u (g y)‖*‖fderiv ℝ g x‖+
        ‖fderiv ℝ u (g y)‖*‖fderiv ℝ g x-fderiv ℝ g y‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
        (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ (((Cu*Lg^(a : ℝ) : ℝ≥0) : ℝ)*dist x y^(a : ℝ))*(Mg : ℝ)+
        (Mu : ℝ)*((Cg : ℝ)*dist x y^(a : ℝ)) := by
      gcongr <;> first | exact hUd | exact hMg x hx | exact hMu y hy | exact hgd
    _ = _ := by simp only [NNReal.coe_add,NNReal.coe_mul]; ring

end WeightedCalderon.CriticalRegularity
