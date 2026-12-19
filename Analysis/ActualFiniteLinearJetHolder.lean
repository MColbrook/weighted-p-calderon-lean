module
public import BoundedHolderOperations
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! Actual all-finite top-jet Holder arithmetic. Genuine actual iterated
derivative negation/subtraction/finite-sum identities give explicit SAME-a
constants C, Cf+Cg and SUM_i Ci. No proposed tensor readings or lower-jet
certificates. Codex AI; attributed Mathlib genuine
iterated derivative arithmetic and project actual metric Holder constructor. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_holder_iteratedFDeriv_neg
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (K : Set E) (f : E → F) (C a : ℝ≥0)
    (hTop : HolderOnWith C a (iteratedFDeriv ℝ k f) K) :
    HolderOnWith C a (iteratedFDeriv ℝ k (fun x => -f x)) K := by
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  have hDx : iteratedFDeriv ℝ k (fun x => -f x) x= -iteratedFDeriv ℝ k f x :=
    iteratedFDeriv_neg_apply
  have hDy : iteratedFDeriv ℝ k (fun x => -f x) y= -iteratedFDeriv ℝ k f y :=
    iteratedFDeriv_neg_apply
  rw [hDx,hDy,show -iteratedFDeriv ℝ k f x- -iteratedFDeriv ℝ k f y=
    -(iteratedFDeriv ℝ k f x-iteratedFDeriv ℝ k f y) by abel,norm_neg]
  simpa only [dist_eq_norm] using hTop.dist_le hx hy

theorem actual_holder_iteratedFDeriv_sub
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (K : Set E) (f g : E → F) (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g)
    (Cf Cg a : ℝ≥0)
    (hF : HolderOnWith Cf a (iteratedFDeriv ℝ k f) K)
    (hG : HolderOnWith Cg a (iteratedFDeriv ℝ k g) K) :
    HolderOnWith (Cf+Cg) a (iteratedFDeriv ℝ k (fun x => f x-g x)) K := by
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  change ‖iteratedFDeriv ℝ k (f-g) x-iteratedFDeriv ℝ k (f-g) y‖≤_
  rw [iteratedFDeriv_sub_apply hf.contDiffAt hg.contDiffAt,
    iteratedFDeriv_sub_apply hf.contDiffAt hg.contDiffAt]
  rw [show (iteratedFDeriv ℝ k f x-iteratedFDeriv ℝ k g x)-
      (iteratedFDeriv ℝ k f y-iteratedFDeriv ℝ k g y)=
    (iteratedFDeriv ℝ k f x-iteratedFDeriv ℝ k f y)-
      (iteratedFDeriv ℝ k g x-iteratedFDeriv ℝ k g y) by abel]
  have hFx : ‖iteratedFDeriv ℝ k f x-iteratedFDeriv ℝ k f y‖≤
      (Cf : ℝ)*dist x y^(a : ℝ) := by
    simpa only [dist_eq_norm] using hF.dist_le hx hy
  have hGx : ‖iteratedFDeriv ℝ k g x-iteratedFDeriv ℝ k g y‖≤
      (Cg : ℝ)*dist x y^(a : ℝ) := by
    simpa only [dist_eq_norm] using hG.dist_le hx hy
  exact (norm_sub_le _ _).trans
    ((add_le_add hFx hGx).trans_eq (by simp only [NNReal.coe_add];ring))

theorem actual_holder_iteratedFDeriv_finite_sum
    {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (K : Set E) (f : ι → E → F) (hf : ∀ i,ContDiff ℝ k (f i))
    (C : ι → ℝ≥0) (a : ℝ≥0)
    (hTop : ∀ i,HolderOnWith (C i) a (iteratedFDeriv ℝ k (f i)) K) :
    HolderOnWith (∑ i,C i) a (iteratedFDeriv ℝ k (fun x => ∑ i,f i x)) K := by
  classical
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => (hf i).contDiffAt),
    iteratedFDeriv_fun_sum_apply (fun i _ => (hf i).contDiffAt),←Finset.sum_sub_distrib]
  calc
    _≤∑ i,‖iteratedFDeriv ℝ k (f i) x-iteratedFDeriv ℝ k (f i) y‖ := norm_sum_le _ _
    _≤∑ i,(C i : ℝ)*dist x y^(a : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [dist_eq_norm] using (hTop i).dist_le hx hy
    _=_ := by simp only [NNReal.coe_sum,Finset.sum_mul]

end WeightedCalderon.CriticalRegularity
