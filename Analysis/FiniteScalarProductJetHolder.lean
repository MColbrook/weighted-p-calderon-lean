module
public import BoundedHolderOperations
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! A genuine finite-order scalar product Holder estimate from ACTUAL jets.
Rather than postulating a Leibniz tensor formula, translate the product
difference to 0, split it algebraically, and apply Mathlib's kernel-proved
binomial iterated derivative norm bound. Every derivative in the result is
the actual Frechet derivative of the SAME scalar product.
Codex AI; attributed Mathlib add/translation,
bilinear derivative bounds and project actual Holder constructor reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_iteratedFDeriv_translated_scalar_product_difference
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f g : E → ℝ) (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g)
    (x y : E) :
    iteratedFDeriv ℝ k (fun z => f z*g z) x-
        iteratedFDeriv ℝ k (fun z => f z*g z) y =
      iteratedFDeriv ℝ k (fun z => (f (x+z)-f (y+z))*g (x+z)) 0+
        iteratedFDeriv ℝ k (fun z => (g (x+z)-g (y+z))*f (y+z)) 0 := by
  have hFx : ContDiff ℝ k (fun z => f (x+z)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have hFy : ContDiff ℝ k (fun z => f (y+z)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have hGx : ContDiff ℝ k (fun z => g (x+z)) :=
    hg.comp (contDiff_const.add contDiff_id)
  have hGy : ContDiff ℝ k (fun z => g (y+z)) :=
    hg.comp (contDiff_const.add contDiff_id)
  have hEq :
      (fun z => f (x+z)*g (x+z))-(fun z => f (y+z)*g (y+z))=
      (fun z => (f (x+z)-f (y+z))*g (x+z))+
        (fun z => (g (x+z)-g (y+z))*f (y+z)) := by
    funext z
    simp only [Pi.sub_apply,Pi.add_apply]
    ring
  have hD := congrArg (fun q : E → ℝ => iteratedFDeriv ℝ k q 0) hEq
  rw [iteratedFDeriv_sub_apply (hFx.mul hGx).contDiffAt (hFy.mul hGy).contDiffAt,
    iteratedFDeriv_add_apply ((hFx.sub hFy).mul hGx).contDiffAt
      ((hGx.sub hGy).mul hFy).contDiffAt] at hD
  have hTx : iteratedFDeriv ℝ k (fun z => f (x+z)*g (x+z)) 0=
      iteratedFDeriv ℝ k (fun z => f z*g z) x := by
    simpa only [add_zero] using
      iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun z => f z*g z) k x (0 : E)
  have hTy : iteratedFDeriv ℝ k (fun z => f (y+z)*g (y+z)) 0=
      iteratedFDeriv ℝ k (fun z => f z*g z) y := by
    simpa only [add_zero] using
      iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun z => f z*g z) k y (0 : E)
  rw [hTx,hTy] at hD
  exact hD

theorem actual_finite_scalar_product_top_jet_holder_of_all_jet_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (S : Set E) (f g : E → ℝ)
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g)
    (Cf Cg Mf Mg a : ℝ≥0)
    (hFH : ∀ j ≤ k,HolderOnWith Cf a (iteratedFDeriv ℝ j f) S)
    (hGH : ∀ j ≤ k,HolderOnWith Cg a (iteratedFDeriv ℝ j g) S)
    (hFCap : ∀ j ≤ k,∀ x∈S,‖iteratedFDeriv ℝ j f x‖ ≤ (Mf : ℝ))
    (hGCap : ∀ j ≤ k,∀ x∈S,‖iteratedFDeriv ℝ j g x‖ ≤ (Mg : ℝ)) :
    HolderOnWith
      ((∑ j ∈ Finset.range (k+1),(k.choose j : ℝ≥0))*(Cf*Mg+Cg*Mf))
      a (iteratedFDeriv ℝ k (fun x => f x*g x)) S := by
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  let d := dist x y^(a : ℝ)
  have hd : 0 ≤ d := Real.rpow_nonneg dist_nonneg _
  let Fx : E → ℝ := fun z => f (x+z)
  let Fy : E → ℝ := fun z => f (y+z)
  let Gx : E → ℝ := fun z => g (x+z)
  let Gy : E → ℝ := fun z => g (y+z)
  have hFx : ContDiff ℝ k Fx := hf.comp (contDiff_const.add contDiff_id)
  have hFy : ContDiff ℝ k Fy := hf.comp (contDiff_const.add contDiff_id)
  have hGx : ContDiff ℝ k Gx := hg.comp (contDiff_const.add contDiff_id)
  have hGy : ContDiff ℝ k Gy := hg.comp (contDiff_const.add contDiff_id)
  have hDF (j : ℕ) (hj : j ≤ k) :
      ‖iteratedFDeriv ℝ j (Fx-Fy) 0‖ ≤ (Cf : ℝ)*d := by
    have hFjx : ContDiff ℝ j Fx := hFx.of_le (by exact_mod_cast hj)
    have hFjy : ContDiff ℝ j Fy := hFy.of_le (by exact_mod_cast hj)
    rw [iteratedFDeriv_sub_apply hFjx.contDiffAt hFjy.contDiffAt]
    simpa only [Fx,Fy,iteratedFDeriv_comp_add_left,add_zero,dist_eq_norm,d] using
      (hFH j hj).dist_le hx hy
  have hDG (j : ℕ) (hj : j ≤ k) :
      ‖iteratedFDeriv ℝ j (Gx-Gy) 0‖ ≤ (Cg : ℝ)*d := by
    have hGjx : ContDiff ℝ j Gx := hGx.of_le (by exact_mod_cast hj)
    have hGjy : ContDiff ℝ j Gy := hGy.of_le (by exact_mod_cast hj)
    rw [iteratedFDeriv_sub_apply hGjx.contDiffAt hGjy.contDiffAt]
    simpa only [Gx,Gy,iteratedFDeriv_comp_add_left,add_zero,dist_eq_norm,d] using
      (hGH j hj).dist_le hx hy
  have hGX (j : ℕ) (hj : j ≤ k) : ‖iteratedFDeriv ℝ j Gx 0‖ ≤ (Mg : ℝ) := by
    simpa only [Gx,iteratedFDeriv_comp_add_left,add_zero] using hGCap j hj x hx
  have hFY (j : ℕ) (hj : j ≤ k) : ‖iteratedFDeriv ℝ j Fy 0‖ ≤ (Mf : ℝ) := by
    simpa only [Fy,iteratedFDeriv_comp_add_left,add_zero] using hFCap j hj y hy
  have hMulBound (u v : E → ℝ) (hu : ContDiff ℝ k u) (hv : ContDiff ℝ k v)
      (A B : ℝ≥0)
      (hU : ∀ j ≤ k,‖iteratedFDeriv ℝ j u 0‖ ≤ (A : ℝ)*d)
      (hV : ∀ j ≤ k,‖iteratedFDeriv ℝ j v 0‖ ≤ (B : ℝ)) :
      ‖iteratedFDeriv ℝ k (fun z => u z*v z) 0‖ ≤
        (∑ j ∈ Finset.range (k+1),(k.choose j : ℝ))*(A : ℝ)*(B : ℝ)*d := by
    calc
      _ ≤ ∑ j ∈ Finset.range (k+1),(k.choose j : ℝ)*
          ‖iteratedFDeriv ℝ j u 0‖*‖iteratedFDeriv ℝ (k-j) v 0‖ :=
        norm_iteratedFDeriv_mul_le hu hv 0 le_rfl
      _ ≤ ∑ j ∈ Finset.range (k+1),(k.choose j : ℝ)*((A : ℝ)*d)*(B : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hU j hjk) (by positivity))
          (hV (k-j) (Nat.sub_le k j)) (norm_nonneg _) (by positivity)
      _ = _ := by rw [←Finset.sum_mul,←Finset.sum_mul]; ring
  have hB1 := hMulBound (Fx-Fy) Gx (hFx.sub hFy) hGx Cf Mg hDF hGX
  have hB2 := hMulBound (Gx-Gy) Fy (hGx.sub hGy) hFy Cg Mf hDG hFY
  rw [actual_iteratedFDeriv_translated_scalar_product_difference k f g hf hg x y]
  change ‖iteratedFDeriv ℝ k (fun z => (Fx z-Fy z)*Gx z) 0+
    iteratedFDeriv ℝ k (fun z => (Gx z-Gy z)*Fy z) 0‖ ≤ _
  have hB : ‖iteratedFDeriv ℝ k (fun z => (Fx z-Fy z)*Gx z) 0+
      iteratedFDeriv ℝ k (fun z => (Gx z-Gy z)*Fy z) 0‖ ≤
      (∑ j ∈ Finset.range (k+1),(k.choose j : ℝ))*(Cf : ℝ)*(Mg : ℝ)*d+
        (∑ j ∈ Finset.range (k+1),(k.choose j : ℝ))*(Cg : ℝ)*(Mf : ℝ)*d :=
    (norm_add_le _ _).trans (add_le_add hB1 hB2)
  refine hB.trans (le_of_eq ?_)
  simp only [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_sum,NNReal.coe_natCast]
  dsimp only [d]
  ring

end WeightedCalderon.CriticalRegularity
