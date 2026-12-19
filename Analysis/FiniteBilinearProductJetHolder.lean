module
public import BoundedHolderOperations
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! Genuine bounded-BILINEAR finite top-jet Holder calculus, for arbitrary
real normed vector codomains. Actual translated product differences and the
kernel-proved binomial derivative norm bound prove the estimate. No desired
tensor Leibniz rule, composed derivative or extra high-jet certificate.
Codex AI; attributed Mathlib real iterated
translation/addition and bounded-bilinear derivative estimates reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_iteratedFDeriv_translated_bilinear_difference
    {X E F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (k : ℕ) (B : E →L[ℝ] F →L[ℝ] G) (f : X → E) (g : X → F)
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) (x y : X) :
    iteratedFDeriv ℝ k (fun z => B (f z) (g z)) x-
        iteratedFDeriv ℝ k (fun z => B (f z) (g z)) y =
      iteratedFDeriv ℝ k (fun z => B (f (x+z)-f (y+z)) (g (x+z))) 0+
        iteratedFDeriv ℝ k (fun z => B (f (y+z)) (g (x+z)-g (y+z))) 0 := by
  have hBC : ContDiff ℝ k (fun p : E × F => B p.1 p.2) :=
    B.isBoundedBilinearMap.contDiff
  have hFx : ContDiff ℝ k (fun z => f (x+z)) := hf.comp (contDiff_const.add contDiff_id)
  have hFy : ContDiff ℝ k (fun z => f (y+z)) := hf.comp (contDiff_const.add contDiff_id)
  have hGx : ContDiff ℝ k (fun z => g (x+z)) := hg.comp (contDiff_const.add contDiff_id)
  have hGy : ContDiff ℝ k (fun z => g (y+z)) := hg.comp (contDiff_const.add contDiff_id)
  have hEq :
      (fun z => B (f (x+z)) (g (x+z)))-(fun z => B (f (y+z)) (g (y+z)))=
      (fun z => B (f (x+z)-f (y+z)) (g (x+z)))+
        (fun z => B (f (y+z)) (g (x+z)-g (y+z))) := by
    funext z
    simp only [Pi.sub_apply,Pi.add_apply,map_sub,ContinuousLinearMap.sub_apply]
    abel
  have hD := congrArg (fun q : X → G => iteratedFDeriv ℝ k q 0) hEq
  have hP1 : ContDiff ℝ k (fun z => B (f (x+z)) (g (x+z))) :=
    hBC.comp (hFx.prodMk hGx)
  have hP2 : ContDiff ℝ k (fun z => B (f (y+z)) (g (y+z))) :=
    hBC.comp (hFy.prodMk hGy)
  have hQ1 : ContDiff ℝ k (fun z => B (f (x+z)-f (y+z)) (g (x+z))) :=
    hBC.comp ((hFx.sub hFy).prodMk hGx)
  have hQ2 : ContDiff ℝ k (fun z => B (f (y+z)) (g (x+z)-g (y+z))) :=
    hBC.comp (hFy.prodMk (hGx.sub hGy))
  rw [iteratedFDeriv_sub_apply hP1.contDiffAt hP2.contDiffAt,
    iteratedFDeriv_add_apply hQ1.contDiffAt hQ2.contDiffAt] at hD
  have hTx : iteratedFDeriv ℝ k (fun z => B (f (x+z)) (g (x+z))) 0=
      iteratedFDeriv ℝ k (fun z => B (f z) (g z)) x := by
    simpa only [add_zero] using
      iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun z => B (f z) (g z)) k x (0 : X)
  have hTy : iteratedFDeriv ℝ k (fun z => B (f (y+z)) (g (y+z))) 0=
      iteratedFDeriv ℝ k (fun z => B (f z) (g z)) y := by
    simpa only [add_zero] using
      iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun z => B (f z) (g z)) k y (0 : X)
  rw [hTx,hTy] at hD
  exact hD

theorem actual_finite_bilinear_top_jet_holder_of_all_jet_bounds
    {X E F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (k : ℕ) (B : E →L[ℝ] F →L[ℝ] G) (S : Set X) (f : X → E) (g : X → F)
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g)
    (Cf Cg Mf Mg a : ℝ≥0)
    (hFH : ∀ j ≤ k,HolderOnWith Cf a (iteratedFDeriv ℝ j f) S)
    (hGH : ∀ j ≤ k,HolderOnWith Cg a (iteratedFDeriv ℝ j g) S)
    (hFCap : ∀ j ≤ k,∀ x∈S,‖iteratedFDeriv ℝ j f x‖ ≤ (Mf : ℝ))
    (hGCap : ∀ j ≤ k,∀ x∈S,‖iteratedFDeriv ℝ j g x‖ ≤ (Mg : ℝ)) :
    HolderOnWith
      (‖B‖₊*(∑ j ∈ Finset.range (k+1),(k.choose j : ℝ≥0))*(Cf*Mg+Mf*Cg))
      a (iteratedFDeriv ℝ k (fun x => B (f x) (g x))) S := by
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  let d := dist x y^(a : ℝ)
  have hd : 0 ≤ d := Real.rpow_nonneg dist_nonneg _
  let Fx : X → E := fun z => f (x+z)
  let Fy : X → E := fun z => f (y+z)
  let Gx : X → F := fun z => g (x+z)
  let Gy : X → F := fun z => g (y+z)
  have hFx : ContDiff ℝ k Fx := hf.comp (contDiff_const.add contDiff_id)
  have hFy : ContDiff ℝ k Fy := hf.comp (contDiff_const.add contDiff_id)
  have hGx : ContDiff ℝ k Gx := hg.comp (contDiff_const.add contDiff_id)
  have hGy : ContDiff ℝ k Gy := hg.comp (contDiff_const.add contDiff_id)
  have hDF (j : ℕ) (hj : j ≤ k) : ‖iteratedFDeriv ℝ j (Fx-Fy) 0‖ ≤ (Cf : ℝ)*d := by
    have hFjx : ContDiff ℝ j Fx := hFx.of_le (by exact_mod_cast hj)
    have hFjy : ContDiff ℝ j Fy := hFy.of_le (by exact_mod_cast hj)
    rw [iteratedFDeriv_sub_apply hFjx.contDiffAt hFjy.contDiffAt]
    simpa only [Fx,Fy,iteratedFDeriv_comp_add_left,add_zero,dist_eq_norm,d] using
      (hFH j hj).dist_le hx hy
  have hDG (j : ℕ) (hj : j ≤ k) : ‖iteratedFDeriv ℝ j (Gx-Gy) 0‖ ≤ (Cg : ℝ)*d := by
    have hGjx : ContDiff ℝ j Gx := hGx.of_le (by exact_mod_cast hj)
    have hGjy : ContDiff ℝ j Gy := hGy.of_le (by exact_mod_cast hj)
    rw [iteratedFDeriv_sub_apply hGjx.contDiffAt hGjy.contDiffAt]
    simpa only [Gx,Gy,iteratedFDeriv_comp_add_left,add_zero,dist_eq_norm,d] using
      (hGH j hj).dist_le hx hy
  have hGX (j : ℕ) (hj : j ≤ k) : ‖iteratedFDeriv ℝ j Gx 0‖ ≤ (Mg : ℝ) := by
    simpa only [Gx,iteratedFDeriv_comp_add_left,add_zero] using hGCap j hj x hx
  have hFY (j : ℕ) (hj : j ≤ k) : ‖iteratedFDeriv ℝ j Fy 0‖ ≤ (Mf : ℝ) := by
    simpa only [Fy,iteratedFDeriv_comp_add_left,add_zero] using hFCap j hj y hy
  have hBnd (u : X → E) (v : X → F) (hu : ContDiff ℝ k u) (hv : ContDiff ℝ k v)
      (Mu Mv : ℝ) (hMu : 0 ≤ Mu) (hMv : 0 ≤ Mv)
      (hU : ∀ j ≤ k,‖iteratedFDeriv ℝ j u 0‖ ≤ Mu)
      (hV : ∀ j ≤ k,‖iteratedFDeriv ℝ j v 0‖ ≤ Mv) :
      ‖iteratedFDeriv ℝ k (fun z => B (u z) (v z)) 0‖ ≤
        ‖B‖*(∑ j ∈ Finset.range (k+1),(k.choose j : ℝ))*Mu*Mv := by
    calc
      _ ≤ ‖B‖*∑ j ∈ Finset.range (k+1),(k.choose j : ℝ)*
          ‖iteratedFDeriv ℝ j u 0‖*‖iteratedFDeriv ℝ (k-j) v 0‖ :=
        B.norm_iteratedFDeriv_le_of_bilinear hu hv 0 le_rfl
      _ ≤ ‖B‖*∑ j ∈ Finset.range (k+1),(k.choose j : ℝ)*Mu*Mv := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
        apply Finset.sum_le_sum
        intro j hj
        have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hU j hjk) (by positivity))
          (hV (k-j) (Nat.sub_le k j)) (norm_nonneg _) (by positivity)
      _ = _ := by rw [←Finset.sum_mul,←Finset.sum_mul]; ring
  have hB1 := hBnd (Fx-Fy) Gx (hFx.sub hFy) hGx ((Cf : ℝ)*d) Mg
    (by positivity) Mg.coe_nonneg hDF hGX
  have hB2 := hBnd Fy (Gx-Gy) hFy (hGx.sub hGy) Mf ((Cg : ℝ)*d)
    Mf.coe_nonneg (by positivity) hFY hDG
  rw [actual_iteratedFDeriv_translated_bilinear_difference k B f g hf hg x y]
  change ‖iteratedFDeriv ℝ k (fun z => B (Fx z-Fy z) (Gx z)) 0+
    iteratedFDeriv ℝ k (fun z => B (Fy z) (Gx z-Gy z)) 0‖ ≤ _
  have hB : ‖iteratedFDeriv ℝ k (fun z => B (Fx z-Fy z) (Gx z)) 0+
      iteratedFDeriv ℝ k (fun z => B (Fy z) (Gx z-Gy z)) 0‖ ≤
      ‖B‖*(∑ j ∈ Finset.range (k+1),(k.choose j : ℝ))*((Cf : ℝ)*d)*(Mg : ℝ)+
        ‖B‖*(∑ j ∈ Finset.range (k+1),(k.choose j : ℝ))*(Mf : ℝ)*((Cg : ℝ)*d) :=
    (norm_add_le _ _).trans (add_le_add hB1 hB2)
  refine hB.trans (le_of_eq ?_)
  simp only [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_sum,NNReal.coe_natCast,coe_nnnorm]
  dsimp only [d]
  ring

end WeightedCalderon.CriticalRegularity
