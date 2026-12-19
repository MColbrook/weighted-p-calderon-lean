module
public import ContinuousPowerHolder
import Mathlib.Tactic

/-! Quantitative bounded Holder calculus for actual scalar chart extensions.
Constants and SAME exponent are explicit; no PDE regularity is inferred.
Codex AI; reuse attributed Holder constructor and pinned Apache-2.0
Mathlib bounded-linear norm inequalities, metric Holder and real powers. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem holderOnWith_bilinear_of_bounds
    {X E F G : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) (S : Set X)
    (f : X → E) (g : X → F) (Cf Cg Mf Mg a : ℝ≥0)
    (hf : HolderOnWith Cf a f S) (hg : HolderOnWith Cg a g S)
    (hMf : ∀ x∈S,‖f x‖≤(Mf : ℝ)) (hMg : ∀ x∈S,‖g x‖≤(Mg : ℝ)) :
    HolderOnWith (‖B‖₊*(Mf*Cg+Mg*Cf)) a (fun x => B (f x) (g x)) S := by
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  have hb (u : E) (v : F) : ‖B u v‖≤‖B‖*‖u‖*‖v‖ :=
    ((B u).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (B.le_opNorm u) (norm_nonneg v))
  have hfd : ‖f x-f y‖≤(Cf : ℝ)*dist x y^(a : ℝ) := by
    simpa only [dist_eq_norm] using hf.dist_le hx hy
  have hgd : ‖g x-g y‖≤(Cg : ℝ)*dist x y^(a : ℝ) := by
    simpa only [dist_eq_norm] using hg.dist_le hx hy
  have hfirst : ‖B (f x) (g x-g y)‖≤
      ‖B‖*(Mf : ℝ)*((Cg : ℝ)*dist x y^(a : ℝ)) := by
    apply (hb (f x) (g x-g y)).trans
    gcongr <;> first | exact hMf x hx | exact hgd
  have hsecond : ‖B (f x-f y) (g y)‖≤
      ‖B‖*((Cf : ℝ)*dist x y^(a : ℝ))*(Mg : ℝ) := by
    apply (hb (f x-f y) (g y)).trans
    gcongr <;> first | exact hfd | exact hMg y hy
  have hsplit : B (f x) (g x)-B (f y) (g y)=
      B (f x) (g x-g y)+B (f x-f y) (g y) := by
    simp only [map_sub,ContinuousLinearMap.sub_apply]
    abel
  calc
    _ = ‖B (f x) (g x-g y)+B (f x-f y) (g y)‖ := by rw [hsplit]
    _ ≤ ‖B (f x) (g x-g y)‖+‖B (f x-f y) (g y)‖ := norm_add_le _ _
    _ ≤ ‖B‖*(Mf : ℝ)*((Cg : ℝ)*dist x y^(a : ℝ))+
        ‖B‖*((Cf : ℝ)*dist x y^(a : ℝ))*(Mg : ℝ) :=
      add_le_add hfirst hsecond
    _ = _ := by
      simp only [NNReal.coe_mul,NNReal.coe_add,coe_nnnorm]
      ring

theorem holderWith_of_bounded_lipschitz
    {X F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup F]
    (f : X → F) (L M a : ℝ≥0) (ha : a≤1)
    (hL : LipschitzWith L f) (hM : ∀ x,‖f x‖≤(M : ℝ)) :
    HolderWith (L+2*M) a f := by
  apply holderOnWith_univ.mp
  apply actual_holderOnWith_of_norm_distance_bound
  intro x _hx y _hy
  have hPow : 0≤dist x y^(a : ℝ) := Real.rpow_nonneg dist_nonneg _
  have hCoefL : (L : ℝ)≤((L+2*M : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat]
    exact le_add_of_nonneg_right (by positivity)
  have hCoefM : 2*(M : ℝ)≤((L+2*M : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat]
    exact le_add_of_nonneg_left L.coe_nonneg
  by_cases hsmall : dist x y≤1
  · have hd : dist x y≤dist x y^(a : ℝ) :=
      Real.self_le_rpow_of_le_one dist_nonneg hsmall (by exact_mod_cast ha)
    have hl : ‖f x-f y‖≤(L : ℝ)*dist x y := by
      simpa only [dist_eq_norm] using hL.dist_le_mul x y
    exact hl.trans ((mul_le_mul_of_nonneg_left hd L.coe_nonneg).trans
      (mul_le_mul_of_nonneg_right hCoefL hPow))
  · have hbig : 1≤dist x y := (lt_of_not_ge hsmall).le
    have hPow1 : 1≤dist x y^(a : ℝ) := Real.one_le_rpow hbig a.coe_nonneg
    have hn : ‖f x-f y‖≤2*(M : ℝ) :=
      (norm_sub_le _ _).trans (by nlinarith only [hM x,hM y])
    have hm : 2*(M : ℝ)≤(2*(M : ℝ))*dist x y^(a : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hPow1
        (show 0≤2*(M : ℝ) by positivity)
    exact hn.trans (hm.trans (mul_le_mul_of_nonneg_right hCoefM hPow))

end WeightedCalderon.CriticalRegularity
