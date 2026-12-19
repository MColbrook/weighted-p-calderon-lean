module
public import ActualNormalPrimitiveFlatHolder
public import BoundedHolderOperations
import Mathlib.Tactic
/-! Literal commutator forcing has the SAME Holder exponent.
All local value bounds are derived from the actual Holder readings at
the flat centre. Reuses attributed bilinear Holder calculus, Mathlib
finite norm bounds and exact real powers. No PDE conclusion is inferred
from this purely local analytic helper. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric SobolevSpace
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

theorem actual_flat_holder_norm_le
    (P : E) (hP : P∈HalfSpace.boundary (m+1)) {R : ℝ} (hR : 0<R)
    (f : E→ℝ) {K γ : ℝ≥0}
    (hf : HolderOnWith K γ f (nativeClosedUpperBall P R))
    (x : E) (hx : x∈nativeClosedUpperBall P R) :
    ‖f x‖≤‖f P‖+(K : ℝ)*R^(γ : ℝ) := by
  have hPc : P∈nativeClosedUpperBall P R :=
    ⟨by
      change 0≤P (PDE.Common.lastIndex (n := m+1))
      have hh : P (PDE.Common.lastIndex (n := m+1))=0 := hP
      rw [hh],mem_ball_self hR⟩
  have hh : ‖f x-f P‖≤(K : ℝ)*dist x P^(γ : ℝ) := by
    simpa only [dist_eq_norm] using hf.dist_le hx hPc
  have hd : dist x P≤R := (mem_ball.mp hx.2).le
  calc
    _ = ‖(f x-f P)+f P‖ := by rw [sub_add_cancel]
    _ ≤ ‖f x-f P‖+‖f P‖ := norm_add_le _ _
    _ ≤ (K : ℝ)*R^(γ : ℝ)+‖f P‖ :=
      add_le_add (hh.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hd γ.coe_nonneg) K.coe_nonneg)) le_rfl
    _ = _ := by ring

theorem exists_actual_flat_scalar_commutator_holder
    (P : E) (hP : P∈HalfSpace.boundary (m+1)) {R : ℝ} (hR : 0<R)
    (b : Fin (m+1) → Fin (m+1) → E→ℝ)
    (G : Fin (m+1) → E→ℝ) (f : E→ℝ)
    {Kb Kg Kf γ : ℝ≥0}
    (hb : ∀ i j,HolderOnWith Kb γ (b i j) (nativeClosedUpperBall P R))
    (hG : ∀ j,HolderOnWith Kg γ (G j) (nativeClosedUpperBall P R))
    (hf : HolderOnWith Kf γ f (nativeClosedUpperBall P R))
    (k : Fin (m+1)) :
    ∃ C : ℝ≥0,∀ i,HolderOnWith C γ
      (fun x => -(∑ j,b i j x*G j x)-(if i=k then f x else 0))
      (nativeClosedUpperBall P R) := by
  classical
  let S := nativeClosedUpperBall P R
  let Mb (i j : Fin (m+1)) : ℝ≥0 :=
    Real.toNNReal (‖b i j P‖+(Kb : ℝ)*R^(γ : ℝ))
  let Mg (j : Fin (m+1)) : ℝ≥0 :=
    Real.toNNReal (‖G j P‖+(Kg : ℝ)*R^(γ : ℝ))
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let Cb (i j : Fin (m+1)) : ℝ≥0 := ‖B‖₊*(Mb i j*Kg+Mg j*Kb)
  have hMb (i j : Fin (m+1)) (x : E) (hx : x∈S) :
      ‖b i j x‖≤(Mb i j : ℝ) := by
    dsimp only [Mb]
    rw [Real.coe_toNNReal _ (by positivity)]
    exact actual_flat_holder_norm_le P hP hR (b i j) (hb i j) x hx
  have hMg (j : Fin (m+1)) (x : E) (hx : x∈S) :
      ‖G j x‖≤(Mg j : ℝ) := by
    dsimp only [Mg]
    rw [Real.coe_toNNReal _ (by positivity)]
    exact actual_flat_holder_norm_le P hP hR (G j) (hG j) x hx
  have hProd (i j : Fin (m+1)) : HolderOnWith (Cb i j) γ
      (fun x => b i j x*G j x) S := by
    simpa only [B,ContinuousLinearMap.lsmul_apply,smul_eq_mul] using
      holderOnWith_bilinear_of_bounds B S (b i j) (G j) Kb Kg (Mb i j) (Mg j) γ
        (hb i j) (hG j) (hMb i j) (hMg j)
  have hRow (i : Fin (m+1)) : HolderOnWith (∑ j,Cb i j) γ
      (fun x => ∑ j,b i j x*G j x) S := by
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    calc
      _ = ‖∑ j,(b i j x*G j x-b i j y*G j y)‖ := by
        rw [Finset.sum_sub_distrib]
      _ ≤ ∑ j,‖b i j x*G j x-b i j y*G j y‖ := norm_sum_le _ _
      _ ≤ ∑ j,(Cb i j : ℝ)*dist x y^(γ : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        simpa only [dist_eq_norm] using (hProd i j).dist_le hx hy
      _ = ((∑ j,Cb i j : ℝ≥0) : ℝ)*dist x y^(γ : ℝ) := by
        simp only [NNReal.coe_sum,Finset.sum_mul]
  refine ⟨(∑ i,∑ j,Cb i j)+Kf,?_⟩
  intro i
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  have hDelta :
      ‖(if i=k then f x else 0)-(if i=k then f y else 0)‖≤
        (Kf : ℝ)*dist x y^(γ : ℝ) := by
    split_ifs with hik
    · simpa only [dist_eq_norm] using hf.dist_le hx hy
    · simp only [sub_self,norm_zero]
      positivity
  have hRowNorm : ‖(∑ j,b i j x*G j x)-(∑ j,b i j y*G j y)‖≤
      ((∑ j,Cb i j : ℝ≥0) : ℝ)*dist x y^(γ : ℝ) := by
    simpa only [dist_eq_norm] using (hRow i).dist_le hx hy
  have hCi : ((∑ j,Cb i j : ℝ≥0) : ℝ)≤
      ((∑ i,∑ j,Cb i j : ℝ≥0) : ℝ) := by
    exact_mod_cast Finset.single_le_sum
      (fun j (_ : j∈Finset.univ) =>
        (show (0 : ℝ≥0)≤∑ l,Cb j l from bot_le)) (Finset.mem_univ i)
  calc
    _ = ‖((∑ j,b i j x*G j x)-(∑ j,b i j y*G j y))+
        ((if i=k then f x else 0)-(if i=k then f y else 0))‖ := by
      rw [show -(∑ j,b i j x*G j x)-(if i=k then f x else 0)-
        (-(∑ j,b i j y*G j y)-(if i=k then f y else 0))=
        -(((∑ j,b i j x*G j x)-(∑ j,b i j y*G j y))+
          ((if i=k then f x else 0)-(if i=k then f y else 0))) by ring,norm_neg]
    _ ≤ ‖(∑ j,b i j x*G j x)-(∑ j,b i j y*G j y)‖+
        ‖(if i=k then f x else 0)-(if i=k then f y else 0)‖ := norm_add_le _ _
    _ ≤ ((∑ j,Cb i j : ℝ≥0) : ℝ)*dist x y^(γ : ℝ)+
        (Kf : ℝ)*dist x y^(γ : ℝ) := add_le_add hRowNorm hDelta
    _ ≤ ((∑ i,∑ j,Cb i j : ℝ≥0) : ℝ)*dist x y^(γ : ℝ)+
        (Kf : ℝ)*dist x y^(γ : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_right hCi (Real.rpow_nonneg dist_nonneg _)) le_rfl
    _ = _ := by rw [NNReal.coe_add];ring

end WeightedCalderon.CriticalRegularity
