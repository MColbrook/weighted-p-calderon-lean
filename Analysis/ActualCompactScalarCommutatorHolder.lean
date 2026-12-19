module
public import ActualFlatScalarCommutatorHolder
/-! True compact (possibly nonconvex) SAME-exponent commutator forcing.
Actual compact Holder bounds derive every value budget. Root's checked finite
bilinear/sum proof is reused with attribution; no derivative of the scalar
source or supplied norm budget is assumed. New compact assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric SobolevSpace
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_actual_compact_scalar_commutator_holder
    (S : Set E) (hS : IsCompact S)
    (b : Fin n → Fin n → E→ℝ)
    (G : Fin n → E→ℝ) (f : E→ℝ)
    {Kb Kg Kf γ : ℝ≥0} (hγ0 : 0<γ)
    (hb : ∀ i j,HolderOnWith Kb γ (b i j) S)
    (hG : ∀ j,HolderOnWith Kg γ (G j) S)
    (hf : HolderOnWith Kf γ f S)
    (k : Fin n) :
    ∃ C : ℝ≥0,∀ i,HolderOnWith C γ
      (fun x => -(∑ j,b i j x*G j x)-(if i=k then f x else 0))
      S := by
  classical
  have hB (i j : Fin n) : ∃ B : ℝ≥0,∀ x∈S,‖b i j x‖≤(B : ℝ) := by
    obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn ((hb i j).continuousOn hγ0)
    exact ⟨⟨max B 0,le_max_right _ _⟩,fun x hx => (hB x hx).trans (le_max_left _ _)⟩
  have hGB (j : Fin n) : ∃ B : ℝ≥0,∀ x∈S,‖G j x‖≤(B : ℝ) := by
    obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn ((hG j).continuousOn hγ0)
    exact ⟨⟨max B 0,le_max_right _ _⟩,fun x hx => (hB x hx).trans (le_max_left _ _)⟩
  choose Mb hMb using hB
  choose Mg hMg using hGB
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let Cb (i j : Fin n) : ℝ≥0 := ‖B‖₊*(Mb i j*Kg+Mg j*Kb)
  have hProd (i j : Fin n) : HolderOnWith (Cb i j) γ
      (fun x => b i j x*G j x) S := by
    simpa only [B,ContinuousLinearMap.lsmul_apply,smul_eq_mul] using
      holderOnWith_bilinear_of_bounds B S (b i j) (G j) Kb Kg (Mb i j) (Mg j) γ
        (hb i j) (hG j) (hMb i j) (hMg j)
  have hRow (i : Fin n) : HolderOnWith (∑ j,Cb i j) γ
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
