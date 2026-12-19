module
public import FiniteOrderCompactJetBounds
public import BoundedHolderOperations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Actual lower jets of a compact Ck scalar have genuine GLOBAL Lipschitz
and same-a Holder bounds; only the ACTUAL top jet Holder hypothesis remains
local. Compactness derives all norm bounds. These finite budgets support
actual scalar cutoff products without assuming extra regularity.
Codex AI; attributed Mathlib compact C1 Lipschitz,
iterated derivative support and Root bounded-Lipschitz Holder proof reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_compact_Ck_all_jet_holder_budgets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (S : Set E) (f : E → ℝ) (hf : ContDiff ℝ k f)
    (hc : HasCompactSupport f) (a C : ℝ≥0) (ha : a ≤ 1)
    (hTop : HolderOnWith C a (iteratedFDeriv ℝ k f) S) :
    ∃ M A : ℝ≥0,
      (∀ j ≤ k,∀ x,‖iteratedFDeriv ℝ j f x‖ ≤ (M : ℝ)) ∧
      ∀ j ≤ k,HolderOnWith A a (iteratedFDeriv ℝ j f) S := by
  classical
  obtain ⟨M,hM,hCap⟩ := exists_actual_finite_order_compact_jet_bound k f hf hc
  let M0 : ℝ≥0 := ⟨M,hM⟩
  have hEach (j : Fin (k+1)) : ∃ A : ℝ≥0,
      HolderOnWith A a (iteratedFDeriv ℝ j.val f) S := by
    by_cases hj : j.val=k
    · refine ⟨C,?_⟩
      exact (congrArg (fun l : ℕ => HolderOnWith C a (iteratedFDeriv ℝ l f) S) hj).mpr hTop
    · have hjk : j.val<k := by omega
      have hD : ContDiff ℝ 1 (iteratedFDeriv ℝ j.val f) :=
        hf.iteratedFDeriv_right (by exact_mod_cast (show 1+j.val≤k by omega))
      obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
        (hc.iteratedFDeriv j.val) hD (by simp)
      have hHolder := holderWith_of_bounded_lipschitz (iteratedFDeriv ℝ j.val f)
        L M0 a ha hL (fun x => hCap j.val hjk.le x)
      exact ⟨L+2*M0,hHolder.holderOnWith S⟩
  choose A hA using hEach
  let B : ℝ≥0 := ∑ i,A i
  refine ⟨M0,B,hCap,?_⟩
  intro j hj
  let i : Fin (k+1) := ⟨j,by omega⟩
  have hi : A i≤B :=
    Finset.single_le_sum (fun l _ => (by positivity : (0 : ℝ≥0) ≤ A l)) (Finset.mem_univ i)
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  have hxy : ‖iteratedFDeriv ℝ j f x-iteratedFDeriv ℝ j f y‖ ≤
      (A i : ℝ)*dist x y^(a : ℝ) := by
    simpa only [dist_eq_norm] using (hA i).dist_le hx hy
  exact hxy.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hi)
    (Real.rpow_nonneg dist_nonneg _))

theorem exists_actual_compact_Ck_succ_global_jet_holder_budgets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : E → ℝ) (hf : ContDiff ℝ (k+1) f)
    (hc : HasCompactSupport f) (a : ℝ≥0) (ha : a ≤ 1) :
    ∃ M A : ℝ≥0,
      (∀ j ≤ k,∀ x,‖iteratedFDeriv ℝ j f x‖ ≤ (M : ℝ)) ∧
      ∀ j ≤ k,HolderWith A a (iteratedFDeriv ℝ j f) := by
  have hfk : ContDiff ℝ k f := hf.of_le (by simp)
  obtain ⟨M,hM,hCap⟩ := exists_actual_finite_order_compact_jet_bound k f hfk hc
  let M0 : ℝ≥0 := ⟨M,hM⟩
  have hD : ContDiff ℝ 1 (iteratedFDeriv ℝ k f) :=
    hf.iteratedFDeriv_right (by exact_mod_cast (show 1+k≤k+1 by omega))
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (hc.iteratedFDeriv k) hD (by simp)
  have hTop := holderWith_of_bounded_lipschitz (iteratedFDeriv ℝ k f)
    L M0 a ha hL (fun x => hCap k le_rfl x)
  obtain ⟨M1,A,hBound,hHolder⟩ :=
    exists_actual_compact_Ck_all_jet_holder_budgets k univ f hfk hc a
      (L+2*M0) ha (hTop.holderOnWith univ)
  exact ⟨M1,A,hBound,fun j hj => holderOnWith_univ.mp (hHolder j hj)⟩

end WeightedCalderon.CriticalRegularity
