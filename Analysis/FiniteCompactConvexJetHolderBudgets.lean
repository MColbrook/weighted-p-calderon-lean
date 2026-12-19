module
public import PDE.Elliptic.Regularity.Interior.Schauder.HigherOrder.HolderCalculus
public import BoundedHolderOperations
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic

/-! ACTUAL finite jet budgets on a compact CONVEX real set, without compact
support or extra regularity of the input. Continuity bounds all finite jets;
genuine C1 of lower jets gives same-a Holder control there. Only the actual
TOP jet Holder hypothesis remains an input. Arbitrary real normed vector
codomains are supported. Codex AI; attributed
Mathlib compact derivative continuity and PDEAtlas real Holder/MVT reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open PDE.Elliptic.Regularity.Schauder
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_Ck_compact_jet_norm_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (K : Set E) (hK : IsCompact K) (f : E → F) (hf : ContDiff ℝ k f) :
    ∃ M : ℝ,0≤M ∧ ∀ j≤k,∀ x∈K,‖iteratedFDeriv ℝ j f x‖≤M := by
  classical
  have hEach (j : Fin (k+1)) : ∃ M : ℝ,∀ x∈K,‖iteratedFDeriv ℝ j.val f x‖≤M :=
    hK.exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ j.isLt)).continuousOn
  choose A hA using hEach
  let M := 1+∑ j : Fin (k+1),max (A j) 0
  have hM : 0≤M := by dsimp[M];positivity
  refine ⟨M,hM,?_⟩
  intro j hj x hx
  let i : Fin (k+1) := ⟨j,by omega⟩
  have hs : max (A i) 0≤∑ t : Fin (k+1),max (A t) 0 :=
    Finset.single_le_sum (fun t _ => le_max_right (A t) 0) (Finset.mem_univ i)
  exact (hA i x hx).trans ((le_max_left _ _).trans
    (hs.trans (le_add_of_nonneg_left zero_le_one)))

theorem exists_actual_Ck_compact_convex_all_jet_holder_budgets
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (K : Set E) (hK : IsCompact K) (hConv : Convex ℝ K)
    (f : E → F) (hf : ContDiff ℝ k f) (C a : ℝ≥0) (ha : a≤1)
    (hTop : HolderOnWith C a (iteratedFDeriv ℝ k f) K) :
    ∃ M A : ℝ≥0,
      (∀ j≤k,∀ x∈K,‖iteratedFDeriv ℝ j f x‖≤(M : ℝ)) ∧
      ∀ j≤k,HolderOnWith A a (iteratedFDeriv ℝ j f) K := by
  classical
  obtain ⟨M,hM,hCap⟩ := exists_actual_Ck_compact_jet_norm_bound k K hK f hf
  let M0 : ℝ≥0 := ⟨M,hM⟩
  have hEach (j : Fin (k+1)) : ∃ A : ℝ≥0,
      HolderOnWith A a (iteratedFDeriv ℝ j.val f) K := by
    by_cases hj : j.val=k
    · refine ⟨C,?_⟩
      exact (congrArg (fun l : ℕ => HolderOnWith C a (iteratedFDeriv ℝ l f) K) hj).mpr hTop
    · have hjk : j.val<k := by omega
      have hD : ContDiff ℝ 1 (iteratedFDeriv ℝ j.val f) :=
        hf.iteratedFDeriv_right (by exact_mod_cast (show 1+j.val≤k by omega))
      exact exists_holderOnWith_of_contDiffOn hK hConv hD.contDiffOn ha
  choose A hA using hEach
  let B : ℝ≥0 := ∑ i,A i
  refine ⟨M0,B,hCap,?_⟩
  intro j hj
  let i : Fin (k+1) := ⟨j,by omega⟩
  have hi : A i≤B :=
    Finset.single_le_sum (fun l _ => (by positivity : (0 : ℝ≥0)≤A l)) (Finset.mem_univ i)
  exact (hA i).mono_const hi

theorem exists_actual_Ck_succ_compact_convex_jet_holder_budgets
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (K : Set E) (hK : IsCompact K) (hConv : Convex ℝ K)
    (f : E → F) (hf : ContDiff ℝ (k+1) f) (a : ℝ≥0) (ha : a≤1) :
    ∃ M A : ℝ≥0,
      (∀ j≤k,∀ x∈K,‖iteratedFDeriv ℝ j f x‖≤(M : ℝ)) ∧
      ∀ j≤k,HolderOnWith A a (iteratedFDeriv ℝ j f) K := by
  have hD : ContDiff ℝ 1 (iteratedFDeriv ℝ k f) :=
    hf.iteratedFDeriv_right (by exact_mod_cast (show 1+k≤k+1 by omega))
  obtain ⟨C,hC⟩ := exists_holderOnWith_of_contDiffOn hK hConv hD.contDiffOn ha
  exact exists_actual_Ck_compact_convex_all_jet_holder_budgets k K hK hConv f
    (hf.of_le (by simp)) C a ha hC

end WeightedCalderon.CriticalRegularity
