module
public import ActualBoundedC2HolderNorm
public import SmoothCompactHolderBounds
import Mathlib.Tactic
/-! Quantitative actual lower-jet Holder bounds from a FULL C2,alpha budget,
and actual finite budgets for a fixed smooth compact map. Costs of fixed
coordinate maps are derived before every unknown C2,alpha function.
Codex AI; Mathlib mean value and actual jet norms,
and the attributed bounded-Lipschitz Holder proof, are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem actual_C2_holder_all_jet_bounds
    (f : E → F) (hf : ContDiff ℝ 2 f) (M a : ℝ≥0) (ha : a ≤ 1)
    (hCap : ∀ j ≤ 2,∀ x,‖iteratedFDeriv ℝ j f x‖ ≤ (M : ℝ))
    (hTop : HolderWith M a (iteratedFDeriv ℝ 2 f)) :
    ∀ j ≤ 2,HolderWith (3*M) a (iteratedFDeriv ℝ j f) := by
  intro j hj
  by_cases hLow : j ≤ 1
  · letI : NormedAddCommGroup (E [×j]→L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (E [×j]→L[ℝ] F) := inferInstance
    have hDiff : Differentiable ℝ (iteratedFDeriv ℝ j f) :=
      hf.differentiable_iteratedFDeriv (by exact_mod_cast (show j < 2 by omega))
    have hDer (x : E) : ‖fderiv ℝ (iteratedFDeriv ℝ j f) x‖₊ ≤ M := by
      have h := hCap (j+1) (by omega) x
      rw [←norm_fderiv_iteratedFDeriv] at h
      exact_mod_cast h
    have hLip : LipschitzWith M (iteratedFDeriv ℝ j f) :=
      lipschitzWith_of_nnnorm_fderiv_le hDiff hDer
    have hH := holderWith_of_bounded_lipschitz
      (iteratedFDeriv ℝ j f) M M a ha hLip (hCap j hj)
    have he : M+2*M=3*M := by ring
    exact he ▸ hH
  · have hj2 : j=2 := by omega
    subst j
    exact holderOnWith_univ.mp ((hTop.holderOnWith univ).mono_const (by
      have : M ≤ 3*M := by nlinarith [M.coe_nonneg]
      exact this))

theorem exists_actual_smooth_compact_finite_holder_budget
    (f : E → F) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (d : ℕ) (a : ℝ≥0) (ha : a ≤ 1) :
    ∃ M : ℝ≥0,0 < M ∧
      (∀ j ≤ d,∀ x,‖iteratedFDeriv ℝ j f x‖ ≤ (M : ℝ)) ∧
      ∀ j ≤ d,HolderWith M a (iteratedFDeriv ℝ j f) := by
  classical
  have hEach (j : Fin (d+1)) :
      ∃ C M : ℝ≥0,HolderWith C a (iteratedFDeriv ℝ (j : ℕ) f) ∧
        ∀ x,‖iteratedFDeriv ℝ (j : ℕ) f x‖ ≤ (M : ℝ) := by
    letI : NormedAddCommGroup (E [×(j : ℕ)]→L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (E [×(j : ℕ)]→L[ℝ] F) := inferInstance
    exact exists_global_holder_bound_of_smooth_compact
      (iteratedFDeriv ℝ (j : ℕ) f) (hf.iteratedFDeriv_right (by simp))
      (hfc.iteratedFDeriv j) a ha
  choose C M hH hM using hEach
  let B : ℝ≥0 := 1+∑ j : Fin (d+1),(C j+M j)
  have hTerm (j : Fin (d+1)) : C j+M j ≤ B := by
    have hS : C j+M j ≤ ∑ q : Fin (d+1),(C q+M q) :=
      Finset.single_le_sum (f := fun q : Fin (d+1) => (C q+M q : ℝ≥0))
        (fun _ _ => zero_le) (Finset.mem_univ j)
    exact hS.trans (le_add_of_nonneg_left zero_le_one)
  have hC (j : Fin (d+1)) : C j ≤ B :=
    (le_add_of_nonneg_right (show 0 ≤ M j from zero_le)).trans (hTerm j)
  have hMb (j : Fin (d+1)) : M j ≤ B :=
    (le_add_of_nonneg_left (show 0 ≤ C j from zero_le)).trans (hTerm j)
  refine ⟨B,by dsimp only [B];positivity,?_,?_⟩
  · intro j hj x
    let q : Fin (d+1) := ⟨j,by omega⟩
    exact (hM q x).trans (by exact_mod_cast hMb q)
  · intro j hj
    let q : Fin (d+1) := ⟨j,by omega⟩
    exact holderOnWith_univ.mp (((hH q).holderOnWith univ).mono_const (hC q))

end WeightedCalderon.CriticalRegularity
