module
public import FiniteScalarProductJetHolder
public import FiniteCompactLowerJetHolderBudgets
public import SupportedHolderPatch
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A genuine finite-order SCALAR cutoff preserves ACTUAL top-jet Holder
control on its true support room. All lower jet budgets are DERIVED from
actual compact Ck regularity; higher differentiability of G is not assumed.
The actual derivative support and a real compact separation radius globalize
the resulting scalar product top-jet Holder bound on arbitrary S.
Codex AI; attributed Mathlib genuine derivative
product norm estimates/support and Root supported Holder patching reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_supported_finite_scalar_cutoff_top_holder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (S U : Set E) (hU : IsOpen U)
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U)
    (G : E → ℝ) (hG : ContDiff ℝ k G) (hGc : HasCompactSupport G)
    (C a : ℝ≥0) (ha : a ≤ 1)
    (hTop : HolderOnWith C a (iteratedFDeriv ℝ k G) (S∩U)) :
    ∃ A : ℝ≥0,
      ContDiff ℝ k (fun x => χ x*G x) ∧
      HasCompactSupport (fun x => χ x*G x) ∧
      tsupport (fun x => χ x*G x) ⊆ U ∧
      HolderOnWith A a (iteratedFDeriv ℝ k (fun x => χ x*G x)) S := by
  obtain ⟨Mχ,Aχ,hMχ,hAχ⟩ := exists_actual_compact_Ck_succ_global_jet_holder_budgets
    k χ (hχ.of_le (by simp)) hχc a ha
  obtain ⟨MG,AG,hMG,hAG⟩ := exists_actual_compact_Ck_all_jet_holder_budgets
    k (S∩U) G hG hGc a C ha hTop
  let H := fun x => χ x*G x
  have hH : ContDiff ℝ k H := (hχ.of_le (by simp)).mul hG
  have hHc : HasCompactSupport H := hχc.mul_right
  have hHU : tsupport H ⊆ U := tsupport_mul_subset_left.trans hχU
  let CP : ℝ≥0 := (∑ j ∈ Finset.range (k+1),(k.choose j : ℝ≥0))*(Aχ*MG+AG*Mχ)
  have hLocal : HolderOnWith CP a (iteratedFDeriv ℝ k H) (S∩U) :=
    actual_finite_scalar_product_top_jet_holder_of_all_jet_bounds
      k (S∩U) χ G (hχ.of_le (by simp)) hG Aχ AG Mχ MG a
      (fun j hj => (hAχ j hj).holderOnWith (S∩U)) hAG
      (fun j hj x _ => hMχ j hj x) (fun j hj x _ => hMG j hj x)
  obtain ⟨M,hM,hCap⟩ := exists_actual_finite_order_compact_jet_bound k H hH hHc
  let M0 : ℝ≥0 := ⟨M,hM⟩
  have hSupp : tsupport (iteratedFDeriv ℝ k H) ⊆ tsupport χ :=
    (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := H) k).trans tsupport_mul_subset_left
  obtain ⟨A,hA⟩ := exists_uniform_supported_holder_constant
    (F := ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ)
    (tsupport χ) U S hχc hU hχU CP a M0
  have hGlobal : HolderOnWith A a (iteratedFDeriv ℝ k H) S := by
    apply hA
    · intro x hx
      exact image_eq_zero_of_notMem_tsupport (fun ht => hx (hSupp ht))
    · intro x hx
      exact hCap k le_rfl x
    · exact hLocal
  exact ⟨A,hH,hHc,hHU,hGlobal⟩

end WeightedCalderon.CriticalRegularity
