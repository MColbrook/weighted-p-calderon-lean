module
public import FiniteBilinearProductJetHolder
public import FiniteCompactConvexJetHolderBudgets
public import ActualIteratedDerivativeHolderTransport
public import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic

/-! ACTUAL finite-order same-exponent Holder composition on a compact
CONVEX set, for arbitrary real normed vector codomains. Only the ACTUAL
top derivative of the inner Ck map is supplied; all lower jet norms and
Holder budgets are DERIVED. The outer map needs only global C(k+1).
For k=r+1, the actual derivative is the bounded-bilinear composition of
Douter(inner) and Dinner; the first factor is C(r+1) and the second has
the supplied actual top Holder jet, via the genuine curry isometry.
This avoids assuming a Faà di Bruno formula or composed jet certificate.
Codex AI; attributed Mathlib actual chain rule,
curry-right isometry and bounded-bilinear derivative estimates, and pinned
PDEAtlas compact-image Holder composition / convex MVT, are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open PDE.Elliptic.Regularity.Schauder
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_finite_order_comp_top_jet_holder
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (k : ℕ) (K : Set E) (hK : IsCompact K) (hConv : Convex ℝ K)
    (g : E → F) (u : F → G) (hg : ContDiff ℝ k g)
    (hu : ContDiff ℝ (k+1) u) (C a : ℝ≥0) (ha : a≤1)
    (hTop : HolderOnWith C a (iteratedFDeriv ℝ k g) K) :
    ∃ A : ℝ≥0,HolderOnWith A a (iteratedFDeriv ℝ k (u ∘ g)) K := by
  cases k with
  | zero =>
      have hGH : HolderOnWith C a g K :=
        (actual_holderOn_iteratedFDeriv_zero_iff g K C a).mp hTop
      obtain ⟨A,hA⟩ := exists_holderOnWith_comp_of_contDiff hK
        hg.continuous.continuousOn hGH (by simpa using hu)
      exact ⟨A,(actual_holderOn_iteratedFDeriv_zero_iff (u ∘ g) K A a).mpr hA⟩
  | succ r =>
      let A : E → (F →L[ℝ] G) := (fderiv ℝ u) ∘ g
      let B : E → (E →L[ℝ] F) := fderiv ℝ g
      have hDu : ContDiff ℝ (r+1) (fderiv ℝ u) :=
        hu.fderiv_right (m := r+1) (by simp [Nat.succ_eq_add_one])
      have hA : ContDiff ℝ (r+1) A := hDu.comp hg
      have hB : ContDiff ℝ r B :=
        hg.fderiv_right (m := r) (by simp [Nat.succ_eq_add_one])
      have hBT : HolderOnWith C a (iteratedFDeriv ℝ r B) K :=
        (actual_holderOn_iteratedFDeriv_fderiv_iff r g K C a).mpr hTop
      obtain ⟨MA,CA,hACap,hAH⟩ :=
        exists_actual_Ck_succ_compact_convex_jet_holder_budgets
          r K hK hConv A hA a ha
      obtain ⟨MB,CB,hBCap,hBH⟩ :=
        exists_actual_Ck_compact_convex_all_jet_holder_budgets
          r K hK hConv B hB C a ha hBT
      let L : (F →L[ℝ] G) →L[ℝ] (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] G) :=
        ContinuousLinearMap.compL ℝ E F G
      have hProduct :=
        actual_finite_bilinear_top_jet_holder_of_all_jet_bounds
          r L K A B (hA.of_le (by simp)) hB CA CB MA MB a hAH hBH hACap hBCap
      have hChain : fderiv ℝ (u ∘ g)=fun x => L (A x) (B x) := by
        funext x
        have huD : DifferentiableAt ℝ u (g x) :=
          hu.differentiable (by simp) (g x)
        have hgD : DifferentiableAt ℝ g x :=
          hg.differentiable (by simp) x
        exact (huD.hasFDerivAt.comp x hgD.hasFDerivAt).fderiv
      rw [←hChain] at hProduct
      exact ⟨_,(actual_holderOn_iteratedFDeriv_fderiv_iff r (u ∘ g) K _ a).mp hProduct⟩

theorem exists_actual_finite_order_comp_all_jet_holder_budgets
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (k : ℕ) (K : Set E) (hK : IsCompact K) (hConv : Convex ℝ K)
    (g : E → F) (u : F → G) (hg : ContDiff ℝ k g)
    (hu : ContDiff ℝ (k+1) u) (C a : ℝ≥0) (ha : a≤1)
    (hTop : HolderOnWith C a (iteratedFDeriv ℝ k g) K) :
    ContDiff ℝ k (u ∘ g) ∧ ∃ M A : ℝ≥0,
      (∀ j≤k,∀ x∈K,‖iteratedFDeriv ℝ j (u ∘ g) x‖≤(M : ℝ)) ∧
      ∀ j≤k,HolderOnWith A a (iteratedFDeriv ℝ j (u ∘ g)) K := by
  have hComp : ContDiff ℝ k (u ∘ g) := (hu.of_le (by simp)).comp hg
  obtain ⟨A,hA⟩ := exists_actual_finite_order_comp_top_jet_holder
    k K hK hConv g u hg hu C a ha hTop
  exact ⟨hComp,exists_actual_Ck_compact_convex_all_jet_holder_budgets
    k K hK hConv (u ∘ g) hComp A a ha hA⟩

end WeightedCalderon.CriticalRegularity
