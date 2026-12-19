module
public import ActualAppliedDerivativeHolder
public import PDE.Elliptic.Regularity.Interior.Schauder.HigherOrder.HolderCalculus
/-! Real first-derivative Holder control of a smooth scalar composition.
All compact parameter and operator budgets are derived from the ACTUAL C1
parameter map and ACTUAL C2 outer scalar. The true chain rule identifies the
result with the actual derivative; no composed derivative certificate is input.
Only C2 of the outer scalar is needed for the initial implicit bootstrap.
Attributed project compact applied-operator and pinned PDEAtlas Holder calculus,
Mathlib real chain rule and continuous-linear composition reused; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open PDE.Elliptic.Regularity.Schauder
open scoped NNReal ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem exists_actual_compact_C1_holder_derivative_of_C2_scalar_composition
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Set E) (hK : IsCompact K) (hConv : Convex ℝ K)
    (u : F → ℝ) (hu : ContDiff ℝ 2 u) (g : E → F) (hg : ContDiff ℝ 1 g)
    (Cg β : ℝ≥0) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hDg : HolderOnWith Cg β (fderiv ℝ g) K) :
    ∃ C : ℝ≥0,HolderOnWith C β (fderiv ℝ (u ∘ g)) K := by
  obtain ⟨CP,hParam⟩ := exists_holderOnWith_of_contDiffOn hK hConv hg.contDiffOn hβ1
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  obtain ⟨CU,hCU⟩ := exists_holderOnWith_comp_of_contDiff hK hg.continuous.continuousOn hParam hDu
  let L : (F →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ E F ℝ
  let D : E → (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] ℝ) := fun x => L (fderiv ℝ u (g x))
  have hNorm (A : F →L[ℝ] ℝ) : ‖L A‖ ≤ ‖A‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
    intro V
    exact ContinuousLinearMap.opNorm_comp_le A V
  have hD : HolderOnWith CU β D K := by
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    have hxy : ‖fderiv ℝ u (g x)-fderiv ℝ u (g y)‖ ≤
        (CU : ℝ)*dist x y^(β : ℝ) := by
      simpa only [Function.comp_def,dist_eq_norm] using! hCU.dist_le hx hy
    change ‖L (fderiv ℝ u (g x))-L (fderiv ℝ u (g y))‖ ≤ _
    calc
      _ = ‖L (fderiv ℝ u (g x)-fderiv ℝ u (g y))‖ := by rw [map_sub]
      _ ≤ ‖fderiv ℝ u (g x)-fderiv ℝ u (g y)‖ := hNorm _
      _ ≤ _ := hxy
  obtain ⟨C,hC⟩ := exists_actual_applied_operator_holder_on_compact K hK D
    (fderiv ℝ g) CU Cg β hβ hD hDg
  have hChain : ∀ x,fderiv ℝ (u ∘ g) x=D x (fderiv ℝ g x) := by
    intro x
    exact ((hu.differentiable (by norm_num) (g x)).hasFDerivAt.comp x
      (hg.differentiable (by norm_num) x).hasFDerivAt).fderiv
  refine ⟨C,?_⟩
  intro x hx y hy
  change edist (fderiv ℝ (u ∘ g) x) (fderiv ℝ (u ∘ g) y) ≤ _
  rw [hChain x,hChain y]
  exact hC x hx y hy

end WeightedCalderon.CriticalRegularity
