module
public import ClosedFiniteReflectionJets
public import FiniteMultilinearReflectionHolder

/-! Genuine finite Ck,alpha scalar extension from ACTUAL relative scalar
regularity and ACTUAL kth within-derivative Holder control. One literal
finite weighted scalar reflection has real ambient Ck regularity, actual
same-exponent top-jet Holder control and every correct lower jet on the
entire closed halfspace. The Holder constant is chosen BEFORE f.
Actual closed-side derivative identities derive face compatibility; no
gradient/jet/integration/extension certificate is input. Codex AI
Codex AI; attributed PDEAtlas and Mathlib proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open SobolevSpace.GraphSpace.HigherOrderReflection
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_weighted_scalar_reflection_congr_on_closed_upper
    {n : ℕ} (i : Fin n) (K : ℕ)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ)
    (hEq : EqOn f g {x | 0 ≤ x i}) :
    weightedReflectionFun i K f=weightedReflectionFun i K g := by
  classical
  funext x
  by_cases hx : x i<0
  · simp only [weightedReflectionFun,if_pos hx,reflectedJet,pow_zero,mul_one]
    apply Finset.sum_congr rfl
    intro j hj
    apply congrArg (fun t : ℝ => reflectionCoeff K j*t)
    apply hEq
    change 0 ≤ normalDilation i (reflectionNode K j) x i
    simpa only [normalDilation_apply,ite_true] using
      mul_nonneg_of_nonpos_of_nonpos (reflectionNode_neg K j).le hx.le
  · simp only [weightedReflectionFun,if_neg hx]
    exact hEq (le_of_not_gt hx)

theorem exists_uniform_actual_finite_order_closed_halfspace_holder_scalar_extension
    {n : ℕ} (i : Fin n) (k : ℕ) (C a : ℝ≥0) :
    ∃ Cext : ℝ≥0,∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ k f {x | 0 ≤ x i} →
      HolderOnWith C a (iteratedFDerivWithin ℝ k f {x | 0 ≤ x i}) {x | 0 ≤ x i} →
      ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ k g ∧ g=weightedReflectionFun i k f ∧ EqOn g f {x | 0 ≤ x i} ∧
        HolderWith Cext a (iteratedFDeriv ℝ k g) ∧
        ∀ j ≤ k,∀ x∈{x | 0 ≤ x i},
          iteratedFDeriv ℝ j g x=iteratedFDerivWithin ℝ j f {y | 0 ≤ y i} x := by
  obtain ⟨Cext,hRefHolder⟩ :=
    exists_uniform_finite_jet_reflection_holder_constant i k k C a
  refine ⟨Cext,?_⟩
  intro f hf hHolder
  obtain ⟨G,hG,hGEq⟩ :=
    exists_actual_finite_order_closed_halfspace_scalar_extension i k f hf
  let g := weightedReflectionFun i k G
  have hg : ContDiff ℝ k g :=
    actual_contDiff_finite_weighted_scalar_reflection i k k le_rfl G hG
  have hLiteral : g=weightedReflectionFun i k f :=
    actual_weighted_scalar_reflection_congr_on_closed_upper i k G f hGEq
  have hMatch : EqOn g f {x | 0 ≤ x i} := by
    intro x hx
    exact (weightedReflectionFun_eq_of_nonneg i k G x hx).trans (hGEq hx)
  have hUpperJet : ∀ x∈{x | 0 ≤ x i},
      iteratedFDeriv ℝ k G x=iteratedFDerivWithin ℝ k f {y | 0 ≤ y i} x := by
    intro x hx
    have hJ := hGEq.iteratedFDerivWithin (𝕜 := ℝ) k hx
    rw [iteratedFDerivWithin_eq_iteratedFDeriv
      (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace i) hG.contDiffAt hx] at hJ
    exact hJ
  have hGH : HolderOnWith C a (iteratedFDeriv ℝ k G) {x | 0 ≤ x i} := by
    intro x hx y hy
    simpa only [hUpperJet x hx,hUpperJet y hy] using hHolder x hx y hy
  have hLower := actual_iteratedFDeriv_weighted_reflection_on_closed_lower
    i k k le_rfl G hG
  have hUpper := actual_iteratedFDeriv_weighted_reflection_on_closed_upper
    i k k le_rfl G hG
  have hFace (x : EuclideanSpace ℝ (Fin n)) (hx : x i=0) :
      (∑ j,reflectionCoeff k j •
        (iteratedFDeriv ℝ k G (normalDilation i (reflectionNode k j) x)).compContinuousLinearMap
          (fun _ : Fin k => normalDilation i (reflectionNode k j)))=
        iteratedFDeriv ℝ k G x :=
    (hLower hx.le).symm.trans (hUpper hx.ge)
  have hFormula : iteratedFDeriv ℝ k g=fun x =>
      if x i<0 then
        ∑ j,reflectionCoeff k j •
          (iteratedFDeriv ℝ k G (normalDilation i (reflectionNode k j) x)).compContinuousLinearMap
            (fun _ : Fin k => normalDilation i (reflectionNode k j))
      else iteratedFDeriv ℝ k G x := by
    funext x
    by_cases hx : x i<0
    · simp only [if_pos hx]
      exact hLower hx.le
    · simp only [if_neg hx]
      exact hUpper (le_of_not_gt hx)
  have hActualHolder : HolderWith Cext a (iteratedFDeriv ℝ k g) := by
    rw [hFormula]
    exact hRefHolder (iteratedFDeriv ℝ k G) hGH hFace
  refine ⟨g,hg,hLiteral,hMatch,hActualHolder,?_⟩
  intro j hj x hx
  have hJ := hMatch.iteratedFDerivWithin (𝕜 := ℝ) j hx
  have hgj : ContDiff ℝ j g := hg.of_le (by exact_mod_cast hj)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv
    (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace i) hgj.contDiffAt hx] at hJ
  exact hJ

end WeightedCalderon.CriticalRegularity
