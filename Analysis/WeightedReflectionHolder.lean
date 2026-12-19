module
public import HalfspaceHolderPatch
public import PDE.Spaces.Sobolev.Extension.HalfSpace.Reflection.HigherOrder.ClassicalJets
import Mathlib.Tactic

/-! The literal finite weighted SCALAR reflection preserves its first-jet
Holder exponent. Constants are constructed before the scalar and derivative
fields. The same reflected scalar is globally C1, agrees on the closed
halfspace and has a globally Holder ACTUAL Frechet derivative. This is a
classical extension lemma from actual first-jet data, not a derivation of
original nonlinear boundary regularity. Codex AI; attributed reuse of
pinned PDEAtlas reflection moments/actual derivative theorem (Apache-2.0)
and Mathlib metric Holder/continuous-linear-map calculus (Apache-2.0). -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open SobolevSpace.GraphSpace.HigherOrderReflection
open scoped NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false

private theorem holderWith_finite_sum
    {X Y J : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]
    (a : ℝ≥0) (s : Finset J) (C : J → ℝ≥0) (f : J → X → Y)
    (hf : ∀ j,HolderWith (C j) a (f j)) :
    HolderWith (∑ j ∈ s,C j) a (fun x => ∑ j ∈ s,f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x y
    simp only [Finset.sum_empty,edist_self,ENNReal.coe_zero,zero_mul,le_refl]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    convert! (hf j).add ih using 1 <;> ext x <;> rfl

theorem exists_uniform_reflected_derivative_holder_constant
    {n : ℕ} (i : Fin n) (K : ℕ) (hK : 1≤K) (C a : ℝ≥0) :
    ∃ Cref : ℝ≥0,∀ F : EuclideanSpace ℝ (Fin n) →
        (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
      HolderOnWith C a F {x | 0≤x i} →
      HolderWith Cref a (fun x =>
        if x i<0 then
          ∑ j,reflectionCoeff K j •
            ((F (normalDilation i (reflectionNode K j) x)).comp
              (normalDilation i (reflectionNode K j)))
        else F x) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let D (j : Fin (K+1)) : E →L[ℝ] E := normalDilation i (reflectionNode K j)
  let B (j : Fin (K+1)) : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    reflectionCoeff K j • ((ContinuousLinearMap.compL ℝ E E ℝ).flip (D j))
  let Ct (j : Fin (K+1)) : ℝ≥0 := ‖B j‖₊*(C*‖D j‖₊^(a : ℝ))
  let Cr : ℝ≥0 := ∑ j,Ct j
  refine ⟨Cr+C,?_⟩
  intro F hF
  let S : Set E := {x | x i≤0}
  have hMapped (j : Fin (K+1)) : MapsTo (D j) S {x | 0≤x i} := by
    intro x hx
    change 0≤normalDilation i (reflectionNode K j) x i
    simpa only [normalDilation_apply,ite_true] using
      mul_nonneg_of_nonpos_of_nonpos (reflectionNode_neg K j).le hx
  have hComp (j : Fin (K+1)) :
      HolderOnWith (C*‖D j‖₊^(a : ℝ)) a (fun x => F (D j x)) S := by
    simpa only [Function.comp_def,mul_one] using
      hF.comp ((D j).lipschitz.holderWith.holderOnWith S) (hMapped j)
  have hTerm (j : Fin (K+1)) :
      HolderOnWith (Ct j) a (fun x => B j (F (D j x))) S := by
    simpa only [Ct,Function.comp_def,NNReal.coe_one,NNReal.rpow_one,one_mul] using
      (B j).lipschitz.holderWith.comp_holderOnWith (hComp j)
  have hSum : HolderOnWith Cr a (fun x => ∑ j,B j (F (D j x))) S := by
    apply HolderWith.restrict_iff.mp
    exact holderWith_finite_sum a Finset.univ Ct
      (fun j (x : S) => B j (F (D j (x : E)))) (fun j => (hTerm j).holderWith)
  change HolderOnWith Cr a (fun x => ∑ j,reflectionCoeff K j •
    ((F (normalDilation i (reflectionNode K j) x)).comp
      (normalDilation i (reflectionNode K j)))) {x | x i≤0} at hSum
  have hFace (x : E) (hx : x i=0) :
      (∑ j,reflectionCoeff K j •
        ((F (normalDilation i (reflectionNode K j) x)).comp
          (normalDilation i (reflectionNode K j))))=F x := by
    simp only [normalDilation_eq_self i _ x hx,←ContinuousLinearMap.comp_smul]
    rw [←ContinuousLinearMap.comp_finsetSum,
      sum_reflectionCoeff_smul_normalDilation i hK,ContinuousLinearMap.comp_id]
  simpa only [EuclideanSpace.coe_proj] using
    holderWith_piecewise_linear_halfspaces (EuclideanSpace.proj i)
      (fun x => ∑ j,reflectionCoeff K j •
        ((F (normalDilation i (reflectionNode K j) x)).comp
          (normalDilation i (reflectionNode K j))))
      F Cr C a hSum hF hFace

theorem exists_uniform_scalar_halfspace_C1_holder_extension_constant
    {n : ℕ} (i : Fin n) (C a : ℝ≥0) :
    ∃ Cext : ℝ≥0,
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
        (F : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)),
      Continuous F → HolderOnWith C a F {x | 0≤x i} →
      (∀ x,0≤x i → HasFDerivWithinAt f (F x) {y | 0≤y i} x) →
      ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ 1 g ∧ EqOn g f {x | 0≤x i} ∧
          HolderWith Cext a (fderiv ℝ g) := by
  classical
  obtain ⟨Cext,hRef⟩ := exists_uniform_reflected_derivative_holder_constant i 1 le_rfl C a
  refine ⟨Cext,?_⟩
  intro f F hCont hHolder hDeriv
  let g := weightedReflectionFun i 1 f
  have hg : ContDiff ℝ 1 g :=
    contDiff_succ_weightedReflectionFun i 0 (contDiff_zero.mpr hCont) hDeriv
  have hEq : EqOn g f {x | 0≤x i} := by
    intro x hx
    change 0 <= x i at hx
    simp only [g,weightedReflectionFun,if_neg (not_lt.mpr hx)]
  have hd : fderiv ℝ g = fun x =>
      if x i<0 then
        ∑ j,reflectionCoeff 1 j •
          ((F (normalDilation i (reflectionNode 1 j) x)).comp
            (normalDilation i (reflectionNode 1 j)))
      else F x := by
    funext x
    exact (hasFDerivAt_weightedReflectionFun i (by norm_num : 1≤1) hDeriv x).fderiv
  refine ⟨g,hg,hEq,?_⟩
  rw [hd]
  exact hRef F hHolder

end WeightedCalderon.CriticalRegularity
