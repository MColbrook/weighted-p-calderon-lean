module
public import HalfspaceHolderPatch
public import PDE.Spaces.Sobolev.Extension.HalfSpace.Reflection.HigherOrder.ClassicalJets
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Tactic

/-! Same-exponent Holder control for a finite reflected actual multilinear-jet
field. The constant is chosen BEFORE the field. Face compatibility is explicit
in this auxiliary lemma; the genuine scalar extension derives it from actual
Ck regularity and its real derivative identities. Codex AI
Codex AI; attributed Root linear-halfspace Holder gluing and
finite-sum proof, Mathlib bounded multilinear composition and PDEAtlas
reflection dilations reused. No scalar/PDE regularity promotion in this lemma. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open SobolevSpace.GraphSpace.HigherOrderReflection
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem finite_holder_jet_sum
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

theorem exists_uniform_finite_jet_reflection_holder_constant
    {n : ℕ} (i : Fin n) (K r : ℕ) (C a : ℝ≥0) :
    ∃ Cref : ℝ≥0,∀ F : EuclideanSpace ℝ (Fin n) →
        ContinuousMultilinearMap ℝ (fun _ : Fin r => EuclideanSpace ℝ (Fin n)) ℝ,
      HolderOnWith C a F {x | 0 ≤ x i} →
      (∀ x : EuclideanSpace ℝ (Fin n),x i=0 →
        (∑ j,reflectionCoeff K j •
          (F (normalDilation i (reflectionNode K j) x)).compContinuousLinearMap
            (fun _ : Fin r => normalDilation i (reflectionNode K j)))=F x) →
      HolderWith Cref a (fun x =>
        if x i<0 then
          ∑ j,reflectionCoeff K j •
            (F (normalDilation i (reflectionNode K j) x)).compContinuousLinearMap
              (fun _ : Fin r => normalDilation i (reflectionNode K j))
        else F x) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let M := ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℝ
  letI : NormedAddCommGroup M := inferInstance
  letI : NormedSpace ℝ M := inferInstance
  let A (j : Fin (K+1)) : E →L[ℝ] E := normalDilation i (reflectionNode K j)
  let B (j : Fin (K+1)) : M →L[ℝ] M :=
    reflectionCoeff K j •
      ContinuousMultilinearMap.compContinuousLinearMapL
        (𝕜 := ℝ) (F := ℝ) (fun _ : Fin r => A j)
  let Ct (j : Fin (K+1)) : ℝ≥0 := ‖B j‖₊*(C*‖A j‖₊^(a : ℝ))
  let Cr : ℝ≥0 := ∑ j,Ct j
  refine ⟨Cr+C,?_⟩
  intro F hF hFace
  let S : Set E := {x | x i ≤ 0}
  have hMap (j : Fin (K+1)) : MapsTo (A j) S {x | 0 ≤ x i} := by
    intro x hx
    change 0 ≤ normalDilation i (reflectionNode K j) x i
    simpa only [normalDilation_apply,ite_true] using
      mul_nonneg_of_nonpos_of_nonpos (reflectionNode_neg K j).le hx
  have hComp (j : Fin (K+1)) :
      HolderOnWith (C*‖A j‖₊^(a : ℝ)) a (fun x => F (A j x)) S := by
    simpa only [Function.comp_def,mul_one] using
      hF.comp ((A j).lipschitz.holderWith.holderOnWith S) (hMap j)
  have hTerm (j : Fin (K+1)) :
      HolderOnWith (Ct j) a (fun x => B j (F (A j x))) S := by
    simpa only [Ct,Function.comp_def,NNReal.coe_one,NNReal.rpow_one,one_mul] using
      (B j).lipschitz.holderWith.comp_holderOnWith (hComp j)
  have hSum : HolderOnWith Cr a (fun x => ∑ j,B j (F (A j x))) S := by
    apply HolderWith.restrict_iff.mp
    exact finite_holder_jet_sum a Finset.univ Ct
      (fun j (x : S) => B j (F (A j (x : E)))) (fun j => (hTerm j).holderWith)
  change HolderOnWith Cr a (fun x => ∑ j,reflectionCoeff K j •
    (F (normalDilation i (reflectionNode K j) x)).compContinuousLinearMap
      (fun _ : Fin r => normalDilation i (reflectionNode K j))) {x | x i ≤ 0} at hSum
  simpa only [EuclideanSpace.coe_proj] using
    holderWith_piecewise_linear_halfspaces (EuclideanSpace.proj i)
      (fun x => ∑ j,reflectionCoeff K j •
        (F (normalDilation i (reflectionNode K j) x)).compContinuousLinearMap
          (fun _ : Fin r => normalDilation i (reflectionNode K j)))
      F Cr C a hSum hF hFace

end WeightedCalderon.CriticalRegularity
