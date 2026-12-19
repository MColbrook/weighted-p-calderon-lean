module
public import PDE.Spaces.Sobolev.Extension.VectorValued.HalfSpace.Operator
public import PDE.Spaces.Sobolev.GraphSpace.VectorValued.Derivatives
/-! A fixed weighted normal reflection simultaneously acts on all lower Sobolev
orders. The genuine weak derivative and finite-coordinate construction is adapted
from PDEAtlas Team's Apache-2.0 VectorValued.HalfSpace.Operator. The reflection
moment order M is independent of the graph order j. Codex AI. -/
@[expose] public noncomputable section
open Set MeasureTheory TopologicalSpace
open scoped ENNReal Sobolev
namespace WeightedCalderon.CommonSobolevExtension
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.VectorValued
open SobolevSpace.VectorValued.HigherOrderReflection
set_option autoImplicit false
variable (n M j : ℕ) [Fact (0 < n)] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def fixedWeightedReflectAmbient :
    SobolevSpace.VectorValued.WkpAmbientOn n j p
      ⟨ℝ^n₊, HalfSpace.isOpen_upper n⟩ F →L[ℝ]
    SobolevSpace.VectorValued.WkpAmbientOn n j p ⊤ F :=
  (PiLp.continuousLinearEquiv p ℝ
    (fun _ : DerivIndex n j ↦ Lp F p (domainMeasure n univ))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a ↦
      (weightedExtendLp n M p (a.multiplicity (PDE.Common.lastIndex (n := n)))).comp
        (PiLp.proj p (fun _ : DerivIndex n j ↦ Lp F p (domainMeasure n ℝ^n₊)) a))

@[simp] theorem fixedWeightedReflectAmbient_apply
    (U : SobolevSpace.VectorValued.WkpAmbientOn n j p
      ⟨ℝ^n₊, HalfSpace.isOpen_upper n⟩ F) (a : DerivIndex n j) :
    fixedWeightedReflectAmbient n M j p U a =
      weightedExtendLp n M p (a.multiplicity (PDE.Common.lastIndex (n := n))) (U a) := rfl

variable [CompleteSpace F]
theorem fixedWeightedReflectAmbient_isWkpOn (hj : j ≤ M)
    (U : SobolevSpace.VectorValued.WkpAmbientOn n j p
      ⟨ℝ^n₊, HalfSpace.isOpen_upper n⟩ F)
    (hU : SobolevSpace.VectorValued.IsWkpOn U) :
    SobolevSpace.VectorValued.IsWkpOn (fixedWeightedReflectAmbient n M j p U) := by
  let D : List (Fin n) → ℝ^n → F := fun α ↦
    if hα : α.length ≤ j then
      weightedExtendLp n M p (α.count (PDE.Common.lastIndex (n := n)))
        (U (derivIndexOfList α hα))
    else 0
  have hloc (α : List (Fin n)) (hα : α.length ≤ j) :
      LocallyIntegrableOn (D α) univ volume := by
    simp only [D, dite_eq_left hα]
    exact locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp _).locallyIntegrable Fact.out)
  have hstep (α : List (Fin n)) (i : Fin n) (hα : α.length < j) :
      SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ [i] (D α) (D (α ++ [i])) := by
    have hαle : α.length ≤ j := hα.le
    have hnext : (α ++ [i]).length ≤ j := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hr : α.count (PDE.Common.lastIndex (n := n)) ≤ M :=
      ((List.count_le_length ..).trans hαle).trans hj
    have hw := SobolevSpace.VectorValued.WkpSpaceOn.hasWeakDerivativeOn_from_coordinate
      (⟨U,hU⟩ : W^{j,p}(⟨ℝ^n₊,HalfSpace.isOpen_upper n⟩;F)) α [i] (by
        simpa only [List.length_append,List.length_singleton] using hnext)
    have he := hasWeakDerivativeOn_weightedExtendLp n M p _ hr i _ _ hw
    simpa only [D,dite_eq_left hαle,dite_eq_left hnext,List.count_append,
      List.count_singleton,beq_iff_eq] using he
  intro a
  have h : SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ a.toList (D []) (D a.toList) := by
    apply (SobolevSpace.VectorValued.hasWeakDerivativeOn_iff_forall_dual
      (hloc [] (Nat.zero_le j)) (hloc a.toList a.toList_length_le)).mpr
    intro L
    exact hasWeakDerivativeOn_of_append_single_chain_order j
      (fun α ↦ L ∘ D α) (L.locallyIntegrableOn_comp (hloc [] (Nat.zero_le j)))
      (fun α i hα ↦ SobolevSpace.VectorValued.hasWeakDerivativeOn_real_iff.mp
        ((hstep α i hα).map L)) a.toList a.toList_length_le
  simpa only [D,dite_eq_left a.toList_length_le,List.length_nil,Nat.zero_le,
    ↓reduceDIte,List.count_nil,derivIndexOfList_nil,derivIndexOfList_toList,
    DerivIndex.toList_count,fixedWeightedReflectAmbient_apply,baseIndex_multiplicity] using h

def fixedWeightedReflection (hj : j ≤ M) :
    W^{j,p}(⟨ℝ^n₊,HalfSpace.isOpen_upper n⟩;F) →L[ℝ] W^{j,p}(ℝ^n;F) :=
  ((fixedWeightedReflectAmbient n M j p).comp
    (SobolevSpace.VectorValued.wkpSubmoduleOn n j p
      ⟨ℝ^n₊,HalfSpace.isOpen_upper n⟩ F).subtypeL).codRestrict
      (SobolevSpace.VectorValued.wkpSubmoduleOn n j p ⊤ F)
      (fun U ↦ fixedWeightedReflectAmbient_isWkpOn n M j p hj U.val U.property)

@[simp] theorem fixedWeightedReflection_coordinate (hj : j ≤ M)
    (U : W^{j,p}(⟨ℝ^n₊,HalfSpace.isOpen_upper n⟩;F)) (a : DerivIndex n j) :
    (fixedWeightedReflection n M j p hj U).val a =
      weightedExtendLp n M p (a.multiplicity (PDE.Common.lastIndex (n := n))) (U.val a) := rfl

theorem fixedWeightedReflection_base (hj : j ≤ M)
    (U : W^{j,p}(⟨ℝ^n₊,HalfSpace.isOpen_upper n⟩;F)) :
    coordinateCLM (baseIndex n j) (fixedWeightedReflection n M j p hj U) =
      weightedExtendLp n M p 0 (coordinateCLM (baseIndex n j) U) := by
  simp only [coordinateCLM_apply,fixedWeightedReflection_coordinate,baseIndex_multiplicity]

theorem restrict_fixedWeightedReflection (hj : j ≤ M)
    (U : W^{j,p}(⟨ℝ^n₊,HalfSpace.isOpen_upper n⟩;F)) :
    SobolevSpace.VectorValued.restrictCLM
      (show (⟨ℝ^n₊,HalfSpace.isOpen_upper n⟩ : Opens ℝ^n) ≤ ⊤ from le_top)
      (fixedWeightedReflection n M j p hj U) = U := by
  apply Subtype.ext
  apply PiLp.ext
  intro a
  change Lp.restrictionCLMOfLE (Measure.restrict_mono (subset_univ ℝ^n₊) le_rfl)
    (weightedExtendLp n M p (a.multiplicity (PDE.Common.lastIndex (n := n))) (U.val a)) = U.val a
  exact restrict_weightedExtendLp n M p _ _
end WeightedCalderon.CommonSobolevExtension
