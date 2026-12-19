module
public import PDE.Analysis.Normed.Operator.InjectiveLift
import Mathlib.Tactic
/-! Closed compatible observation graphs and genuine uniform Banach lifts.
The concrete boundary application takes surface L2, actual whole-space Hk
jets and the TRUE localized-coordinate L2 maps. This generic core assumes
no regularity bound: pointwise range membership and actual completeness
yield one bounded lift before ALL inputs by the pinned closed graph theorem.
PDEAtlas Team Apache-2.0 injective lifting proof is reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.BoundarySobolev
open Set
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
variable {ι : Type u} [Fintype ι]
variable {H X Y Z : Type v}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def finiteObservationBalance
    (C : ι → X →L[ℝ] Z) (P : H →L[ℝ] X)
    (Q : ι → H →L[ℝ] Y) (b : Y →L[ℝ] Z) : H →L[ℝ] (ι → Z) :=
  ContinuousLinearMap.pi (fun i => (C i).comp P-b.comp (Q i))

def finiteObservationGraph
    (C : ι → X →L[ℝ] Z) (P : H →L[ℝ] X)
    (Q : ι → H →L[ℝ] Y) (b : Y →L[ℝ] Z) : Submodule ℝ H :=
  (finiteObservationBalance C P Q b).ker

theorem finiteObservationGraph_mem_iff
    (C : ι → X →L[ℝ] Z) (P : H →L[ℝ] X)
    (Q : ι → H →L[ℝ] Y) (b : Y →L[ℝ] Z) (u : H) :
    u∈finiteObservationGraph C P Q b ↔ ∀ i,C i (P u)=b (Q i u) := by
  change (finiteObservationBalance C P Q b u=0) ↔ _
  constructor
  · intro h i
    have hi := congrFun h i
    change C i (P u)-b (Q i u)=0 at hi
    exact sub_eq_zero.mp hi
  · intro h
    funext i
    change C i (P u)-b (Q i u)=0
    rw [h i,sub_self]

theorem finiteObservationGraph_isClosed
    (C : ι → X →L[ℝ] Z) (P : H →L[ℝ] X)
    (Q : ι → H →L[ℝ] Y) (b : Y →L[ℝ] Z) :
    IsClosed (finiteObservationGraph C P Q b : Set H) := by
  change IsClosed ((finiteObservationBalance C P Q b) ⁻¹' ({0} : Set (ι → Z)))
  exact isClosed_singleton.preimage (finiteObservationBalance C P Q b).continuous

instance finiteObservationGraphComplete [CompleteSpace H]
    (C : ι → X →L[ℝ] Z) (P : H →L[ℝ] X)
    (Q : ι → H →L[ℝ] Y) (b : Y →L[ℝ] Z) :
    CompleteSpace (finiteObservationGraph C P Q b) :=
  (finiteObservationGraph_isClosed C P Q b).isComplete.completeSpace_coe

def finiteObservationBase
    (C : ι → X →L[ℝ] Z) (P : H →L[ℝ] X)
    (Q : ι → H →L[ℝ] Y) (b : Y →L[ℝ] Z) :
    finiteObservationGraph C P Q b →L[ℝ] X :=
  P.comp (finiteObservationGraph C P Q b).subtypeL

def finiteObservationCoordinate
    (C : ι → X →L[ℝ] Z) (P : H →L[ℝ] X)
    (Q : ι → H →L[ℝ] Y) (b : Y →L[ℝ] Z) (i : ι) :
    finiteObservationGraph C P Q b →L[ℝ] Y :=
  (Q i).comp (finiteObservationGraph C P Q b).subtypeL

theorem finiteObservation_compatible
    (C : ι → X →L[ℝ] Z) (P : H →L[ℝ] X)
    (Q : ι → H →L[ℝ] Y) (b : Y →L[ℝ] Z)
    (u : finiteObservationGraph C P Q b) (i : ι) :
    C i (finiteObservationBase C P Q b u)=
      b (finiteObservationCoordinate C P Q b i u) :=
  (finiteObservationGraph_mem_iff C P Q b u.val).mp u.property i

theorem finiteObservationBase_injective
    (C : ι → X →L[ℝ] Z) (P : H →L[ℝ] X)
    (Q : ι → H →L[ℝ] Y) (b : Y →L[ℝ] Z)
    (hJoint : ∀ u v : H,P u=P v → (∀ i,Q i u=Q i v) → u=v)
    (hb : Function.Injective b) :
    Function.Injective (finiteObservationBase C P Q b) := by
  intro u v huv
  change P u.val=P v.val at huv
  apply Subtype.ext
  apply hJoint u.val v.val huv
  intro i
  apply hb
  calc
    b (Q i u.val)=C i (P u.val) :=
      ((finiteObservationGraph_mem_iff C P Q b u.val).mp u.property i).symm
    _ = C i (P v.val) := congrArg (C i) huv
    _ = b (Q i v.val) :=
      (finiteObservationGraph_mem_iff C P Q b v.val).mp v.property i

theorem exists_bounded_finiteObservation_lift [CompleteSpace H]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (C : ι → X →L[ℝ] Z) (P : H →L[ℝ] X)
    (Q : ι → H →L[ℝ] Y) (b : Y →L[ℝ] Z)
    (hJoint : ∀ u v : H,P u=P v → (∀ i,Q i u=Q i v) → u=v)
    (hb : Function.Injective b) (T : E →L[ℝ] X)
    (hRange : ∀ e : E,∃ u : H,P u=T e ∧ ∀ i,C i (P u)=b (Q i u)) :
    ∃ L : E →L[ℝ] finiteObservationGraph C P Q b,
      (finiteObservationBase C P Q b).comp L=T ∧
      ∃ A : ℝ,0<A ∧ ∀ e : E,‖L e‖≤A*‖e‖ := by
  have hLiftRange : ∀ e : E,∃ u : finiteObservationGraph C P Q b,
      finiteObservationBase C P Q b u=T e := by
    intro e
    obtain ⟨u,hu,hc⟩ := hRange e
    exact ⟨⟨u,(finiteObservationGraph_mem_iff C P Q b u).mpr hc⟩,hu⟩
  obtain ⟨L,hL⟩ := ContinuousLinearMap.exists_lift_of_injective
    (finiteObservationBase C P Q b) T
    (finiteObservationBase_injective C P Q b hJoint hb) hLiftRange
  refine ⟨L,hL,‖L‖+1,by positivity,?_⟩
  intro e
  exact (L.le_opNorm e).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)) (norm_nonneg e))

end WeightedCalderon.BoundarySobolev
end
