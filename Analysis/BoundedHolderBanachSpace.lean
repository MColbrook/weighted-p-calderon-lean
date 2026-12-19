module
public import Mathlib
/-! Full big Holder spaces as closed graphs of actual bounded continuous
values and normalized off-diagonal differences. This is not a completion
of smooth functions. Mathlib bounded-function and closed-submodule Banach
proofs are reused with attribution. New construction: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 2500000
universe u v
variable (X : Type u) [MetricSpace X]
variable (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev HolderOffDiagonal := {p : X×X // p.1≠p.2}

def holder0Graph (a : ℝ) :
    ClosedSubmodule ℝ ((X →ᵇ E) × (HolderOffDiagonal X →ᵇ E)) where
  carrier := {z | ∀ p : HolderOffDiagonal X,
    (dist p.val.1 p.val.2)^a • z.2 p=z.1 p.val.1-z.1 p.val.2}
  zero_mem' := by
    intro p
    simp
  add_mem' := by
    intro z w hz hw p
    change (dist p.val.1 p.val.2)^a • (z.2 p+w.2 p)=
      (z.1 p.val.1+w.1 p.val.1)-(z.1 p.val.2+w.1 p.val.2)
    rw [smul_add,hz p,hw p]
    abel
  smul_mem' := by
    intro t z hz p
    change (dist p.val.1 p.val.2)^a • (t • z.2 p)=
      t • z.1 p.val.1-t • z.1 p.val.2
    rw [smul_comm,hz p,smul_sub]
  isClosed' := by
    change IsClosed {z : (X →ᵇ E) × (HolderOffDiagonal X →ᵇ E) |
      ∀ p : HolderOffDiagonal X,
        (dist p.val.1 p.val.2)^a • z.2 p=z.1 p.val.1-z.1 p.val.2}
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro p
    exact isClosed_eq
      (continuous_const.smul
        ((BoundedContinuousFunction.evalCLM ℝ p).continuous.comp continuous_snd))
      (((BoundedContinuousFunction.evalCLM ℝ p.val.1).continuous.comp
        continuous_fst).sub
        ((BoundedContinuousFunction.evalCLM ℝ p.val.2).continuous.comp continuous_fst))

abbrev Holder0 (a : ℝ) := holder0Graph X E a

instance holder0CompleteSpace (a : ℝ) [CompleteSpace E] :
    CompleteSpace (Holder0 X E a) := by
  dsimp only [Holder0]
  infer_instance

def holder0Value {a : ℝ} (f : Holder0 X E a) (x : X) : E := f.val.1 x

theorem holder0_value_bound {a : ℝ} (f : Holder0 X E a) (x : X) :
    ‖holder0Value X E f x‖≤‖f‖ := by
  calc
    _ ≤ ‖f.val.1‖ := f.val.1.norm_coe_le_norm x
    _ ≤ max ‖f.val.1‖ ‖f.val.2‖ := le_max_left _ _
    _ = ‖f‖ := rfl

theorem holder0_difference_bound {a : ℝ} (f : Holder0 X E a) (x y : X) :
    ‖holder0Value X E f x-holder0Value X E f y‖≤‖f‖*(dist x y)^a := by
  by_cases hxy : x=y
  · subst y
    simp only [sub_self,norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg a)
  · let p : HolderOffDiagonal X := ⟨(x,y),hxy⟩
    have he := f.property p
    change (dist x y)^a • f.val.2 p=holder0Value X E f x-holder0Value X E f y at he
    rw [←he,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg dist_nonneg a)]
    have hn : ‖f.val.2 p‖≤‖f‖ := by
      calc
        _ ≤ ‖f.val.2‖ := f.val.2.norm_coe_le_norm p
        _ ≤ max ‖f.val.1‖ ‖f.val.2‖ := le_max_right _ _
        _ = ‖f‖ := rfl
    exact (mul_le_mul_of_nonneg_left hn
      (Real.rpow_nonneg dist_nonneg a)).trans_eq (mul_comm _ _)

theorem holder0_value_injective (a : ℝ) :
    Function.Injective (holder0Value X E (a := a)) := by
  intro f g h
  apply Subtype.ext
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    exact fun x => congrFun h x
  · apply BoundedContinuousFunction.ext
    intro p
    let c := (dist p.val.1 p.val.2)^a
    have hc : c≠0 := (Real.rpow_pos_of_pos (dist_pos.mpr p.property) a).ne'
    have he : c • f.val.2 p=c • g.val.2 p := by
      rw [f.property p,g.property p]
      change holder0Value X E f p.val.1-holder0Value X E f p.val.2=
        holder0Value X E g p.val.1-holder0Value X E g p.val.2
      rw [congrFun h p.val.1,congrFun h p.val.2]
    have hinv (z : E) : c⁻¹ • (c • z)=z := by
      rw [smul_smul,inv_mul_cancel₀ hc,one_smul]
    calc
      f.val.2 p = c⁻¹ • (c • f.val.2 p) := (hinv _).symm
      _ = c⁻¹ • (c • g.val.2 p) := congrArg (fun z : E => c⁻¹ • z) he
      _ = g.val.2 p := hinv _

end WeightedCalderon.HolderBanach
end
