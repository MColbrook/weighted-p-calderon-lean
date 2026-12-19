module
public import BoundedHolderBanachCharacterization
/-! A genuine full Holder Banach algebra, realized as a CLOSED subalgebra
of bounded continuous two-dimensional operators. The two eigenvectors
encode the exact divided difference; Mathlib supplies the subalgebra norm,
submultiplicativity and complete bounded-function spaces. New: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
universe u
variable (X : Type u) [MetricSpace X]

abbrev HolderPlane := ℝ×ℝ
abbrev HolderPlaneOperator := HolderPlane →L[ℝ] HolderPlane
local instance holderPlaneNormedRing : NormedRing HolderPlaneOperator := inferInstance
local instance holderPlaneNormedAlgebra : NormedAlgebra ℝ HolderPlaneOperator := inferInstance

abbrev HolderAlgebraAmbient :=
  (X →ᵇ ℝ) × (HolderOffDiagonal X →ᵇ HolderPlaneOperator)

def holderEigenvector (a : ℝ) (p : HolderOffDiagonal X) : HolderPlane :=
  (1,-(dist p.val.1 p.val.2)^a)

def holderScalarAlgebra (a : ℝ) : Subalgebra ℝ (HolderAlgebraAmbient X) where
  carrier := {z | ∀ p : HolderOffDiagonal X,
    z.2 p (1,0)=z.1 p.val.1 • (1,0) ∧
    z.2 p (holderEigenvector X a p)=
      z.1 p.val.2 • holderEigenvector X a p}
  algebraMap_mem' := by
    intro t p
    constructor <;> rfl
  add_mem' := by
    intro z w hz hw p
    constructor
    · change (z.2 p+w.2 p) (1,0)=(z.1 p.val.1+w.1 p.val.1) • (1,0)
      rw [ContinuousLinearMap.add_apply,hz p |>.1,hw p |>.1,add_smul]
    · change (z.2 p+w.2 p) (holderEigenvector X a p)=
        (z.1 p.val.2+w.1 p.val.2) • holderEigenvector X a p
      rw [ContinuousLinearMap.add_apply,hz p |>.2,hw p |>.2,add_smul]
  mul_mem' := by
    intro z w hz hw p
    constructor
    · change z.2 p (w.2 p (1,0))=(z.1 p.val.1*w.1 p.val.1) • (1,0)
      rw [(hw p).1,map_smul,(hz p).1,smul_smul,mul_comm]
    · change z.2 p (w.2 p (holderEigenvector X a p))=
        (z.1 p.val.2*w.1 p.val.2) • holderEigenvector X a p
      rw [(hw p).2,map_smul,(hz p).2,smul_smul,mul_comm]

theorem holderScalarAlgebra_isClosed (a : ℝ) :
    IsClosed (holderScalarAlgebra X a : Set (HolderAlgebraAmbient X)) := by
  change IsClosed {z : HolderAlgebraAmbient X | ∀ p : HolderOffDiagonal X,
    z.2 p (1,0)=z.1 p.val.1 • (1,0) ∧
    z.2 p (holderEigenvector X a p)=
      z.1 p.val.2 • holderEigenvector X a p}
  simp only [Set.setOf_forall]
  apply isClosed_iInter
  intro p
  apply IsClosed.inter
  · apply isClosed_eq <;> fun_prop
  · apply isClosed_eq <;> fun_prop

abbrev HolderScalar (a : ℝ) := holderScalarAlgebra X a

instance holderScalar_complete (a : ℝ) : CompleteSpace (HolderScalar X a) :=
  (holderScalarAlgebra_isClosed X a).isComplete.completeSpace_coe

def holderScalarValue {a : ℝ} (f : HolderScalar X a) (x : X) : ℝ := f.val.1 x

theorem holderScalar_value_bound {a : ℝ} (f : HolderScalar X a) (x : X) :
    ‖holderScalarValue X f x‖ ≤ ‖f‖ := by
  exact (f.val.1.norm_coe_le_norm x).trans (le_max_left _ _)

@[simp] theorem holderScalar_mul_value {a : ℝ} (f g : HolderScalar X a) (x : X) :
    holderScalarValue X (f*g) x=holderScalarValue X f x*holderScalarValue X g x := rfl

@[simp] theorem holderScalar_one_value (a : ℝ) (x : X) :
    holderScalarValue X (1 : HolderScalar X a) x=1 := rfl

end WeightedCalderon.HolderBanach
end
