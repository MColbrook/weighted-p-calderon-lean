module
public import NativeNormalShearMatrixEntries
public import NativeNormalShearPointRepresentatives
import Mathlib.Tactic

/-! The frozen mixed normal block of the ACTUAL transformed coefficient matrix
can be eliminated by a CONSTRUCTED genuine point shear. The chosen point shear
is the same map used in the checked Sobolev/PDE pullback, with its actual sign.
Cancellation is asserted at the freezing point only.
Reuses Mathlib finite sums and PDEAtlas actual Euclidean coordinates.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.HalfSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

def nativeNormalShearCongruence
    (v : EuclideanSpace ℝ (Fin m)) (B : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (i j : Fin (m+1)) : ℝ :=
  ∑ k : Fin (m+1), ∑ l : Fin (m+1),
    (nativeNormalShearMatrix (-v) i k * nativeNormalShearMatrix (-v) j l) * B k l

theorem nativeNormalShearCongruence_symm
    (v : EuclideanSpace ℝ (Fin m)) (B : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hB : ∀ i j, B i j = B j i) (i j : Fin (m+1)) :
    nativeNormalShearCongruence v B i j = nativeNormalShearCongruence v B j i := by
  unfold nativeNormalShearCongruence
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [hB k l]
  ring

theorem nativeNormalShearCongruence_normal_normal
    (v : EuclideanSpace ℝ (Fin m)) (B : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) :
    nativeNormalShearCongruence v B (Fin.last m) (Fin.last m) =
      B (Fin.last m) (Fin.last m) := by
  simp [nativeNormalShearCongruence,nativeNormalShearMatrix_last_row]

theorem nativeNormalShearCongruence_tangent_normal
    (v : EuclideanSpace ℝ (Fin m)) (B : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (i : Fin m) :
    nativeNormalShearCongruence v B i.castSucc (Fin.last m) =
      B i.castSucc (Fin.last m) + v i * B (Fin.last m) (Fin.last m) := by
  simp [nativeNormalShearCongruence,Fin.sum_univ_castSucc,
    nativeNormalShearMatrix_last_row,nativeNormalShearMatrix_tangent_block,
    nativeNormalShearMatrix_normal_column]

theorem exists_actual_native_frozen_cross_normalization
    (B : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hB : ∀ i j, B i j = B j i)
    (hnn : B (Fin.last m) (Fin.last m) ≠ 0) :
    ∃ v : EuclideanSpace ℝ (Fin m),
      (∀ i : Fin m,
        nativeNormalShearCongruence v B i.castSucc (Fin.last m) = 0 ∧
        nativeNormalShearCongruence v B (Fin.last m) i.castSucc = 0) ∧
      nativeNormalShearCongruence v B (Fin.last m) (Fin.last m) =
        B (Fin.last m) (Fin.last m) := by
  let v : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun i => -B i.castSucc (Fin.last m) / B (Fin.last m) (Fin.last m))
  have hRight (i : Fin m) :
      nativeNormalShearCongruence v B i.castSucc (Fin.last m) = 0 := by
    rw [nativeNormalShearCongruence_tangent_normal]
    change B i.castSucc (Fin.last m) +
      (-B i.castSucc (Fin.last m) / B (Fin.last m) (Fin.last m)) *
        B (Fin.last m) (Fin.last m) = 0
    field_simp [hnn]
    <;> ring
  refine ⟨v,fun i => ⟨hRight i,?_⟩,nativeNormalShearCongruence_normal_normal v B⟩
  exact (nativeNormalShearCongruence_symm v B hB _ _).trans (hRight i)

theorem nativeNormalShearPointCoefficients_frozen_face
    (v : EuclideanSpace ℝ (Fin m))
    (A : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (i j : Fin (m+1)) :
    nativeNormalShearPointCoefficients v A i j (joinTangentialNormal (z,0)) =
      nativeNormalShearCongruence v
        (fun k l => A k l (joinTangentialNormal (z,0))) i j := by
  simp only [nativeNormalShearPointCoefficients,nativeNormalShearCongruence,
    nativeNormalPointShear_fixes_face]

end WeightedCalderon.CriticalRegularity
