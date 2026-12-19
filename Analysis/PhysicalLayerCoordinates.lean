module
public import SourcePhysicalNormalCoordinates
public import Proof.CalderonPatch.NativeBoundaryLayerCoefficients

/-! The ACTUAL finite linear coordinate change from the source atlas's
last normal coordinate to the layer construction's first normal coordinate.
The entire tangential vector is unchanged, so actual boundary amplitudes
are preserved. No coordinate/face certificate is supplied.
New Codex AI assembly. The finite linear-equivalence
constructor follows the attributed pinned signedLayerCoordinates proof
in OpenAICalderon 606ebcb3305a1780744151f8455e6ab81243e8fc; its existing
BSD-3-Clause attribution and the Mathlib finite-coordinate proofs apply. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open SobolevSpace Set
open WeightedCalderon.WeakProblem
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def physicalLastLayerCoordinates (m : ℕ) : (Space m × ℝ) ≃L[ℝ] Space (m+1) :=
  (show (Space m × ℝ) ≃ₗ[ℝ] Space (m+1) from
    { toFun := fun q => WithLp.toLp 2 (Fin.snoc (fun j => q.1 j) q.2)
      invFun := fun z => (WithLp.toLp 2 (fun j : Fin m => z j.castSucc),z (Fin.last m))
      left_inv := by
        rintro ⟨u,t⟩
        apply Prod.ext
        · ext j
          simp
        · simp
      right_inv := fun z => by
        ext j
        exact Fin.lastCases (by simp) (fun k => by simp) j
      map_add' := fun q r => by
        ext j
        exact Fin.lastCases (by simp) (fun k => by simp) j
      map_smul' := fun a q => by
        ext j
        exact Fin.lastCases (by simp) (fun k => by simp) j }).toContinuousLinearEquiv

theorem physicalLastLayerCoordinates_height (m : ℕ) (q : Space m × ℝ) :
    physicalLastLayerCoordinates m q (Fin.last m)=q.2 := by
  simp [physicalLastLayerCoordinates]

theorem physicalLastLayerCoordinates_tangent (m : ℕ) (q : Space m × ℝ) (j : Fin m) :
    physicalLastLayerCoordinates m q j.castSucc=q.1 j := by
  simp [physicalLastLayerCoordinates]

theorem physicalLastLayerCoordinates_flat (m : ℕ) (y : Space m) :
    physicalLastLayerCoordinates m (y,0)=flatEmbedding y := by
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [physicalLastLayerCoordinates_height,flatEmbedding_apply_last]
  · simp [physicalLastLayerCoordinates_tangent,flatEmbedding_apply_castSucc]

def physicalNormalFirstToLast (m : ℕ) : Space (m+1) ≃L[ℝ] Space (m+1) :=
  (CalderonPatch.BoundaryLayer.signedLayerCoordinates (n := m)).symm.trans
    (physicalLastLayerCoordinates m)

theorem physicalNormalFirstToLast_signed (m : ℕ) (q : Space m × ℝ) :
    physicalNormalFirstToLast m (CalderonPatch.BoundaryLayer.signedLayerCoordinates q)=
      physicalLastLayerCoordinates m q := by
  simp [physicalNormalFirstToLast]

theorem physicalNormalFirstToLast_height (m : ℕ) (z : Space (m+1)) :
    physicalNormalFirstToLast m z (Fin.last m)=z 0 := by
  change physicalLastLayerCoordinates m
    ((CalderonPatch.BoundaryLayer.signedLayerCoordinates (n := m)).symm z) (Fin.last m)=z 0
  rw [physicalLastLayerCoordinates_height]
  rfl

theorem physicalNormalFirstToLast_face (m : ℕ) (y : Space m) :
    physicalNormalFirstToLast m (CalderonPatch.BoundaryLayer.signedLayerCoordinates (y,0))=
      flatEmbedding y := by
  rw [physicalNormalFirstToLast_signed,physicalLastLayerCoordinates_flat]

end WeightedCalderon.GreenSource
