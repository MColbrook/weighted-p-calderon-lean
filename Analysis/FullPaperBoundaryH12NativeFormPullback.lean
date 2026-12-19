module
public import FullPaperBoundaryH12NativeNumericForm
import Mathlib.Analysis.Normed.Operator.Bilinear
/-! ANY given pure bounded symmetric full H^(1/2) form pulls back to an
actual native bounded bilinear form on the ENTIRE trace space.
Both directions recover the SAME form on EVERY rough boundary value.
The atlas only proves the real bound, and the native form is independent
of that atlas. Codex AI, actual graph/AE bridges. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

def nativeBoundaryH12LinearForm {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB : IsBoundedSymmetricBoundaryH12Form D A B) :
    WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ) →ₗ[ℝ]
      WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ) →ₗ[ℝ]ℝ where
  toFun F :=
    { toFun := nativeBoundaryH12NumericForm D B F
      map_add' := fun G H => (nativeBoundaryH12NumericForm_add D A B hB G H F).2
      map_smul' := fun t G => by
        simpa only [RingHom.id_apply,smul_eq_mul] using
          (nativeBoundaryH12NumericForm_smul D A B hB t F G).2 }
  map_add' F G := by
    ext H
    exact (nativeBoundaryH12NumericForm_add D A B hB F G H).1
  map_smul' t F := by
    ext G
    change nativeBoundaryH12NumericForm D B (t • F) G=t*nativeBoundaryH12NumericForm D B F G
    exact (nativeBoundaryH12NumericForm_smul D A B hB t F G).1

def nativeBoundaryH12FormPullback {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB : IsBoundedSymmetricBoundaryH12Form D A B) :
    WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ) →L[ℝ]
      StrongDual ℝ (WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ)) := by
  let L := nativeBoundaryH12LinearForm D A B hB
  let hBound := nativeBoundaryH12NumericForm_bound D A B hB
  let C := Classical.choose hBound
  have hC := (Classical.choose_spec hBound).2
  apply L.mkContinuous₂ C
  intro F G
  change ‖nativeBoundaryH12NumericForm D B F G‖≤C*‖F‖*‖G‖
  simpa only [Real.norm_eq_abs] using hC F G

theorem nativeBoundaryH12FormPullback_apply {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB : IsBoundedSymmetricBoundaryH12Form D A B)
    (F G : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ)) :
    nativeBoundaryH12FormPullback D A B hB F G=nativeBoundaryH12NumericForm D B F G := by
  unfold nativeBoundaryH12FormPullback
  rw [LinearMap.mkContinuous₂_apply]
  rfl

theorem nativeBoundaryH12FormPullback_symmetric {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB : IsBoundedSymmetricBoundaryH12Form D A B) :
    ∀ F G,nativeBoundaryH12FormPullback D A B hB F G=
      nativeBoundaryH12FormPullback D A B hB G F := by
  intro F G
  rw [nativeBoundaryH12FormPullback_apply,nativeBoundaryH12FormPullback_apply]
  exact hB.1 _ _ (nativeBoundaryH12Representative_mem_and_datum D F).1
    (nativeBoundaryH12Representative_mem_and_datum D G).1

theorem boundaryH12FormOfNative_pullback {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB : IsBoundedSymmetricBoundaryH12Form D A B)
    (f g : frontier (D.carrier : Set (Space (m+1)))→ℝ)
    (hf : MemBoundaryH12 D f) (hg : MemBoundaryH12 D g) :
    boundaryH12FormOfNative D (nativeBoundaryH12FormPullback D A B hB) f g=B f g := by
  rw [boundaryH12FormOfNative,nativeBoundaryH12FormPullback_apply]
  have hAEf := (nativeBoundaryH12Representative_value D (boundaryH12NativeDatum D f)).symm.trans
    (boundaryH12NativeDatum_value D f hf)
  have hAEg := (nativeBoundaryH12Representative_value D (boundaryH12NativeDatum D g)).symm.trans
    (boundaryH12NativeDatum_value D g hg)
  exact hB.2.2.2.1 _ _ _ _
    (nativeBoundaryH12Representative_mem_and_datum D _).1 hf
    (nativeBoundaryH12Representative_mem_and_datum D _).1 hg hAEf hAEg

theorem nativeBoundaryH12FormPullback_of_native {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (Q : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ) →L[ℝ]
      StrongDual ℝ (WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ)))
    (hSym : ∀ F G,Q F G=Q G F)
    (hBound : ∃ C : ℝ,0≤C ∧ ∀ F G,|Q F G|≤C*‖F‖*‖G‖) :
    nativeBoundaryH12FormPullback D A (boundaryH12FormOfNative D Q)
      (boundaryH12FormOfNative_bounded_symmetric D A Q hSym hBound)=Q := by
  ext F G
  rw [nativeBoundaryH12FormPullback_apply]
  change Q (boundaryH12NativeDatum D (nativeBoundaryH12Representative D F))
    (boundaryH12NativeDatum D (nativeBoundaryH12Representative D G))=Q F G
  rw [(nativeBoundaryH12Representative_mem_and_datum D F).2,
    (nativeBoundaryH12Representative_mem_and_datum D G).2]

theorem nativeBoundaryH12FormPullback_atlas_independent {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A A' : SmoothBoundaryAtlas D)
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB : IsBoundedSymmetricBoundaryH12Form D A B)
    (hB' : IsBoundedSymmetricBoundaryH12Form D A' B) :
    nativeBoundaryH12FormPullback D A B hB=nativeBoundaryH12FormPullback D A' B hB' := by
  ext F G
  rw [nativeBoundaryH12FormPullback_apply,nativeBoundaryH12FormPullback_apply]

end PalomarPaper
end
