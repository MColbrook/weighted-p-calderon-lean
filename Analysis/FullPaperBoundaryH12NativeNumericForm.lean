module
public import FullPaperNativeBoundaryH12Representative
public import FullPaperBoundaryH12ReverseNormBridge
/-! The numeric pullback of ANY given pure full-H^(1/2) bounded form.
Real rough representatives are linear only almost everywhere; the actual
AE-invariance hypothesis is used before every bilinear identity. The genuine
reverse atlas norm bound gives an actual native bilinear bound. Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

def nativeBoundaryH12NumericForm {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (F G : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ)) : ℝ :=
  B (nativeBoundaryH12Representative D F) (nativeBoundaryH12Representative D G)

theorem nativeBoundaryH12NumericForm_add {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB : IsBoundedSymmetricBoundaryH12Form D A B)
    (F G H : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ)) :
    (nativeBoundaryH12NumericForm D B (F+G) H=
      nativeBoundaryH12NumericForm D B F H+nativeBoundaryH12NumericForm D B G H) ∧
    (nativeBoundaryH12NumericForm D B H (F+G)=
      nativeBoundaryH12NumericForm D B H F+nativeBoundaryH12NumericForm D B H G) := by
  have hF := (nativeBoundaryH12Representative_mem_and_datum D F).1
  have hG := (nativeBoundaryH12Representative_mem_and_datum D G).1
  have hH := (nativeBoundaryH12Representative_mem_and_datum D H).1
  have hFG := (nativeBoundaryH12Representative_mem_and_datum D (F+G)).1
  have hSum := (memBoundaryH12_add_and_datum D _ _ hF hG).1
  have hAdd := hB.2.1 _ _ _ hF hG hH
  have hAE := nativeBoundaryH12Representative_add_ae D F G
  have hRefl : boundaryZeroExtension D (nativeBoundaryH12Representative D H)
      =ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D (nativeBoundaryH12Representative D H) :=
    Filter.Eventually.of_forall (fun _ => rfl)
  constructor
  · exact (hB.2.2.2.1 _ _ _ _ hFG hSum hH hH hAE hRefl).trans hAdd.1
  · exact (hB.2.2.2.1 _ _ _ _ hH hH hFG hSum hRefl hAE).trans hAdd.2

theorem nativeBoundaryH12NumericForm_smul {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB : IsBoundedSymmetricBoundaryH12Form D A B) (t : ℝ)
    (F G : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ)) :
    (nativeBoundaryH12NumericForm D B (t • F) G=t*nativeBoundaryH12NumericForm D B F G) ∧
    (nativeBoundaryH12NumericForm D B F (t • G)=t*nativeBoundaryH12NumericForm D B F G) := by
  have hF := (nativeBoundaryH12Representative_mem_and_datum D F).1
  have hG := (nativeBoundaryH12Representative_mem_and_datum D G).1
  have htF := (nativeBoundaryH12Representative_mem_and_datum D (t • F)).1
  have htG := (nativeBoundaryH12Representative_mem_and_datum D (t • G)).1
  have hTF := (memBoundaryH12_smul_and_datum D t _ hF).1
  have hTG := (memBoundaryH12_smul_and_datum D t _ hG).1
  have hSmul := hB.2.2.1 t _ _ hF hG
  constructor
  · exact (hB.2.2.2.1 _ _ _ _ htF hTF hG hG
      (nativeBoundaryH12Representative_smul_ae D t F)
      (Filter.Eventually.of_forall (fun _ => rfl))).trans hSmul.1
  · exact (hB.2.2.2.1 _ _ _ _ hF hF htG hTG
      (Filter.Eventually.of_forall (fun _ => rfl))
      (nativeBoundaryH12Representative_smul_ae D t G)).trans hSmul.2

theorem nativeBoundaryH12NumericForm_bound {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB : IsBoundedSymmetricBoundaryH12Form D A B) :
    ∃ C : ℝ,0≤C ∧
      ∀ F G : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ),
        |nativeBoundaryH12NumericForm D B F G|≤C*‖F‖*‖G‖ := by
  obtain ⟨CB,hCB,hBound⟩ := hB.2.2.2.2
  obtain ⟨CT,hCT,hTrace⟩ := exists_boundaryH12Atlas_norm_bound_by_native D A
  refine ⟨CB*CT^2,mul_nonneg hCB (sq_nonneg _),?_⟩
  intro F G
  have hF := (nativeBoundaryH12Representative_mem_and_datum D F).1
  have hG := (nativeBoundaryH12Representative_mem_and_datum D G).1
  have hTF := hTrace F _ (nativeBoundaryH12Representative_value D F)
  have hTG := hTrace G _ (nativeBoundaryH12Representative_value D G)
  have hProd := mul_le_mul hTF hTG
    (boundaryH12AtlasNorm_nonneg D A (nativeBoundaryH12Representative D G))
    (mul_nonneg hCT (norm_nonneg F))
  calc
    |nativeBoundaryH12NumericForm D B F G|≤
        CB*boundaryH12AtlasNorm D A (nativeBoundaryH12Representative D F)*
          boundaryH12AtlasNorm D A (nativeBoundaryH12Representative D G) :=
      hBound _ _ hF hG
    _ = CB*(boundaryH12AtlasNorm D A (nativeBoundaryH12Representative D F)*
          boundaryH12AtlasNorm D A (nativeBoundaryH12Representative D G)) := mul_assoc _ _ _
    _ ≤ CB*((CT*‖F‖)*(CT*‖G‖)) := mul_le_mul_of_nonneg_left hProd hCB
    _ = (CB*CT^2)*‖F‖*‖G‖ := by ring

end PalomarPaper
end
