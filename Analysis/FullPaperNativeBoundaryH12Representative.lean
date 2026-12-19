module
public import FullPaperBoundaryH12FormBridge
/-! Actual full rough native boundary data -> genuine pure frontier functions.
All value/addition/scalar identities are almost everywhere on the actual
surface measure; no point evaluation identity for an Lp class is assumed.
Codex AI, attributed full trace carrier and Lp laws. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

def nativeBoundaryH12Representative {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (F : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ)) :
    frontier (D.carrier : Set (Space (m+1)))→ℝ :=
  fun x => WeakProblem.boundaryValue (toSourceDomain D) F x

theorem nativeBoundaryH12Representative_value {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (F : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ)) :
    (WeakProblem.boundaryValue (toSourceDomain D) F : Space (m+1)→ℝ)
      =ᵐ[boundarySurfaceMeasure D]
        boundaryZeroExtension D (nativeBoundaryH12Representative D F) := by
  have hΓ : ∀ᵐ x∂boundarySurfaceMeasure D,
      x∈frontier (D.carrier : Set (Space (m+1))) := by
    simpa only [boundarySurfaceMeasure,Nat.add_sub_cancel] using
      (ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure m)
        isClosed_frontier.measurableSet)
  filter_upwards [hΓ] with x hx
  simp only [boundaryZeroExtension,dif_pos hx,nativeBoundaryH12Representative]

theorem nativeBoundaryH12Representative_mem_and_datum {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (F : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ)) :
    MemBoundaryH12 D (nativeBoundaryH12Representative D F) ∧
      boundaryH12NativeDatum D (nativeBoundaryH12Representative D F)=F := by
  have hMem := (memBoundaryH12_iff_exists_native_boundaryDatum
    D (nativeBoundaryH12Representative D F)).mpr
      ⟨F,nativeBoundaryH12Representative_value D F⟩
  exact ⟨hMem,boundaryH12NativeDatum_eq D _ hMem F
    (nativeBoundaryH12Representative_value D F)⟩

theorem nativeBoundaryH12Representative_add_ae {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (F G : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ)) :
    boundaryZeroExtension D (nativeBoundaryH12Representative D (F+G))
      =ᵐ[boundarySurfaceMeasure D]
        boundaryZeroExtension D
          (nativeBoundaryH12Representative D F+nativeBoundaryH12Representative D G) := by
  have hVal : (WeakProblem.boundaryValue (toSourceDomain D) (F+G) : Space (m+1)→ℝ)
      =ᵐ[boundarySurfaceMeasure D]
        boundaryZeroExtension D
          (nativeBoundaryH12Representative D F+nativeBoundaryH12Representative D G) := by
    rw [map_add]
    filter_upwards [Lp.coeFn_add (WeakProblem.boundaryValue (toSourceDomain D) F)
      (WeakProblem.boundaryValue (toSourceDomain D) G),
      nativeBoundaryH12Representative_value D F,nativeBoundaryH12Representative_value D G]
      with x hx hfx hgx
    calc
      _ = WeakProblem.boundaryValue (toSourceDomain D) F x+
          WeakProblem.boundaryValue (toSourceDomain D) G x := by
        simpa only [Pi.add_apply] using hx
      _ = boundaryZeroExtension D (nativeBoundaryH12Representative D F) x+
          boundaryZeroExtension D (nativeBoundaryH12Representative D G) x := by rw [hfx,hgx]
      _ = _ := (congrFun (boundaryZeroExtension_add D _ _) x).symm
  exact (nativeBoundaryH12Representative_value D (F+G)).symm.trans hVal

theorem nativeBoundaryH12Representative_smul_ae {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (t : ℝ)
    (F : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ)) :
    boundaryZeroExtension D (nativeBoundaryH12Representative D (t • F))
      =ᵐ[boundarySurfaceMeasure D]
        boundaryZeroExtension D (t • nativeBoundaryH12Representative D F) := by
  have hVal : (WeakProblem.boundaryValue (toSourceDomain D) (t • F) : Space (m+1)→ℝ)
      =ᵐ[boundarySurfaceMeasure D]
        boundaryZeroExtension D (t • nativeBoundaryH12Representative D F) := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul t (WeakProblem.boundaryValue (toSourceDomain D) F),
      nativeBoundaryH12Representative_value D F] with x hx hfx
    calc
      _ = t • WeakProblem.boundaryValue (toSourceDomain D) F x := by
        simpa only [Pi.smul_apply] using hx
      _ = t • boundaryZeroExtension D (nativeBoundaryH12Representative D F) x := by rw [hfx]
      _ = _ := (congrFun (boundaryZeroExtension_smul D t _) x).symm
  exact (nativeBoundaryH12Representative_value D (t • F)).symm.trans hVal

end PalomarPaper
end
