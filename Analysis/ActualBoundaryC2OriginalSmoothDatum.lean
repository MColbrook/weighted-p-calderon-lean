module
public import ActualBoundaryC2NativeDatum
public import OriginalSmoothBoundaryDatum
import Mathlib.Tactic
/-! Exact identification with the SAME original smooth native boundary datum.
The C2,alpha embedding uses a constructed lift, and pointwise boundary values
plus actual trace injectivity prove that it is the original datum of ANY
ambient smooth realization. Thus real paper-smooth affine variations keep
their actual native arguments. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open Set SobolevSpace
open WeightedCalderon.CriticalRegularity
open scoped ContDiff ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local notation "X" => Space (m+1)

theorem actual_C1_boundary_datum_eq_original_smooth_datum
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0) :
    actualC1BoundaryDatum D hp f0 (hf0.of_le (by simp))=
      originalSmoothBoundaryDatum D hp f0 hf0 := by
  apply boundaryValue_injective D
  rw [←geometricTrace_actualC1BoundaryDatum,←geometricTrace_originalSmoothBoundaryDatum]

theorem actualBoundaryC2NativeDatum_eq_original_smooth_datum
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    [A : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set X)]
    (he : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i)) {a : ℝ≥0}
    (f : ActualBoundaryC2Holder (A := A) (Ω := (D.carrier : Set X)) a)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (hRead : ∀ P : frontier (D.carrier : Set X),f.1 P=f0 P) :
    actualBoundaryC2NativeDatum (A := A) D he hp f=originalSmoothBoundaryDatum D hp f0 hf0 := by
  unfold actualBoundaryC2NativeDatum
  rw [←actual_C1_boundary_datum_eq_original_smooth_datum D hp f0 hf0]
  apply actual_C1_boundary_datum_eq_of_boundary_values
  intro P hP
  exact (actual_boundary_coordinate_lift_restrict (A := A) f.1 ⟨P,hP⟩).trans (hRead ⟨P,hP⟩)

def actualBoundaryC2OfSmoothAmbient
    {Ω : Set X} [A : Boundary.C1ExtensionAtlas (m+1) Ω]
    (heInv : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i).symm)
    (a : ℝ≥0) (ha : a ≤ 1) (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0) :
    ActualBoundaryC2Holder (A := A) (Ω := Ω) a := by
  refine ⟨(fun P : frontier Ω => f0 P),?_⟩
  have hSmooth := actual_smooth_boundary_function_of_ambient (A := A) heInv f0 hf0
  obtain ⟨f,hf⟩ := actual_smooth_boundary_mem_actual_C2_holder (A := A) a ha _ hSmooth
  simpa only [hf] using f.2

theorem actualBoundaryC2NativeDatum_of_smoothAmbient
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    [A : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set X)]
    (he : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i))
    (heInv : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i).symm)
    (a : ℝ≥0) (ha : a ≤ 1) (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0) :
    actualBoundaryC2NativeDatum (A := A) D he hp
      (actualBoundaryC2OfSmoothAmbient (A := A) heInv a ha f0 hf0)=
        originalSmoothBoundaryDatum D hp f0 hf0 :=
  actualBoundaryC2NativeDatum_eq_original_smooth_datum D hp he _ f0 hf0 (fun _ => rfl)

theorem original_smooth_boundary_datum_affine
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    (f0 H : X → ℝ) (hf0 : ContDiff ℝ ∞ f0) (hH : ContDiff ℝ ∞ H) (t : ℝ) :
    originalSmoothBoundaryDatum D hp (f0+t • H) (hf0.add (hH.const_smul t))=
      originalSmoothBoundaryDatum D hp f0 hf0+t • originalSmoothBoundaryDatum D hp H hH := by
  rw [←actual_C1_boundary_datum_eq_original_smooth_datum D hp (f0+t • H) _,
    ←actual_C1_boundary_datum_eq_original_smooth_datum D hp f0 hf0,
    ←actual_C1_boundary_datum_eq_original_smooth_datum D hp H hH]
  exact actual_C1_boundary_datum_affine D hp f0 H _ _ t

end WeightedCalderon.WeakProblem
