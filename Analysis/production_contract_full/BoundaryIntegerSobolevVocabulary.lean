module
public import production_contract_full.FractionalBoundaryVocabulary
public import production_contract_full.SobolevVocabulary
/-! Mathlib-only full integer boundary Sobolev and negative-dual vocabulary.
The raw tuple contains surface L2 and EVERY finite-atlas weak derivative
row. The source bridge proves the closed linear span below is EXACTLY
the displayed compatible weak-jet set, in both directions; no smooth
completion or extra tuples are retained. Its norm is the literal L2
Hilbert norm of the full tuple. Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false

abbrev BoundaryHNRaw {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (A : SmoothBoundaryAtlas D) (N : ℕ) :=
  WithLp 2 (Lp ℝ 2 (boundarySurfaceMeasure D) ×
    PiLp 2 (fun _ : Fin A.N => HkAmbient m N (univ : Set (Space m))))

def IsBoundaryHNJet {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (A : SmoothBoundaryAtlas D) (N : ℕ) (u : BoundaryHNRaw D A N) : Prop :=
  ∀ i : Fin A.N,IsHkJet ((WithLp.ofLp u).2 i) ∧
    (((WithLp.ofLp u).2 i) (jetBaseIndex m N) : Space m→ℝ)=ᵐ[volume]
      boundaryLocalizedCoordinate D A
        (fun P : frontier (D.carrier : Set (Space (m+1))) =>
          (WithLp.ofLp u).1 P.val) i

def boundaryHNSubmodule {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (A : SmoothBoundaryAtlas D) (N : ℕ) : Submodule ℝ (BoundaryHNRaw D A N) :=
  (Submodule.span ℝ {u | IsBoundaryHNJet D A N u}).topologicalClosure

abbrev BoundaryHN {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (A : SmoothBoundaryAtlas D) (N : ℕ) := boundaryHNSubmodule D A N

def boundaryHNBase {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (A : SmoothBoundaryAtlas D) (N : ℕ) :
    BoundaryHN D A N →L[ℝ] Lp ℝ 2 (boundarySurfaceMeasure D) :=
  (WithLp.fstL 2 ℝ _ _).comp (boundaryHNSubmodule D A N).subtypeL

def boundaryHNJet {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (A : SmoothBoundaryAtlas D) (N : ℕ) (i : Fin A.N) :
    BoundaryHN D A N →L[ℝ] HkAmbient m N (univ : Set (Space m)) :=
  ((PiLp.proj (𝕜:=ℝ) (p:=2) (β:=fun _ : Fin A.N =>
    HkAmbient m N (univ : Set (Space m))) i).comp
      (WithLp.sndL 2 ℝ _ _)).comp (boundaryHNSubmodule D A N).subtypeL

abbrev BoundaryHMinusN {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (A : SmoothBoundaryAtlas D) (N : ℕ) := StrongDual ℝ (BoundaryHN D A N)

def boundaryL2ToHMinusN {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (A : SmoothBoundaryAtlas D) (N : ℕ) :
    Lp ℝ 2 (boundarySurfaceMeasure D) →L[ℝ] BoundaryHMinusN D A N :=
  ((ContinuousLinearMap.compL ℝ (BoundaryHN D A N)
    (Lp ℝ 2 (boundarySurfaceMeasure D)) ℝ).flip (boundaryHNBase D A N)).comp
      (InnerProductSpace.toDual ℝ (Lp ℝ 2 (boundarySurfaceMeasure D))).toContinuousLinearEquiv.toContinuousLinearMap

end PalomarPaper
end
