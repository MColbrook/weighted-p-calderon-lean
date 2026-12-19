module
public import FullPaperBoundaryC2HolderSourceBridge
public import FullPaperFixedDatumFluxSourceBridge
/-! The FULL weak trace dual and the actual full C2,alpha boundary germ.
Every C2,alpha datum has a genuine C1 lift; different lifts are identified
by the actual injective fractional trace. All W1p tests/states survive.
Codex AI; reuses the checked fixed-datum DN/trace bridge with attribution. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set WeightedCalderon WeightedCalderon.CriticalRegularity SobolevSpace
open scoped ContDiff NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1≤ENNReal.ofReal p)]

def fullBoundaryC2NativeDatum (D : SmoothBoundedDomain (m+1)) (hp : 1<p)
    (a : ℝ≥0) (f : FullBoundaryC2Holder D a) :
    WeakProblem.BoundaryData (toSourceDomain D) p :=
  WeakProblem.actualBoundaryC2NativeDatum
    (A := WeakProblem.sourceBoundarySmoothAtlas (toSourceDomain D))
    (toSourceDomain D)
    (WeakProblem.source_boundary_atlas_forward_smooth (toSourceDomain D)) hp
    (fullBoundaryC2ToSource D a f)

def fullBoundaryC2OfSmoothAmbient (D : SmoothBoundedDomain (m+1))
    (a : ℝ≥0) (ha : a≤1) (F : Space (m+1) → ℝ) (hF : ContDiff ℝ ∞ F) :
    FullBoundaryC2Holder D a :=
  fullBoundaryC2FromSource D a ha
    (WeakProblem.actualBoundaryC2OfSmoothAmbient
      (A := WeakProblem.sourceBoundarySmoothAtlas (toSourceDomain D))
      (WeakProblem.source_boundary_atlas_inverse_smooth (toSourceDomain D)) a ha F hF)

theorem sameBoundaryDN_iff_native {a : ℝ≥0}
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1<p)
    (γ1 γ2 : Space (m+1) → ℝ)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (f : FullBoundaryC2Holder D a) :
    SameBoundaryDN D p γ1 γ2 f.1 ↔
      WeakProblem.nonlinearDN (toSourceDomain D) hn hp γ1 hγ1
        (fullBoundaryC2NativeDatum D hp a f)=
      WeakProblem.nonlinearDN (toSourceDomain D) hn hp γ2 hγ2
        (fullBoundaryC2NativeDatum D hp a f) := by
  let A := WeakProblem.sourceBoundarySmoothAtlas (toSourceDomain D)
  let fS := fullBoundaryC2ToSource D a f
  let F0 := actualBoundaryCoordinateLift (A := A) fS.1
  have hF0 : ContDiff ℝ 1 F0 :=
    WeakProblem.actualBoundaryC2LiftC1 (A := A) (toSourceDomain D)
      (WeakProblem.source_boundary_atlas_forward_smooth (toSourceDomain D)) fS
  have hValues : ∀ P : frontier (D.carrier : Set (Space (m+1))),F0 P=f.1 P :=
    actual_boundary_coordinate_lift_restrict (A := A) fS.1
  constructor
  · intro h
    have hMem : MemW1p D.carrier p F0 (gradient F0) :=
      (memW1p_iff_source D.carrier p F0 (gradient F0)).mpr
        (WeakProblem.actual_global_C1_memW1p (toSourceDomain D) p F0 hF0)
    have hTrace : WeakProblem.geometricTrace (toSourceDomain D)
        ((memW1p_iff_source D.carrier p F0 (gradient F0)).mp hMem)=
          WeakProblem.boundaryValue (toSourceDomain D) (fullBoundaryC2NativeDatum D hp a f) :=
      WeakProblem.geometricTrace_actualBoundaryC2NativeDatum
        (A := A) (toSourceDomain D)
        (WeakProblem.source_boundary_atlas_forward_smooth (toSourceDomain D)) hp fS
    exact (sameFluxAtOneDatum_iff_geometric_nonlinearDN_eq_at
      D hn hp γ1 γ2 hγ1 hγ2 F0 (gradient F0) hMem
      (fullBoundaryC2NativeDatum D hp a f) hTrace).mp (h F0 hF0 hValues)
  · intro h F hF hVal
    have hMem : MemW1p D.carrier p F (gradient F) :=
      (memW1p_iff_source D.carrier p F (gradient F)).mpr
        (WeakProblem.actual_global_C1_memW1p (toSourceDomain D) p F hF)
    let BF := WeakProblem.actualC1BoundaryDatum (toSourceDomain D) hp F hF
    have hBF : BF=fullBoundaryC2NativeDatum D hp a f := by
      change WeakProblem.actualC1BoundaryDatum (toSourceDomain D) hp F hF=
        WeakProblem.actualC1BoundaryDatum (toSourceDomain D) hp F0 hF0
      apply WeakProblem.actual_C1_boundary_datum_eq_of_boundary_values
      intro P hP
      exact (hVal ⟨P,hP⟩).trans ((hValues ⟨P,hP⟩).symm)
    have hTrace : WeakProblem.geometricTrace (toSourceDomain D)
        ((memW1p_iff_source D.carrier p F (gradient F)).mp hMem)=
          WeakProblem.boundaryValue (toSourceDomain D) BF :=
      WeakProblem.geometricTrace_actualC1BoundaryDatum (toSourceDomain D) hp F hF
    apply (sameFluxAtOneDatum_iff_geometric_nonlinearDN_eq_at
      D hn hp γ1 γ2 hγ1 hγ2 F (gradient F) hMem BF hTrace).mpr
    simpa only [hBF] using h

theorem fullBoundaryC2NativeDatum_injective (D : SmoothBoundedDomain (m+1))
    (hp : 1<p) (a : ℝ≥0) :
    Function.Injective (fullBoundaryC2NativeDatum D hp a) := by
  intro f g h
  have hS := WeakProblem.actualBoundaryC2NativeDatum_injective
    (A := WeakProblem.sourceBoundarySmoothAtlas (toSourceDomain D))
    (toSourceDomain D)
    (WeakProblem.source_boundary_atlas_forward_smooth (toSourceDomain D)) hp h
  apply Subtype.ext
  exact congrArg (fun z : NativeBoundaryC2Holder D a => z.1) hS

theorem sameFullC2DNGermAt_iff_native
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1<p)
    (a : ℝ≥0) (ha : a≤1) (γ1 γ2 : Space (m+1) → ℝ)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (f0 : FullBoundaryC2Holder D a) :
    SameFullC2DNGermAt D p a γ1 γ2 f0.1 ↔
      ∃ V : Set (NativeBoundaryC2Holder D a),IsOpen V ∧
        fullBoundaryC2ToSource D a f0∈V ∧
        ∀ f∈V,
          WeakProblem.nonlinearDN (toSourceDomain D) hn hp γ1 hγ1
            (WeakProblem.actualBoundaryC2NativeDatum
              (A := WeakProblem.sourceBoundarySmoothAtlas (toSourceDomain D))
              (toSourceDomain D)
              (WeakProblem.source_boundary_atlas_forward_smooth (toSourceDomain D)) hp f)=
          WeakProblem.nonlinearDN (toSourceDomain D) hn hp γ2 hγ2
            (WeakProblem.actualBoundaryC2NativeDatum
              (A := WeakProblem.sourceBoundarySmoothAtlas (toSourceDomain D))
              (toSourceDomain D)
              (WeakProblem.source_boundary_atlas_forward_smooth (toSourceDomain D)) hp f) := by
  let e := fullBoundaryC2SourceHomeomorph D a ha
  constructor
  · rintro ⟨V,hV,⟨v0,hv0,he0⟩,hAll⟩
    have he : v0=f0 := Subtype.ext he0
    subst v0
    refine ⟨e '' V,e.isOpenMap _ hV,⟨f0,hv0,rfl⟩,?_⟩
    rintro f ⟨g,hg,rfl⟩
    exact (sameBoundaryDN_iff_native D hn hp γ1 γ2 hγ1 hγ2 g).mp (hAll g hg)
  · rintro ⟨V,hV,hf0,hAll⟩
    refine ⟨e ⁻¹' V,hV.preimage e.continuous,⟨f0,hf0,rfl⟩,?_⟩
    intro f hf
    exact (sameBoundaryDN_iff_native D hn hp γ1 γ2 hγ1 hγ2 f).mpr (hAll (e f) hf)

end PalomarPaper
