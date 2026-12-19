module
public import NonlinearDN
public import OriginalVariationBackground
/-! The actual fractional boundary datum of an ambient smooth source datum.
The trace-range construction is reused from the earlier proved
PalomarCanonical.exists_geometricDatum_of_sourceMemW1p, without importing
its production contract. Attribution: Codex AI;
genuine geometric trace range/kernel and fractional trace infrastructure.
New source API: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open Set MeasureTheory
open scoped ContDiff ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local notation "X" => Space (m+1)

def originalSmoothDatumMemW1p
    (D : SmoothBoundedDomain (m+1)) (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0) :
    MemW1p D.carrier p f0 (gradient f0) :=
  Nonlinear.memW1p_of_smooth_near_closure D p
    (⊤ : TopologicalSpace.Opens X) (subset_univ _) f0 hf0.contDiffOn

theorem exists_original_smooth_boundary_datum
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0) :
    ∃ B : BoundaryData D p,
      geometricTrace D (originalSmoothDatumMemW1p D f0 hf0) = boundaryValue D B := by
  letI := D.geometricAtlas
  have hf := originalSmoothDatumMemW1p (p := p) D f0 hf0
  have hreg : HasFractionalBoundaryRegularity D (geometricTrace D hf) := by
    apply (SobolevSpace.Trace.C1.Fractional.FiniteExponent.mem_range_traceLp_iff p hp _).mp
    exact ⟨hf.toAtlasSobolev,rfl⟩
  obtain ⟨B,hB⟩ := (mem_range_boundaryValue_iff D _).mpr hreg
  exact ⟨B,hB.symm⟩

def originalSmoothBoundaryDatum
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0) : BoundaryData D p :=
  Classical.choose (exists_original_smooth_boundary_datum D hp f0 hf0)

theorem geometricTrace_originalSmoothBoundaryDatum
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0) :
    geometricTrace D (originalSmoothDatumMemW1p D f0 hf0) =
      boundaryValue D (originalSmoothBoundaryDatum D hp f0 hf0) :=
  Classical.choose_spec (exists_original_smooth_boundary_datum D hp f0 hf0)

theorem original_sameTrace_geometricTrace_smoothDatum
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (u : X → ℝ) (g : X → X) (hu : MemW1p D.carrier p u g)
    (ht : SameTrace D.carrier p u f0 g (gradient f0)) :
    geometricTrace D hu = boundaryValue D (originalSmoothBoundaryDatum D hp f0 hf0) :=
  ((geometricTrace_eq_iff_sameTrace D hu
    (originalSmoothDatumMemW1p D f0 hf0)).mpr ht).trans
      (geometricTrace_originalSmoothBoundaryDatum D hp f0 hf0)

end WeightedCalderon.WeakProblem
