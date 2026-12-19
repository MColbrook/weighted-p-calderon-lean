module
public import SmoothBoundaryDatumInteroperability
public import HigherBoundaryDensity
public import CompactBoundaryTraceDensity
/-! The original smooth datum and the physical compact trace are the SAME
actual direction at both exponents. Actual native Sobolev graph uniqueness,
not a supplied trace certificate, identifies the original MemW1p package
with the genuine compact global test embedding. The actual higher-to-H1/2
trace transport then gives the exact physical datum used in smooth Q density.
Codex AI; attributed original geometric/native trace range, the explicit
fractional baseline, weak-coordinate uniqueness and higher-trace compatibility
are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open Set Filter MeasureTheory
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open WeightedCalderon.GreenSource
open scoped ContDiff ENNReal Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
local notation "X" => Space (m+1)

theorem original_compact_smooth_native_graph_eq_globalTest
    (D : SmoothBoundedDomain (m+1)) (φ : 𝓓((⊤ : TopologicalSpace.Opens X),ℝ)) :
    letI := D.geometricAtlas
    (originalSmoothDatumMemW1p (p := p) D φ.toFun φ.contDiff).toAtlasSobolev =
      globalTestFunctionToDomainW1pLinear
        (Ω := (D.carrier : Set X)) (ENNReal.ofReal p) ⟨φ,subset_univ _⟩ := by
  letI := D.geometricAtlas
  rw [globalTestFunctionToDomainW1pLinear_eq_mk]
  apply WkpSpaceOn.ext_of_base_ae D.carrier.isOpen
  have hWeak := (originalSmoothDatumMemW1p (p := p) D φ.toFun φ.contDiff).toAtlasSobolev_value_ae
  have hClassical :
      (wkpBaseCoordinateCLM
        (mkWkpSpaceOnOfContDiff (k := 1) (p := ENNReal.ofReal p)
          (Ω := (D.carrier : Set X)) φ.toFun φ.contDiff φ.hasCompactSupport) : X → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] φ.toFun := by
    simpa only [wkpBaseCoordinateCLM_apply,baseIndex_toList,PDE.iteratedPartialDeriv] using
      mkWkpSpaceOnOfContDiff_apply_ae (k := 1) (p := ENNReal.ofReal p)
        (Ω := (D.carrier : Set X)) φ.toFun φ.contDiff φ.hasCompactSupport
        (baseIndex (m+1) 1)
  exact hWeak.trans hClassical.symm

theorem originalSmoothBoundaryDatum_compact_eq_fractional_globalTest
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens X),ℝ)) :
    letI := D.geometricAtlas
    originalSmoothBoundaryDatum D hp φ.toFun φ.contDiff =
      BoundaryFractional.fractionalTraceOperator p hp
        (globalTestFunctionToDomainW1pLinear
          (Ω := (D.carrier : Set X)) (ENNReal.ofReal p) ⟨φ,subset_univ _⟩) := by
  letI := D.geometricAtlas
  rw [←smoothDirichletBoundaryDatum_eq_originalSmoothBoundaryDatum]
  change BoundaryFractional.fractionalTraceOperator p hp
    (originalSmoothDatumMemW1p D φ.toFun φ.contDiff).toAtlasSobolev = _
  rw [original_compact_smooth_native_graph_eq_globalTest]

theorem physicalHigherBoundaryEmbedding_originalSmoothBoundaryDatum_compact
    (D : SmoothBoundedDomain (m+1)) (hp : 2 < p)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens X),ℝ)) :
    physicalHigherBoundaryEmbedding D hp
      (originalSmoothBoundaryDatum D (lt_trans (by norm_num) hp) φ.toFun φ.contDiff) =
      physicalFractionalTraceTwo D (compactBoundaryLift D φ) := by
  letI := D.geometricAtlas
  rw [originalSmoothBoundaryDatum_compact_eq_fractional_globalTest,
    physicalHigherBoundaryEmbedding_globalTest]
  exact congrArg (physicalFractionalTraceTwo D)
    (compactBoundaryLift_eq_globalTest D ⟨φ,subset_univ _⟩).symm

end WeightedCalderon.WeakProblem
