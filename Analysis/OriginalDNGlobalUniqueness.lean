module
public import OriginalFluxQuadraticGlobalUniqueness
public import OriginalCommonNoncriticalCauchyDatum
public import SourceC2GermOriginalFluxQuadraticValues
/-! Global ORIGINAL nonlinear DN uniqueness from the literal whole native map.
The accepted original noncritical Dirichlet theorem constructs the first
background and common smooth datum. Whole map equality gives fixed-datum
flux and canonical quadratic equality along every smooth affine line.
The separately proved literal flux/Q global theorem completes BOTH strict-p
branches. No selected background, collar, DATA, Green or potential premise
is supplied. Codex AI; attributed original noncritical existence,
true trace/weak uniqueness, original energy/second-variation and actual
paired Green/gauge continuation proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter MeasureTheory TopologicalSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local notation "X" => Space (m + 1)

theorem original_nonlinear_DN_global_uniqueness
    (D : SmoothBoundedDomain (m + 1)) (hn : 2 < m + 1)
    (hp : 1 < p) (hpne : p ≠ 2)
    (γ1 γ2 : X → ℝ)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (hDN : nonlinearDN D (by omega) hp γ1 hγ1 =
      nonlinearDN D (by omega) hp γ2 hγ2) :
    EqOn γ1 γ2 (closure (D.carrier : Set X)) := by
  obtain ⟨f0, u1, _u2, _g2, _W, hf0, hu1, _hu2, _hf0c, _hfMem,
    ht1, _ht2, _hNative1, _hNative2, _hEq, _hClosureW, _hu1smooth,
    hg1, hNon1, _hWin, _hPDE, hDN0, _hUnique⟩ :=
      exists_original_common_noncritical_cauchy_datum_of_nonlinearDN_eq
        D (by omega) hp γ1 γ2 hγ1 hγ2 hDN
  apply original_flux_quadratic_global_uniqueness
    D hn hp hpne γ1 γ2 hγ1 hγ2 f0 hf0 u1 (gradient u1)
      hu1 ht1 hg1 hNon1 hDN0
  intro φ
  apply nonlinearBoundaryQuadraticValue_eq_of_eventual_affine_line_nonlinearDN_eq
    D (by omega) hp γ1 γ2 hγ1 hγ2
  exact Filter.Eventually.of_forall (fun t => congrFun hDN
    (originalSmoothBoundaryDatum D hp f0 hf0 +
      t • originalSmoothBoundaryDatum D hp φ.toFun φ.contDiff))

end WeightedCalderon.CriticalRegularity
