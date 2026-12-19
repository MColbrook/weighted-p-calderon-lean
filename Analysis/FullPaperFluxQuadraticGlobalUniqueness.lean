module
public import FullPaperFixedDatumFluxSourceBridge
public import OriginalFluxQuadraticGlobalUniqueness
/-! Pure Mathlib-vocabulary statement of literal fixed-datum uniqueness.
The full weak flux at ONE smooth datum and the actual two-sided canonical
quadratic value in EVERY smooth boundary direction suffice. The native
datum/trace and energy identifications are proved, with no selected second
state, regular collar, geometry, Green or potential certificate.
Codex AI; the separately reviewed pure weak/energy/fixed-flux bridges
by Codex AI and the original source/global proofs are reused.
No Challenge is imported. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace
open WeightedCalderon
open scoped ContDiff ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem flux_quadratic_global_uniqueness {m : ℕ}
    (D : SmoothBoundedDomain (m + 1)) (hn : 2 < m + 1)
    (p : ℝ) (hp : 1 < p) (hpne : p ≠ 2)
    (γ1 γ2 : Space (m + 1) → ℝ)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (f0 : Space (m + 1) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (u1 : Space (m + 1) → ℝ) (g1 : Space (m + 1) → Space (m + 1))
    (hu1 : IsWeakSolution D.carrier p γ1 u1 g1)
    (ht1 : SameTrace D.carrier p u1 f0 g1 (gradient f0))
    (hg1 : ContinuousOn g1 (closure (D.carrier : Set (Space (m + 1)))))
    (hNon1 : ∀ x ∈ closure (D.carrier : Set (Space (m + 1))), g1 x ≠ 0)
    (hFlux : SameFluxAtOneDatum D.carrier p γ1 γ2 f0 (gradient f0))
    (hQ : ∀ φ : SmoothTest (⊤ : Opens (Space (m + 1))),
      quadraticBoundaryValue D.carrier p γ1 f0 (gradient f0)
          φ.toFun (gradient φ.toFun) =
        quadraticBoundaryValue D.carrier p γ2 f0 (gradient f0)
          φ.toFun (gradient φ.toFun)) :
    EqOn γ1 γ2 (closure (D.carrier : Set (Space (m + 1)))) := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_le_ofReal (le_of_lt hp))⟩
  let Ds := toSourceDomain D
  let F := WeakProblem.originalSmoothBoundaryDatum Ds hp f0 hf0
  have hfS : WeakProblem.MemW1p Ds.carrier p f0 (gradient f0) :=
    WeakProblem.originalSmoothDatumMemW1p Ds f0 hf0
  have hf : MemW1p D.carrier p f0 (gradient f0) :=
    (memW1p_iff_source D.carrier p f0 (gradient f0)).mpr hfS
  have hF : WeakProblem.geometricTrace Ds
      ((memW1p_iff_source D.carrier p f0 (gradient f0)).mp hf) =
        WeakProblem.boundaryValue Ds F :=
    WeakProblem.geometricTrace_originalSmoothBoundaryDatum Ds hp f0 hf0
  have hNativeFlux := (sameFluxAtOneDatum_iff_geometric_nonlinearDN_eq_at
    D (by omega) hp γ1 γ2 hγ1 hγ2 f0 (gradient f0) hf F hF).mp hFlux
  apply CriticalRegularity.original_flux_quadratic_global_uniqueness
    Ds hn hp hpne γ1 γ2 hγ1 hγ2 f0 hf0 u1 g1
      ((weakSolution_iff_source D.carrier p γ1 u1 g1).mp hu1)
      ((sameTrace_iff_source D.carrier p u1 f0 g1 (gradient f0)).mp ht1)
      hg1 hNon1 hNativeFlux
  intro φ
  let Φ := WeakProblem.originalSmoothBoundaryDatum Ds hp φ.toFun φ.contDiff
  have hPhiS : WeakProblem.MemW1p Ds.carrier p φ.toFun (gradient φ.toFun) :=
    WeakProblem.originalSmoothDatumMemW1p Ds φ.toFun φ.contDiff
  have hPhi : MemW1p D.carrier p φ.toFun (gradient φ.toFun) :=
    (memW1p_iff_source D.carrier p φ.toFun (gradient φ.toFun)).mpr hPhiS
  have hΦ : WeakProblem.geometricTrace Ds
      ((memW1p_iff_source D.carrier p φ.toFun (gradient φ.toFun)).mp hPhi) =
        WeakProblem.boundaryValue Ds Φ :=
    WeakProblem.geometricTrace_originalSmoothBoundaryDatum Ds hp φ.toFun φ.contDiff
  exact (quadraticBoundaryValue_eq_nonlinearBoundaryQuadraticValue
    D (by omega) hp γ1 hγ1 f0 (gradient f0) hf F hF
      φ.toFun (gradient φ.toFun) hPhi Φ hΦ).symm.trans
    ((hQ φ).trans (quadraticBoundaryValue_eq_nonlinearBoundaryQuadraticValue
      D (by omega) hp γ2 hγ2 f0 (gradient f0) hf F hF
        φ.toFun (gradient φ.toFun) hPhi Φ hΦ))

end PalomarPaper
