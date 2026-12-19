module
public import OriginalFluxQuadraticLocalBoundaryAgreement
public import ActualOriginalDataGlobalAgreement
/-! Literal fixed-datum flux and quadratic-form uniqueness, for BOTH
strict-p regimes and every n>=3 (including p=n). Only the first ORIGINAL
Dirichlet background is required noncritical on the entire closure.
The actual original second state, both regular collars, true boundary DATA
and every-frontier original agreement are constructed from the measured
hypotheses. The paired genuine source/Green and continuation proofs then
give equality throughout the closed domain. No whole DN-map equality,
neighbouring datum/germ, geometry, Green or potential certificate is input.
The canonical quadratic scalar is already proved equal to the true original
affine minimum or FULL critical/finite-energy constrained minimum.
Codex AI; all attributed original state/second-variation, boundary
inverse, actual source and Green/gauge continuation proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory TopologicalSpace
open WeightedCalderon.WeakProblem
open WeightedCalderon.SuperquadraticSource WeightedCalderon.SingularSource
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.ConductivityMetric
open scoped ContDiff ENNReal NNReal Sobolev Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance : NeZero (m+1) := ⟨by omega⟩
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
local notation "X" => Space (m+1)

theorem original_flux_quadratic_global_uniqueness
    (D : SmoothBoundedDomain (m+1)) (hn : 2 < m+1) (hp : 1 < p) (hpne : p≠2)
    (γ1 γ2 : X → ℝ)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (u1 : X → ℝ) (g1 : X → X)
    (hu1 : IsWeakSolution D.carrier p γ1 u1 g1)
    (ht1 : SameTrace D.carrier p u1 f0 g1 (gradient f0))
    (hg1 : ContinuousOn g1 (closure (D.carrier : Set X)))
    (hNon1 : ∀ x∈closure (D.carrier : Set X),g1 x≠0)
    (hDN0 : nonlinearDN D (by omega) hp γ1 hγ1
        (originalSmoothBoundaryDatum D hp f0 hf0) =
      nonlinearDN D (by omega) hp γ2 hγ2 (originalSmoothBoundaryDatum D hp f0 hf0))
    (hQ : ∀ φ : 𝓓((⊤ : Opens X),ℝ),
      nonlinearBoundaryQuadraticValue D (by omega) hp γ1 hγ1
        (originalSmoothBoundaryDatum D hp f0 hf0)
        (originalSmoothBoundaryDatum D hp φ.toFun φ.contDiff) =
      nonlinearBoundaryQuadraticValue D (by omega) hp γ2 hγ2
        (originalSmoothBoundaryDatum D hp f0 hf0)
        (originalSmoothBoundaryDatum D hp φ.toFun φ.contDiff)) :
    EqOn γ1 γ2 (closure (D.carrier : Set X)) := by
  obtain ⟨F1, F2, _Ψ2, _β, _Cu, O1, O, A1, _A2, _c1, _c2, _δ, _χ,
    hF1, hF2, hweak1, hweak2, ha1, ha2, _hne1, _hne2,
    _hf0W, _hF1c, _hF2c, _hβ0, _hβ1, _hHolder, _hF1front, _hF2front,
    hField1, _hAEu1, _hAEg1, _hTrace1, _hTrace2, _hGeo1, _hGeo2,
    _hFlux, hRelative2, _hO1, _hClosureO1, _hNonO1, hO, hΓO,
    _hOO1, hNon2O, _hδ, _hFloor, _hΨ2, _hΨ2c, _hValΨ, _hGradΨ,
    _hNonΨ, hA1, _hA2, hAM1, _hAM2, _hc1, _hc2, _hEll1, _hEll2,
    _hχsupport, _hχfront, _hχid, hDataSuper, hDataSing, hLocal⟩ :=
      exists_original_flux_quadratic_DATA_local_boundary_agreement
        D hn hp hpne γ1 γ2 hγ1 hγ2 f0 hf0 u1 g1 hu1 ht1 hg1 hNon1 hDN0 hQ
  have hNonF1 : ∀ x ∈ closure (D.carrier : Set X), gradient F1 x ≠ 0 := by
    intro x hx
    rw [hField1 hx]
    exact hNon1 x hx
  exact (actual_original_DATA_local_agreement_implies_closed_agreement
    D (by omega) hp hpne γ1 γ2 F1 F2 hγ1 hγ2 hF1 hF2 ha1 ha2
      hweak1 hweak2 hRelative2 hNonF1 O hO hΓO hNon2O A1 hA1 hAM1
      hDataSuper hDataSing hLocal).1

end WeightedCalderon.CriticalRegularity
