module

public import PhysicalHilbertTrace
public import CompactScalarSobolevMultiplier
public import PDE.Spaces.Sobolev.Approximation.Density.Global

/-!
# Actual physical trace of the same compact real cutoff

The product formula is proved first on genuine global smooth test functions,
then passed to every actual H1 field by the proved smooth density and actual
continuity of both Sobolev and surface multipliers. Thus the same compact
real cutoff in both interior lift slots is the literal multiplication by
its boundary restriction in both physical boundary slots.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Filter Set
open scoped ENNReal Sobolev Topology
open SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure

variable {m : ℕ}
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

def compactGlobalProduct (χ : Space (m + 1) → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (φ : SobolevSpace.Trace.HalfSpace.GlobalTestFunction m) : SobolevSpace.Trace.HalfSpace.GlobalTestFunction m :=
  ⟨⟨fun x => χ x * φ.1.toFun x, hχ.mul φ.1.contDiff, hχc.mul_right, subset_univ _⟩, subset_univ _⟩

theorem compactScalarSobolevMultiplier_globalTest (D : SmoothBoundedDomain (m + 1))
    (χ : Space (m + 1) → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (φ : SobolevSpace.Trace.HalfSpace.GlobalTestFunction m) :
    let _ := D.geometricAtlas
    compactScalarSobolevMultiplier (k := 1) D.carrier 2 χ hχ hχc
      (globalTestFunctionToDomainW1pLinear (Ω := (D.carrier : Set (Space (m + 1)))) (2 : ENNReal) φ) =
        globalTestFunctionToDomainW1pLinear (Ω := (D.carrier : Set (Space (m + 1)))) (2 : ENNReal) (compactGlobalProduct χ hχ hχc φ) := by
  let _ := D.geometricAtlas
  let U := globalTestFunctionToDomainW1pLinear (Ω := (D.carrier : Set (Space (m + 1)))) (2 : ENNReal) φ
  let ψ := compactGlobalProduct χ hχ hχc φ
  have hU : (wkpCoordinateCLM (baseIndex (m + 1) 1) U : Space (m + 1) → ℝ) =ᵐ[domainMeasure D.carrier] φ.1.toFun := by
    simpa only [U, globalTestFunctionToDomainW1pLinear_eq_mk, wkpCoordinateCLM_apply, baseIndex_toList, PDE.iteratedPartialDeriv, domainMeasure, SobolevSpace.domainMeasure] using
      mkWkpSpaceOnOfContDiff_apply_ae (p := (2 : ENNReal)) (Ω := (D.carrier : Set (Space (m + 1))))
        φ.1.toFun φ.1.contDiff φ.1.hasCompactSupport (baseIndex (m + 1) 1)
  have hψ : (wkpCoordinateCLM (baseIndex (m + 1) 1)
      (globalTestFunctionToDomainW1pLinear (Ω := (D.carrier : Set (Space (m + 1)))) (2 : ENNReal) ψ) : Space (m + 1) → ℝ)
        =ᵐ[domainMeasure D.carrier] (fun x => χ x * φ.1.toFun x) := by
    simpa only [globalTestFunctionToDomainW1pLinear_eq_mk, wkpCoordinateCLM_apply, baseIndex_toList, PDE.iteratedPartialDeriv, ψ, compactGlobalProduct, domainMeasure, SobolevSpace.domainMeasure] using
      mkWkpSpaceOnOfContDiff_apply_ae (p := (2 : ENNReal)) (Ω := (D.carrier : Set (Space (m + 1))))
        ψ.1.toFun ψ.1.contDiff ψ.1.hasCompactSupport (baseIndex (m + 1) 1)
  apply WkpSpaceOn.ext_of_base_ae D.carrier.isOpen
  filter_upwards [compactScalarSobolevMultiplier_base_ae D.carrier (2 : ENNReal) χ hχ hχc U, hU, hψ]
    with x hMx hUx hψx
  exact hMx.trans ((congrArg (fun z => χ x * z) hUx).trans hψx.symm)

theorem physicalTraceTwo_scalarMultiplier (D : SmoothBoundedDomain (m + 1))
    (χ : Space (m + 1) → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (U : WkpSpaceOn (m + 1) 1 2 (D.carrier : Set (Space (m + 1)))) :
    physicalTraceTwo D (compactScalarSobolevMultiplier D.carrier (2 : ENNReal) χ hχ hχc U) =
      compactSurfaceMultiplier D χ hχ.continuous hχc (physicalTraceTwo D U) := by
  let _ := D.geometricAtlas
  have hclassical (φ : SobolevSpace.Trace.HalfSpace.GlobalTestFunction m) :
      physicalTraceTwo D (compactScalarSobolevMultiplier D.carrier (2 : ENNReal) χ hχ hχc
        (globalTestFunctionToDomainW1pLinear (Ω := (D.carrier : Set (Space (m + 1)))) (2 : ENNReal) φ)) =
          compactSurfaceMultiplier D χ hχ.continuous hχc
            (physicalTraceTwo D (globalTestFunctionToDomainW1pLinear (Ω := (D.carrier : Set (Space (m + 1)))) (2 : ENNReal) φ)) := by
    rw [compactScalarSobolevMultiplier_globalTest, physicalTraceTwo_classical, physicalTraceTwo_classical]
    apply Lp.ext
    filter_upwards [globalTestFunctionBoundaryLpLinear_apply_ae (Ω := (D.carrier : Set (Space (m + 1)))) (2 : ENNReal) (compactGlobalProduct χ hχ hχc φ),
      compactSurfaceMultiplier_apply_ae D χ hχ.continuous hχc
        (globalTestFunctionBoundaryLpLinear (Ω := (D.carrier : Set (Space (m + 1)))) (2 : ENNReal) φ),
      globalTestFunctionBoundaryLpLinear_apply_ae (Ω := (D.carrier : Set (Space (m + 1)))) (2 : ENNReal) φ]
      with x hψx hMx hφx
    rw [hMx, hφx, hψx]
    rfl
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp
    ((denseRange_globalTestFunctionToDomainW1pLinear (Ω := (D.carrier : Set (Space (m + 1)))) (2 : ENNReal) (by norm_num)) U)
  choose φ hφ using hv
  have hseq : Tendsto (fun j => globalTestFunctionToDomainW1pLinear (Ω := (D.carrier : Set (Space (m + 1)))) (2 : ENNReal) (φ j)) atTop (𝓝 U) := by
    convert ht using 1
    funext j
    exact hφ j
  have hleft := (((physicalTraceTwo D).comp (compactScalarSobolevMultiplier D.carrier (2 : ENNReal) χ hχ hχc)).continuous.tendsto U).comp hseq
  have hright := (((compactSurfaceMultiplier D χ hχ.continuous hχc).comp (physicalTraceTwo D)).continuous.tendsto U).comp hseq
  exact tendsto_nhds_unique hleft (hright.congr (fun j => (hclassical (φ j)).symm))

theorem compactCoefficientMultiplier_eq_scalar (D : SmoothBoundedDomain (m + 1))
    (χ : Space (m + 1) → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (U : WkpSpaceOn (m + 1) 1 2 (D.carrier : Set (Space (m + 1)))) :
    wkTopMultiplierCLM (n := m + 1) (k := 1) (Ω := (D.carrier : Set (Space (m + 1))))
      (by norm_num) D.carrier.isOpen (compactCutoffCoefficient D χ hχ hχc) U =
        compactScalarSobolevMultiplier D.carrier (2 : ENNReal) χ hχ hχc U := by
  rw [wkTopMultiplierCLM_apply]
  apply WkpSpaceOn.ext_of_base_ae D.carrier.isOpen
  have hp := wkTopProduct_base_ae (n := m + 1) (k := 1) (Ω := (D.carrier : Set (Space (m + 1))))
    (by norm_num) D.carrier.isOpen (compactCutoffCoefficient D χ hχ hχc) U
  have hc := compactCutoffCoefficient_base_ae D χ hχ hχc
  have hm := compactScalarSobolevMultiplier_base_ae D.carrier (2 : ENNReal) χ hχ hχc U
  filter_upwards [hp, hc, hm] with x hpx hcx hmx
  exact hpx.trans ((congrArg (fun z => z * baseRepresentative U x) hcx).trans hmx.symm)

theorem physicalCutoffHilbertLifting_trace (D : SmoothBoundedDomain (m + 1))
    (χ : Space (m + 1) → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (F : BoundaryData D 2) :
    physicalTraceTwo D (physicalCutoffHilbertLifting D χ hχ hχc F) =
      compactSurfaceMultiplier D χ hχ.continuous hχc (physicalBoundaryValueTwo D F) := by
  have heq : physicalCutoffHilbertLifting D χ hχ hχc F =
      compactScalarSobolevMultiplier D.carrier (2 : ENNReal) χ hχ hχc (physicalHilbertLifting D F) :=
    compactCoefficientMultiplier_eq_scalar D χ hχ hχc (physicalHilbertLifting D F)
  rw [heq, physicalTraceTwo_scalarMultiplier, physicalTraceTwo_lifting]

end WeightedCalderon.WeakProblem

end
