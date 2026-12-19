module
public import PhysicalCutoffTrace
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.ZeroTrace

/-! Actual smooth multiplication commutes with the genuine geometric Hilbert
trace on any operational C1 domain, including disconnected exterior strips.
The existing PDEAtlas global smooth density and classical trace are reused;
this is the same density argument as PhysicalCutoffTrace, generalized from
SmoothBoundedDomain to an arbitrary actual C1ExtensionAtlas.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open MeasureTheory Filter Set TopologicalSpace
open SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open WeightedCalderon.WeakProblem
open scoped ENNReal Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ}

def compactMeasureMultiplier {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (μ : Measure X)
    (χ : X → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL μ ∞ 2 2
    ((hχ.memLp_top_of_hasCompactSupport hχc μ).toLp χ)

theorem compactMeasureMultiplier_apply_ae
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (χ : X → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (u : Lp ℝ 2 μ) :
    compactMeasureMultiplier μ χ hχ hχc u =ᵐ[μ] fun x => χ x * u x := by
  have hm : compactMeasureMultiplier μ χ hχ hχc u =ᵐ[μ]
      fun x => ((hχ.memLp_top_of_hasCompactSupport hχc μ).toLp χ) x*u x := by
    exact (ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder
      ((hχ.memLp_top_of_hasCompactSupport hχc μ).toLp χ) u
  have hc := (hχ.memLp_top_of_hasCompactSupport hχc μ).coeFn_toLp
  filter_upwards [hm,hc] with x hx hcx
  simpa only [compactMeasureMultiplier,hcx] using hx

theorem scalarMultiplier_globalTest
    (Ω : Opens (ℝ^(m+1))) [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (EuclideanSpace Real (Fin (m+1))))]
    (χ : ℝ^(m+1) → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (φ : SobolevSpace.Trace.HalfSpace.GlobalTestFunction m) :
    compactScalarSobolevMultiplier Ω (2 : ENNReal) χ hχ hχc
      (globalTestFunctionToDomainW1pLinear (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1))))) (2 : ENNReal) φ) =
    globalTestFunctionToDomainW1pLinear (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1))))) (2 : ENNReal)
      (compactGlobalProduct χ hχ hχc φ) := by
  let u := globalTestFunctionToDomainW1pLinear (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1))))) (2 : ENNReal) φ
  let ψ := compactGlobalProduct χ hχ hχc φ
  have hu : (wkpCoordinateCLM (baseIndex (m+1) 1) u : ℝ^(m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] φ.1.toFun := by
    simpa only [u,globalTestFunctionToDomainW1pLinear_eq_mk,wkpCoordinateCLM_apply,
      baseIndex_toList,PDE.iteratedPartialDeriv] using
      mkWkpSpaceOnOfContDiff_apply_ae (p := (2 : ENNReal)) (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1)))))
        φ.1.toFun φ.1.contDiff φ.1.hasCompactSupport (baseIndex (m+1) 1)
  have hψ : (wkpCoordinateCLM (baseIndex (m+1) 1)
      (globalTestFunctionToDomainW1pLinear (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1))))) (2 : ENNReal) ψ) :
      ℝ^(m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] fun x => χ x * φ.1.toFun x := by
    simpa only [globalTestFunctionToDomainW1pLinear_eq_mk,wkpCoordinateCLM_apply,
      baseIndex_toList,PDE.iteratedPartialDeriv,ψ,compactGlobalProduct] using
      mkWkpSpaceOnOfContDiff_apply_ae (p := (2 : ENNReal)) (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1)))))
        ψ.1.toFun ψ.1.contDiff ψ.1.hasCompactSupport (baseIndex (m+1) 1)
  apply WkpSpaceOn.ext_of_base_ae Ω.isOpen
  filter_upwards [compactScalarSobolevMultiplier_base_ae Ω (2 : ENNReal) χ hχ hχc u,
    hu,hψ] with x hmx hux hψx
  exact hmx.trans ((congrArg (fun z => χ x*z) hux).trans hψx.symm)

theorem trace_scalarMultiplier
    (Ω : Opens (ℝ^(m+1))) [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (EuclideanSpace Real (Fin (m+1))))]
    (χ : ℝ^(m+1) → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (u : HkSpaceOn (m+1) 1 (Ω : Set (EuclideanSpace Real (Fin (m+1))))) :
    trace (m := m) (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1))))) (compactScalarSobolevMultiplier Ω (2 : ENNReal) χ hχ hχc u) =
      compactMeasureMultiplier (surfaceMeasure (Ω : Set (EuclideanSpace Real (Fin (m+1))))) χ hχ.continuous hχc
        (trace (m := m) (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1))))) u) := by
  have hclassical (φ : SobolevSpace.Trace.HalfSpace.GlobalTestFunction m) :
      trace (m := m) (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1))))) (compactScalarSobolevMultiplier Ω (2 : ENNReal) χ hχ hχc
        (globalTestFunctionToDomainW1pLinear (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1))))) (2 : ENNReal) φ)) =
      compactMeasureMultiplier (surfaceMeasure (Ω : Set (EuclideanSpace Real (Fin (m+1))))) χ hχ.continuous hχc
        (trace (m := m) (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1)))))
          (globalTestFunctionToDomainW1pLinear (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1))))) (2 : ENNReal) φ)) := by
    rw [scalarMultiplier_globalTest,trace_classical,trace_classical]
    apply Lp.ext
    filter_upwards [
      globalTestFunctionBoundaryLpLinear_apply_ae (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1))))) (2 : ENNReal)
        (compactGlobalProduct χ hχ hχc φ),
      compactMeasureMultiplier_apply_ae (surfaceMeasure (Ω : Set (EuclideanSpace Real (Fin (m+1))))) χ hχ.continuous hχc
        (globalTestFunctionBoundaryLpLinear (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1))))) (2 : ENNReal) φ),
      globalTestFunctionBoundaryLpLinear_apply_ae (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1))))) (2 : ENNReal) φ]
        with x hψx hmx hφx
    rw [hmx,hφx,hψx]
    rfl
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp
    ((denseRange_globalTestFunctionToDomainW1pLinear (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1)))))
      (2 : ENNReal) (by norm_num)) u)
  choose φ hφ using hv
  have hseq : Tendsto
      (fun j => globalTestFunctionToDomainW1pLinear (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1))))) (2 : ENNReal) (φ j))
      atTop (𝓝 u) := by
    convert ht using 1
    funext j
    exact hφ j
  have hl := (((trace (m := m) (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1)))))).comp
    (compactScalarSobolevMultiplier Ω (2 : ENNReal) χ hχ hχc)).continuous.tendsto u).comp hseq
  have hr := (((compactMeasureMultiplier (surfaceMeasure (Ω : Set (EuclideanSpace Real (Fin (m+1))))) χ hχ.continuous hχc).comp
    (trace (m := m) (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1))))))).continuous.tendsto u).comp hseq
  exact tendsto_nhds_unique hl (hr.congr (fun j => (hclassical (φ j)).symm))

end WeightedCalderon.PhysicalExterior
