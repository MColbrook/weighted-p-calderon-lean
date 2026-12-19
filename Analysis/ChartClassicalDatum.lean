module

public import TransformedGradient
public import NativeWindowCoordinates
public import PDE.Elliptic.Regularity.Quasilinear.Boundary.Chart.Gradient

/-! True classical datum gradient in an actual boundary chart.
The derivative of the genuine chart inverse is proved to cancel the
chart derivative by equality of the inverse germs. The real Mathlib
gradient chain rule and the actual adjoints then show
DE^T D(f0 o E^-1)=Df0, on the TRUE chart target. The ambient smooth
datum is cut off into an actual H2 halfspace graph; all weak bases and
gradients are identified, with genuine equality of germs on its core.
No datum gradient identity, H2 graph, inverse cancellation or unknown
boundary continuity is supplied. Reuse attributed actual native smooth
graph construction and Mathlib/previously checked gradient chain proof.
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

theorem chartGradientMap_classical_datum {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (f0 : EuclideanSpace ℝ (Fin n) → ℝ) (hf0 : ContDiff ℝ 1 f0)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ E.target) :
    chartGradientMap E y (gradient (fun z => f0 (E.symm z)) y)=gradient f0 (E.symm y) := by
  let x := E.symm y
  have hx : x ∈ E.source := E.map_target hy
  have hround : id =ᶠ[nhds x] (fun z => E.symm (E z)) :=
    Filter.eventually_of_mem (E.open_source.mem_nhds hx) (fun z hz => (E.left_inv hz).symm)
  have hd := ((hEi.differentiable_one (E x)).hasFDerivAt.comp x
    (hE.differentiable_one x).hasFDerivAt).congr_of_eventuallyEq hround
  have hinv0 := hd.unique (hasFDerivAt_id x)
  have hinv : (fderiv ℝ (fun z => E.symm z) y).comp
      (fderiv ℝ (fun z => E z) (E.symm y))=ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa only [x,E.right_inv hy] using hinv0
  have hgrad := Profile.gradient_comp_fderiv_adjoint (fun z => E.symm z) f0 y
    (hEi.differentiable_one y) (hf0.differentiable_one _)
  rw [hgrad]
  simpa only [chartGradientMap,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.id_apply] using
      congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
        T.adjoint (gradient f0 (E.symm y))) hinv

def nativeChartDatumH2 {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (f0 : EuclideanSpace ℝ (Fin n) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤) :
    WkpSpaceOn n 2 2 (HalfSpace.upper n) :=
  mkWkpSpaceOnOfContDiff (k := 2) (p := 2) (Ω := HalfSpace.upper n)
    (fun y => η y*f0 (E.symm y))
    (η.contDiff.mul (hf0.comp hEi)) η.hasCompactSupport.mul_right

theorem nativeChartDatumH2_base_ae {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (f0 : EuclideanSpace ℝ (Fin n) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤) :
    (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) (nativeChartDatumH2 E hEi f0 hf0 η)) :
      EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n (HalfSpace.upper n)]
        fun y => η y*f0 (E.symm y) := by
  simpa only [nativeChartDatumH2,wkpBaseCoordinateCLM_apply,lowerOrderCLM_apply,
    DerivIndex.castOrder_baseIndex,baseIndex_toList,PDE.iteratedPartialDeriv] using
    mkWkpSpaceOnOfContDiff_apply_ae (k := 2) (p := 2) (Ω := HalfSpace.upper n)
      (fun y => η y*f0 (E.symm y))
      (η.contDiff.mul (hf0.comp hEi)) η.hasCompactSupport.mul_right (baseIndex n 2)

theorem nativeChartDatumH2_gradient_ae {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (f0 : EuclideanSpace ℝ (Fin n) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤) :
    (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) (nativeChartDatumH2 E hEi f0 hf0 η)) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        =ᵐ[domainMeasure n (HalfSpace.upper n)] gradient (fun y => η y*f0 (E.symm y)) := by
  let H := nativeChartDatumH2 E hEi f0 hf0 η
  have hcoord (i : Fin n) :
      (wkpCoordinateCLM (singleDerivIndex n i) (lowerOrderCLM (by omega : 1 ≤ 2) H) :
        EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n (HalfSpace.upper n)]
          fun y => PDE.partialDeriv i (fun z => η z*f0 (E.symm z)) y := by
    have hrow := mkWkpSpaceOnOfContDiff_apply_ae (k := 2) (p := 2) (Ω := HalfSpace.upper n)
      (fun y => η y*f0 (E.symm y))
      (η.contDiff.mul (hf0.comp hEi)) η.hasCompactSupport.mul_right (firstDerivIndex n 2 (by norm_num) i)
    simp only [firstDerivIndex_toList,PDE.iteratedPartialDeriv] at hrow
    simpa only [H,nativeChartDatumH2,wkpCoordinateCLM_apply,lowerOrderCLM_apply,
      DerivIndex.castOrder_singleDerivIndex] using! hrow
  filter_upwards [wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1 ≤ 2) H),
    ae_all_iff.mpr hcoord] with x hg hc
  apply PiLp.ext
  intro i
  rw [hg i]
  change wkpCoordinateCLM (singleDerivIndex n i) (lowerOrderCLM (by omega : 1 ≤ 2) H) x=_
  rw [hc i]
  exact (PDE.gradient_apply_eq_partialDeriv _ x i).symm

end WeightedCalderon.CriticalRegularity
