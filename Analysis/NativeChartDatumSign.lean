module

public import ChartClassicalDatum
public import NativeSmoothTangentDatum

/-! Exact sign identities for actual native H2 chart states and datum.
Native weak-graph uniqueness proves lower-order injectivity; the true
smooth datum graph and tangential datum field commute with negation.
No signed graph/representative certificate is assumed.
Codex AI, reusing native graph uniqueness and
Mathlib genuine derivative/LP calculus with upstream attribution. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

theorem native_H2_lowerOrder_injective {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (U V : WkpSpaceOn n 2 2 Ω)
    (h : lowerOrderCLM (by omega : 1≤2) U=lowerOrderCLM (by omega : 1≤2) V) :
    U=V := by
  apply WkpSpaceOn.ext_of_base_ae hΩ
  change (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) U) :
    EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
      wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) V)
  rw [h]

theorem nativeChartDatumH2_neg {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ ∞ f)
    (η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤) :
    nativeChartDatumH2 E hEi (fun x => -f x) hf.neg η= -nativeChartDatumH2 E hEi f hf η := by
  let H := nativeChartDatumH2 E hEi f hf η
  let G := nativeChartDatumH2 E hEi (fun x => -f x) hf.neg η
  have hLow : lowerOrderCLM (by omega : 1≤2) G= -(lowerOrderCLM (by omega : 1≤2) H) := by
    apply WkpSpaceOn.ext_of_base_ae (HalfSpace.isOpen_upper n)
    change (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) G) :
      EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n (HalfSpace.upper n)]
        wkpBaseCoordinateCLM (-(lowerOrderCLM (by omega : 1≤2) H))
    rw [map_neg]
    filter_upwards [nativeChartDatumH2_base_ae E hEi (fun x => -f x) hf.neg η,
      nativeChartDatumH2_base_ae E hEi f hf η,
      Lp.coeFn_neg (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) H))]
      with x hg hh hn
    change wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) G) x=
      (-wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) H)) x
    rw [hn,Pi.neg_apply,hg,hh]
    ring
  apply native_H2_lowerOrder_injective (HalfSpace.isOpen_upper n)
  simpa only [map_neg] using hLow

theorem smoothTangentDatumField_neg {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ ∞ f) (k : Fin n) :
    smoothTangentDatumField (fun x => -f x) k= -smoothTangentDatumField f k := by
  funext x
  apply PiLp.ext
  intro i
  change (if i=k then 0 else PDE.partialDeriv i (fun y => -f y) x)=
    -(if i=k then 0 else PDE.partialDeriv i f x)
  by_cases hi : i=k
  · simp only [if_pos hi,neg_zero]
  · simp only [if_neg hi]
    have hD : fderiv ℝ (fun y => -f y) x= -fderiv ℝ f x :=
      ((hf.differentiable (by simp) x).hasFDerivAt.neg).fderiv
    change fderiv ℝ (fun y => -f y) x (EuclideanSpace.single i 1)=
      -(fderiv ℝ f x (EuclideanSpace.single i 1))
    rw [hD]
    rfl

end WeightedCalderon.CriticalRegularity
