module
public import PDE.Spaces.Sobolev.Boundary.Trace.VectorValued.HalfSpace.HeightAverage
public import PDE.Spaces.Sobolev.Boundary.Trace.VectorValued.HalfSpace.Scalar
public import Mathlib.MeasureTheory.Function.LpOrder

/-! True order for the actual halfspace trace without a continuous representative.
The real positive-height averaging operator preserves AE positivity by
Fubini and the actual nonnegative integral. The proved native Sobolev
height-average limit and the closed positive cone of Lp then give
positivity of the actual completed trace. No boundary value, slice
representative, finite volume or state continuity is supplied.
Reuse: PDEAtlas Team Apache-2.0 actual height-average/trace-limit and
scalar-graph isometry, immutable 5667695a5658fd715b2b0066e961f33fe056b258;
Mathlib actual Lp closed order topology. New assembly: Codex AI.
This lemma alone gives no normal derivative bound or boundary regularity.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

 theorem halfspace_heightAverage_nonneg_of_ae {m : ℕ}
    {u : EuclideanSpace ℝ (Fin (m+1)) → ℝ}
    (hu : ∀ᵐ x ∂volume.restrict (HalfSpace.upper (m+1)),0 ≤ u x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin m),0 ≤ heightAverage ε u y := by
  have hprod := measurePreserving_joinTangentialNormal_upper.quasiMeasurePreserving.ae hu
  have hsmall : (volume : Measure (EuclideanSpace ℝ (Fin m))).prod (volume.restrict (Ioc 0 ε)) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin m))).prod positiveNormalMeasure :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (fun _ => And.left) le_rfl)
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_mono hsmall hprod)] with y hy
  change 0 ≤ ε⁻¹*(∫ t in Ioc 0 ε,u (joinTangentialNormal (y,t)))
  exact mul_nonneg (inv_nonneg.mpr hε.le) (integral_nonneg_of_ae hy)

 theorem halfspace_heightAverageLp_nonneg {m : ℕ} (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p)
    (u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (HalfSpace.upper (m+1))))
    (hu : ∀ᵐ x ∂volume.restrict (HalfSpace.upper (m+1)),0 ≤ u x)
    {ε : ℝ} (hε : 0 < ε) :
    0 ≤ heightAverageLp m p hp ε hε u := by
  apply (Lp.coeFn_nonneg _).mp
  have hrep := heightAverageLp_eq_integral_of_ae_eq m p hp ε hε u
    (Filter.EventuallyEq.rfl : (u : EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[_] u)
  filter_upwards [hrep,halfspace_heightAverage_nonneg_of_ae hu hε] with y hy hz
  exact hz.trans_eq hy.symm

 theorem halfspace_traceLp_nonneg_of_ae {m : ℕ} (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (U : WkpSpaceOn (m+1) 1 (ENNReal.ofReal p) (HalfSpace.upper (m+1)))
    (hU : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),0 ≤ wkpBaseCoordinateCLM U x) :
    0 ≤ traceLp m p hp.le U := by
  let V := (SobolevSpace.VectorValued.Trace.HalfSpace.upperScalarEquiv m p).symm U
  let ε := fun i : ℕ => 1/((i : ℝ)+1)
  have hε (i : ℕ) : 0 < ε i := Nat.one_div_pos_of_nat
  have hlim := SobolevSpace.VectorValued.Trace.HalfSpace.tendsto_heightAverageLp_of_tendsto
    m p hp V ε hε tendsto_one_div_add_atTop_nhds_zero_nat
  have hbase : SobolevSpace.VectorValued.coordinateCLM (baseIndex (m+1) 1) V=
      wkpBaseCoordinateCLM U := rfl
  rw [hbase,SobolevSpace.VectorValued.Trace.HalfSpace.traceLp_upperScalarEquiv_symm hp.le U] at hlim
  have hclosed : IsClosed (Ici (0 : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin m))))):=isClosed_Ici
  exact hclosed.mem_of_tendsto hlim (Eventually.of_forall fun i =>
    halfspace_heightAverageLp_nonneg p hp.le (wkpBaseCoordinateCLM U) hU (hε i))

 theorem halfspace_traceLp_nonneg_ae {m : ℕ} (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (U : WkpSpaceOn (m+1) 1 (ENNReal.ofReal p) (HalfSpace.upper (m+1)))
    (hU : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),0 ≤ wkpBaseCoordinateCLM U x) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin m),0 ≤ traceLp m p hp.le U y :=
  (Lp.coeFn_nonneg _).mpr (halfspace_traceLp_nonneg_of_ae p hp U hU)

end WeightedCalderon.Extension
