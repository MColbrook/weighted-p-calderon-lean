module
public import HalfspaceTraceOrder
public import LpAEBoundLimit

/-! True height-growth bounds give actual completed-trace bounds.
Finite strip averages satisfy the real D+C*epsilon bound; the genuine
Sobolev height-average limit and an actual AE-convergent Lp subsequence
then give |trace U|<=D. No boundary value, continuous state, finite ambient
volume or uncountable AE intersection is assumed. The bulk height bound
is a displayed input, to be constructed by true weak barriers separately.
Reuse: PDEAtlas Team Apache-2.0 actual height-average/trace limit,
immutable 5667695a5658fd715b2b0066e961f33fe056b258, and Mathlib integration.
New assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

 theorem tendsto_halfspace_heightAverageLp_traceLp {m : ℕ} (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (U : WkpSpaceOn (m+1) 1 (ENNReal.ofReal p) (HalfSpace.upper (m+1)))
    (ε : ℕ → ℝ) (hε : ∀ i,0 < ε i) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun i => heightAverageLp m p hp.le (ε i) (hε i) (wkpBaseCoordinateCLM U))
      atTop (𝓝 (traceLp m p hp.le U)) := by
  let V := (SobolevSpace.VectorValued.Trace.HalfSpace.upperScalarEquiv m p).symm U
  have hlim := SobolevSpace.VectorValued.Trace.HalfSpace.tendsto_heightAverageLp_of_tendsto
    m p hp V ε hε hε0
  have hbase : SobolevSpace.VectorValued.coordinateCLM (baseIndex (m+1) 1) V=
      wkpBaseCoordinateCLM U := rfl
  rw [hbase,SobolevSpace.VectorValued.Trace.HalfSpace.traceLp_upperScalarEquiv_symm hp.le U] at hlim
  exact hlim

 theorem halfspace_heightAverage_abs_le_of_height_bound {m : ℕ} (p : ℝ) (hp : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin (m+1)) → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict (HalfSpace.upper (m+1))))
    {C D : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ x ∂volume.restrict (HalfSpace.upper (m+1)),|u x|≤D+C*x (Fin.last m))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin m),|heightAverage ε u y|≤D+C*ε := by
  have hprod := measurePreserving_joinTangentialNormal_upper.quasiMeasurePreserving.ae hbound
  have hsmall : (volume : Measure (EuclideanSpace ℝ (Fin m))).prod (volume.restrict (Ioc 0 ε)) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin m))).prod positiveNormalMeasure :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (fun _ => And.left) le_rfl)
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_mono hsmall hprod),ae_integrable_height p hp ε hu] with y hy hi
  have hb : ∀ᵐ t ∂volume.restrict (Ioc 0 ε),|u (joinTangentialNormal (y,t))|≤D+C*ε := by
    filter_upwards [hy,ae_restrict_mem measurableSet_Ioc] with t ht htin
    have ht' : |u (joinTangentialNormal (y,t))|≤D+C*t := by
      simpa only [joinTangentialNormal_last] using ht
    have hm : C*t ≤ C*ε := mul_le_mul_of_nonneg_left htin.2 hC
    linarith
  have hnorm : |∫ t in Ioc 0 ε,u (joinTangentialNormal (y,t))|≤
      ∫ t in Ioc 0 ε,|u (joinTangentialNormal (y,t))| := by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := volume.restrict (Ioc 0 ε))
        (fun t : ℝ => u (joinTangentialNormal (y,t))))
  calc
    |heightAverage ε u y|=ε⁻¹*|∫ t in Ioc 0 ε,u (joinTangentialNormal (y,t))| := by
      simp only [heightAverage,smul_eq_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr hε.le)]
    _ ≤ ε⁻¹*(∫ t in Ioc 0 ε,|u (joinTangentialNormal (y,t))|) :=
      mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hε.le)
    _ ≤ ε⁻¹*(∫ _t in Ioc 0 ε,D+C*ε) :=
      mul_le_mul_of_nonneg_left (integral_mono_ae hi.norm (integrable_const _) hb) (inv_nonneg.mpr hε.le)
    _ = D+C*ε := by
      rw [integral_const]
      simp only [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
        ENNReal.toReal_ofReal hε.le,smul_eq_mul]
      field_simp

 theorem halfspace_traceLp_abs_le_of_height_bound {m : ℕ} (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (U : WkpSpaceOn (m+1) 1 (ENNReal.ofReal p) (HalfSpace.upper (m+1)))
    {C D : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      |wkpBaseCoordinateCLM U x|≤D+C*x (Fin.last m)) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin m),|traceLp m p hp.le U y|≤D := by
  let ε := fun i : ℕ => 1/((i : ℝ)+1)
  have hε (i : ℕ) : 0 < ε i := Nat.one_div_pos_of_nat
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply lp_ae_abs_le_of_tendsto_varying_bounds
    (tendsto_halfspace_heightAverageLp_traceLp p hp U ε hε hε0)
    (show Tendsto (fun i => D+C*ε i) atTop (𝓝 D) from by
      simpa only [mul_zero,add_zero] using tendsto_const_nhds.add (hε0.const_mul C))
  intro i
  have hrep := heightAverageLp_eq_integral_of_ae_eq m p hp.le (ε i) (hε i) (wkpBaseCoordinateCLM U)
    (Filter.EventuallyEq.rfl : (wkpBaseCoordinateCLM U : EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[_] _)
  have hb := halfspace_heightAverage_abs_le_of_height_bound p hp.le (Lp.memLp (wkpBaseCoordinateCLM U)) hC hbound (hε i)
  filter_upwards [hrep,hb] with y hy hz
  rw [hy]
  exact hz

end WeightedCalderon.Extension
