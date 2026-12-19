module
public import HalfspaceTraceBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! True halfspace traces of continuous representatives.
The fundamental theorem of calculus gives the pointwise height-average
limit of every genuinely continuous ambient representative. The actual
Sobolev height-average limit has a genuine AE-convergent Lp subsequence.
Uniqueness of the pointwise limits identifies the actual completed trace.
No boundary-slice limit, trace identity, compact support, finite ambient
volume or derivative continuity is assumed. The continuous representative
is an explicit input; later composition proofs apply it only to the smooth
approximation core, not to an unknown original gradient.
Reuse: PDEAtlas Team Apache-2.0 actual height-average trace completion at
5667695a5658fd715b2b0066e961f33fe056b258, and Mathlib FTC/Lp subsequences.
New proof assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

 theorem tendsto_heightAverage_of_continuous {m : ℕ}
    {f : EuclideanSpace ℝ (Fin (m+1)) → ℝ} (hf : Continuous f)
    (y : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun ε : ℝ => heightAverage ε f y) (𝓝[>] (0 : ℝ))
      (𝓝 (f (joinTangentialNormal (y,0)))) := by
  have hc : Continuous (normalSlice f y) :=
    (normalSlice_product_continuous hf).comp (continuous_const.prodMk continuous_id)
  have hd := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := (0 : ℝ))
    (hc.intervalIntegrable 0 0) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have ht := hd.tendsto_slope_zero_right
  have he : (fun ε : ℝ => heightAverage ε f y) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ => ε⁻¹ • ((∫ t in (0 : ℝ)..(0+ε),normalSlice f y t)-
        ∫ t in (0 : ℝ)..0,normalSlice f y t)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [zero_add,intervalIntegral.integral_same,sub_zero]
    rw [intervalIntegral.integral_of_le hε.le]
    rfl
  exact ht.congr' he.symm

 theorem halfspace_traceLp_eq_continuous_representative {m : ℕ} (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (U : WkpSpaceOn (m+1) 1 (ENNReal.ofReal p) (HalfSpace.upper (m+1)))
    {f : EuclideanSpace ℝ (Fin (m+1)) → ℝ} (hf : Continuous f)
    (hU : (wkpBaseCoordinateCLM U : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f) :
    (traceLp m p hp.le U : EuclideanSpace ℝ (Fin m) → ℝ)
      =ᵐ[volume] fun y => f (joinTangentialNormal (y,0)) := by
  let ε := fun i : ℕ => 1/((i : ℝ)+1)
  have hε (i : ℕ) : 0 < ε i := Nat.one_div_pos_of_nat
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hεgt : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε0,Eventually.of_forall hε⟩
  have hl := tendsto_halfspace_heightAverageLp_traceLp p hp U ε hε hε0
  obtain ⟨φ,hφ,hpoint⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  have hrep (i : ℕ) := heightAverageLp_eq_integral_of_ae_eq m p hp.le (ε i) (hε i)
    (wkpBaseCoordinateCLM U) hU
  filter_upwards [hpoint,ae_all_iff.mpr hrep] with y hy hz
  have he : (fun i => heightAverageLp m p hp.le (ε (φ i)) (hε (φ i))
      (wkpBaseCoordinateCLM U) y) = fun i => heightAverage (ε (φ i)) f y :=
    funext fun i => hz (φ i)
  rw [he] at hy
  exact tendsto_nhds_unique hy (((tendsto_heightAverage_of_continuous hf y).comp hεgt).comp hφ.tendsto_atTop)

end WeightedCalderon.Extension
