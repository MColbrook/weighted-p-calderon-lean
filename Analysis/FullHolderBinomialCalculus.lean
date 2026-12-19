module
public import FullHolderScalarEvaluation
/-! Genuine analytic binomial calculus on the full big Holder algebra.
Mathlib's binomial series (V. Nesterov / A. Yang, Apache 2) is reused.
Pointwise equality is proved through bounded evaluation and actual convergent
sums; no Nemytskii differentiability certificate is supplied. New: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
universe u
variable (X : Type u) [MetricSpace X] [Nonempty X]

def holderBinomialPower (a b : ℝ) : HolderScalar X a → HolderScalar X a :=
  (binomialSeries (HolderScalar X a) b).sum

theorem holder_binomial_radius_ge_one (a b : ℝ) :
    1≤(binomialSeries (HolderScalar X a) b).radius := by
  have he : (binomialSeries (HolderScalar X a) b).radius=
      (binomialSeries ℝ b).radius := by
    simp only [binomialSeries,FormalMultilinearSeries.radius,
      FormalMultilinearSeries.ofScalars_norm]
  rw [he]
  exact binomialSeries_radius_ge_one

theorem holderBinomialPower_analyticAt (a b : ℝ) (v : HolderScalar X a)
    (hv : ‖v‖<1) : AnalyticAt ℝ (holderBinomialPower X a b) v := by
  let p := binomialSeries (HolderScalar X a) b
  have hp : 0<p.radius := lt_of_lt_of_le zero_lt_one
    (holder_binomial_radius_ge_one X a b)
  have hv1 : v∈Metric.eball (0 : HolderScalar X a) (1 : ENNReal) := by
    rw [←ENNReal.ofReal_one,Metric.eball_ofReal]
    simpa using! hv
  have hvr : v∈Metric.eball (0 : HolderScalar X a) p.radius :=
    (Metric.mem_eball.mp hv1).trans_le (holder_binomial_radius_ge_one X a b)
  exact (p.hasFPowerSeriesOnBall hp).analyticAt_of_mem hvr

theorem holderBinomialPower_contDiffAt (a b : ℝ) (v : HolderScalar X a)
    (hv : ‖v‖<1) : ContDiffAt ℝ ⊤ (holderBinomialPower X a b) v :=
  (holderBinomialPower_analyticAt X a b v hv).contDiffAt

theorem holderBinomialPower_value (a b : ℝ) (v : HolderScalar X a)
    (hv : ‖v‖<1) (x : X) :
    holderScalarValue X (holderBinomialPower X a b v) x=
      (1+holderScalarValue X v x)^b := by
  let p := binomialSeries (HolderScalar X a) b
  have hv1 : v∈Metric.eball (0 : HolderScalar X a) (1 : ENNReal) := by
    rw [←ENNReal.ofReal_one,Metric.eball_ofReal]
    simpa using! hv
  have hvr : v∈Metric.eball (0 : HolderScalar X a) p.radius :=
    (Metric.mem_eball.mp hv1).trans_le (holder_binomial_radius_ge_one X a b)
  have hs := (holderScalarEvalCLM X a x).hasSum (p.hasSum hvr)
  have hs' : HasSum (fun n : ℕ => Ring.choose b n*
      (holderScalarValue X v x)^n)
      (holderScalarValue X (holderBinomialPower X a b v) x) := by
    convert hs using 1
    · ext n
      simp only [p,binomialSeries,FormalMultilinearSeries.ofScalars_apply_eq,
        holderScalarEvalCLM_apply]
      change holderScalarValue X (Ring.choose b n • v^n) x=_
      change (holderScalarEvalAlgHom X a x) (Ring.choose b n • v^n)=_
      rw [map_smul,map_pow]
      rfl
    · rfl
  have hval : ‖holderScalarValue X v x‖<1 :=
    (holderScalar_value_bound X v x).trans_lt hv
  have hvReal : holderScalarValue X v x∈Metric.eball (0 : ℝ) (1 : ENNReal) := by
    rw [←ENNReal.ofReal_one,Metric.eball_ofReal]
    simpa using! hval
  have hscalar := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := b)).hasSum hvReal
  have hscalar' : HasSum (fun n : ℕ => Ring.choose b n*
      (holderScalarValue X v x)^n) ((1+holderScalarValue X v x)^b) := by
    simpa [binomialSeries,FormalMultilinearSeries.ofScalars_apply_eq,mul_comm] using! hscalar
  exact hs'.unique hscalar'

end WeightedCalderon.HolderBanach
end
