module

public import PDE.Elliptic.Regularity.Interior.DeGiorgi.Rescaling.Dirichlet
public import PDE.Spaces.Sobolev.Inequalities.Poincare.Mean.BallPullback
public import NativeEnergySobolev

/-! Genuine H10 ball pullback and radius-correct local Sobolev factors.
The actual zero-boundary pullback is constructed by the pinned density
proof. Its literal weak gradient has the exact Haar norm factor times R.
The fixed unit-ball Sobolev theorem then gives higher integrability on
every original ball, with exact positive native Jacobian norm factors.
The norm factors are the pinned actual measure scaling, not supplied
uniform budgets. Author: Codex AI. Reuse: PDEAtlas
Team Apache2.0 actual Dirichlet pullback/mean scaling and H10 Sobolev;
Mathlib measurable embeddings, native Lp and exact scalar algebra. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.MeanScaling
open scoped ENNReal InnerProductSpace Sobolev

set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem exists_ball_H10_pullback_scaling {n : ℕ}
    (P : EuclideanSpace ℝ (Fin n)) (R : ℝ) (hR : 0<R)
    (U : H¹₀(ball P R)) :
    ∃ V : H¹₀(ball (0 : EuclideanSpace ℝ (Fin n)) 1),
      (baseCoordCLM V : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n (ball 0 1)]
        (fun y ↦ baseCoordCLM U (ballHomeomorph P hR y)) ∧
      ‖wkpGradientCLM V.val‖=normFactor n R 2*(R*‖wkpGradientCLM U.val‖) := by
  have hdir : ∀ W : H¹₀(ball P R),
      ∃ V : H¹₀(ball (0 : EuclideanSpace ℝ (Fin n)) 1),
        (baseCoordCLM V : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n (ball 0 1)]
          (fun y ↦ baseCoordCLM W (ballHomeomorph P hR y)) ∧
        ∀ i : Fin n,(derivCoordCLM i V : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n (ball 0 1)]
          (fun y ↦ R*derivCoordCLM i W (ballHomeomorph P hR y)) := by
    convert! (exists_scaledBallDirichletPullback (n := n) P hR 1) using 1 <;> rw [mul_one]
  obtain ⟨V,hb,hd⟩ := hdir U
  have hg : (wkpGradientCLM V.val : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))=ᵐ[domainMeasure n (ball 0 1)]
      fun y ↦ R • wkpGradientCLM U.val (ballHomeomorph P hR y) := by
    have hu := (quasiMeasurePreserving_ballHomeomorph P hR).ae (wkpGradientCLM_apply_ae U.val)
    filter_upwards [wkpGradientCLM_apply_ae V.val,ae_all_iff.mpr hd,hu] with y hv hy hu
    apply PiLp.ext
    intro i
    have hi : wkpCoordinateCLM (singleDerivIndex n i) V.val y=
        R*wkpCoordinateCLM (singleDerivIndex n i) U.val (ballHomeomorph P hR y) := hy i
    simpa only [PiLp.smul_apply,smul_eq_mul] using
      (hv i).trans (hi.trans (congrArg (R*·) (hu i).symm))
  refine ⟨V,hb,?_⟩
  rw [Lp.norm_def,eLpNorm_congr_ae hg]
  change (eLpNorm (R • (fun y ↦ wkpGradientCLM U.val (ballHomeomorph P hR y)))
    (2 : ENNReal) (domainMeasure n (ball 0 1))).toReal=_
  rw [eLpNorm_const_smul,ENNReal.toReal_mul,toReal_enorm,Real.norm_of_nonneg hR.le,
    eLpNorm_comp_ballHomeomorph P hR 2,←Lp.norm_def]
  ring

 theorem exists_scaled_ball_H10_sobolev_factors {n : ℕ} [Fact (0 < n)]
    {q : ENNReal} (hq2 : 2≤q)
    (hq : q≤(if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal)) :
    ∃ C : ℝ,0<C ∧ ∀ (P : EuclideanSpace ℝ (Fin n)) (R : ℝ),0<R →
      ∀ U : H¹₀(ball P R),
      MemLp (baseCoordCLM U) q (domainMeasure n (ball P R)) ∧
      normFactor n R q*(eLpNorm (baseCoordCLM U) q (domainMeasure n (ball P R))).toReal≤
        C*normFactor n R 2*(R*‖wkpGradientCLM U.val‖) := by
  obtain ⟨C,hC,hSob⟩ := exists_uniform_eLpNorm_le_gradient_on_subdomains
    (isBounded_ball : Bornology.IsBounded (ball (0 : EuclideanSpace ℝ (Fin n)) 1))
    (Nat.cast_pos.mpr (Fact.out : 0 < n)) hq2 hq
  refine ⟨C,hC,?_⟩
  intro P R hR U
  obtain ⟨V,hbase,hgrad⟩ := exists_ball_H10_pullback_scaling P R hR U
  obtain ⟨hVq,hs⟩ := hSob (ball (0 : EuclideanSpace ℝ (Fin n)) 1) isOpen_ball Subset.rfl V
  have hreal : (eLpNorm (baseCoordCLM V) q (domainMeasure n (ball (0 : EuclideanSpace ℝ (Fin n)) 1))).toReal≤
      C*‖wkpGradientCLM V.val‖ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
    rw [ENNReal.toReal_ofReal (mul_nonneg hC.le (norm_nonneg _))] at h
    exact h
  have hnorm : (eLpNorm (baseCoordCLM V) q (domainMeasure n (ball (0 : EuclideanSpace ℝ (Fin n)) 1))).toReal=
      normFactor n R q*(eLpNorm (baseCoordCLM U) q (domainMeasure n (ball P R))).toReal := by
    rw [eLpNorm_congr_ae hbase]
    exact eLpNorm_comp_ballHomeomorph P hR q (baseCoordCLM U)
  have hmem : MemLp (baseCoordCLM U) q (domainMeasure n (ball P R)) := by
    have hpull : MemLp (fun y ↦ baseCoordCLM U (ballHomeomorph P hR y)) q
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
      have hVmem : MemLp (baseCoordCLM V) q (domainMeasure n (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := hVq
      exact (memLp_congr_ae hbase).mp hVmem
    have he : MeasurableEmbedding (ballHomeomorph P hR) :=
      (ballHomeomorph P hR).toMeasurableEquiv.measurableEmbedding
    have hmap : MemLp (baseCoordCLM U) q
        ((volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).map (ballHomeomorph P hR)) :=
      he.memLp_map_measure_iff.mpr hpull
    rw [map_ball_volume] at hmap
    have hc0 : ENNReal.ofReal ((R^n)⁻¹)≠0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hR n))).ne'
    have hback := hmap.smul_measure (ENNReal.inv_ne_top.mpr hc0)
    simpa only [smul_smul,ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top,one_smul] using hback
  refine ⟨hmem,?_⟩
  rw [hnorm,hgrad] at hreal
  exact hreal.trans_eq (by ring)

end WeightedCalderon.CriticalRegularity
