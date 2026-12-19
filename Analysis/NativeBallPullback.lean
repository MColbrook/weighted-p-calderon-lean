module

public import NativeSuperlevelRestriction
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.Rescaling.Forcing
public import PDE.Spaces.Sobolev.Calculus.Pullback.FirstOrder.BoundedOperator

/-!
# Actual coefficient and superlevel-measure pullbacks on balls

An arbitrary native L-infinity coefficient is pulled back without an
ellipticity premise. Its actual representative and true norm contraction
are proved. The actual Sobolev scalar pullback transports genuine
positive-level coefficient matching. Finally its true superlevel measure
acquires the exact inverse a^n Jacobian, proved from the actual measure
pushforward. These are source-free native change-of-variable identities,
not certificates for a desired regularity result.
Author: Codex AI; reuse pinned PDEAtlas actual
bounded chart pullbacks and affine measure scaling (Apache 2.0).
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.MeanScaling
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

def nativeBallTopPullback {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    DerivLp n ∞ (ball z (a*r)) →L[ℝ] DerivLp n ∞ (ball (0 : EuclideanSpace ℝ (Fin n)) r) :=
  WeakChangeOfVariables.boundedPullbackCLM (p := ∞) (F := ℝ)
    (contDiff_scaledBallChart z ha r 1) (contDiff_scaledBallChart_symm z ha r 1) isBounded_ball

theorem nativeBallTopPullback_ae {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) {a : ℝ}
    (ha : 0 < a) (r : ℝ) (f : DerivLp n ∞ (ball z (a*r))) :
    (nativeBallTopPullback z ha r f : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (ball 0 r)] fun y => f (ballHomeomorph z ha y) :=
  WeakChangeOfVariables.boundedPullbackLp_apply_ae
    (contDiff_scaledBallChart z ha r 1) (contDiff_scaledBallChart_symm z ha r 1) isBounded_ball f

theorem nativeBallTopPullback_norm_le {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) {a : ℝ}
    (ha : 0 < a) (r : ℝ) (f : DerivLp n ∞ (ball z (a*r))) :
    ‖nativeBallTopPullback z ha r f‖ ≤ ‖f‖ := by
  have hP : ‖nativeBallTopPullback z ha r‖ ≤ 1 :=
    WeakChangeOfVariables.norm_boundedPullbackCLM_top_le
      (contDiff_scaledBallChart z ha r 1) (contDiff_scaledBallChart_symm z ha r 1) isBounded_ball
  exact ((nativeBallTopPullback z ha r).le_opNorm f).trans
    ((mul_le_mul_of_nonneg_right hP (norm_nonneg f)).trans_eq (one_mul _))

theorem native_scaledBall_positive_level_match {n : ℕ} [Fact (0 < n)]
    (z : EuclideanSpace ℝ (Fin n)) {a r : ℝ} (ha : 0 < a)
    [hPhys : SobolevSpace.Boundary.C1ExtensionAtlas n (ball z (a*r))]
    [hUnit : SobolevSpace.Boundary.C1ExtensionAtlas n (ball (0 : EuclideanSpace ℝ (Fin n)) r)]
    (A B : Fin n → Fin n → DerivLp n ∞ (ball z (a*r)))
    (u : WkpSpaceOn n 1 2 (ball z (a*r))) (k : ℝ)
    (hmatch : ∀ i j, ∀ᵐ x ∂domainMeasure n (ball z (a*r)),
      0 < wkpBaseCoordinateCLM (u-wkpConstant k) x → A i j x=B i j x)
    (P Q : Fin n → Fin n → DerivLp n ∞ (ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (v : WkpSpaceOn n 1 2 (ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (hP : ∀ i j, (P i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball 0 r)]
      fun y => A i j (ballHomeomorph z ha y))
    (hQ : ∀ i j, (Q i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball 0 r)]
      fun y => B i j (ballHomeomorph z ha y))
    (hv : (wkpBaseCoordinateCLM v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball 0 r)]
      fun y => wkpBaseCoordinateCLM u (ballHomeomorph z ha y)) :
    ∀ i j, ∀ᵐ y ∂domainMeasure n (ball 0 r),
      0 < wkpBaseCoordinateCLM (v-wkpConstant k) y → P i j y=Q i j y := by
  intro i j
  filter_upwards [hP i j,hQ i j,hv,native_shifted_base_ae v k,
    (ae_comp_ballHomeomorph_iff z ha r _).mpr (native_shifted_base_ae u k),
    (ae_comp_ballHomeomorph_iff z ha r _).mpr (hmatch i j)] with y hpy hqy hvy hsy hsx hm hpos
  have hposx : 0 < wkpBaseCoordinateCLM (u-wkpConstant k) (ballHomeomorph z ha y) := by
    rw [hsx,← hvy]
    rwa [hsy] at hpos
  exact hpy.trans ((hm hposx).trans hqy.symm)

theorem native_domain_superlevel_real_measure {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : MeasurableSet V)
    (u : WkpSpaceOn n 1 2 V) (k : ℝ) :
    (domainMeasure n V).real {x | k < wkpBaseCoordinateCLM u x} =
      volume.real (V ∩ {x | k < wkpBaseCoordinateCLM u x}) := by
  change ((volume.restrict V) _).toReal = _
  rw [Measure.restrict_apply' hV]
  rw [inter_comm]
  rfl

theorem native_scaledBall_superlevel_real_measure {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) {a : ℝ} (ha : 0 < a) (r : ℝ)
    (u : WkpSpaceOn n 1 2 (ball z (a*r)))
    (v : WkpSpaceOn n 1 2 (ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (hv : (wkpBaseCoordinateCLM v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball 0 r)]
      fun y => wkpBaseCoordinateCLM u (ballHomeomorph z ha y)) (k : ℝ) :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ {y | k < wkpBaseCoordinateCLM v y}) =
      (a^n)⁻¹*volume.real (ball z (a*r) ∩ {x | k < wkpBaseCoordinateCLM u x}) := by
  let E := {x | k < wkpBaseCoordinateCLM u x}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable
  have hset : {y | k < wkpBaseCoordinateCLM v y} =ᵐ[domainMeasure n (ball 0 r)]
      (ballHomeomorph z ha) ⁻¹' E := by
    filter_upwards [hv] with y hy
    simp only [mem_setOf_eq,mem_preimage,E,hy]
  have hm := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) => μ E)
    (map_ball_volume_mul z ha r)
  rw [Measure.map_apply (ballHomeomorph z ha).measurable hE,Measure.smul_apply,smul_eq_mul] at hm
  have hre := congrArg ENNReal.toReal ((measure_congr hset).trans hm)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg ha.le n))] at hre
  change (domainMeasure n (ball 0 r)).real {y | k < wkpBaseCoordinateCLM v y} =
    (a^n)⁻¹*(domainMeasure n (ball z (a*r))).real {x | k < wkpBaseCoordinateCLM u x} at hre
  rw [native_domain_superlevel_real_measure isOpen_ball.measurableSet v k,
    native_domain_superlevel_real_measure isOpen_ball.measurableSet u k] at hre
  exact hre


end WeightedCalderon.CriticalRegularity
