module

public import CappedAnnularFirstFieldSystem
public import NativePDEH2FirstFieldLimit
public import NativeFirstFieldGradientIdentity
public import BoundedL2Convergence

/-!
# Actual H2 limit of true capped equations on a noncritical annulus

The actual capped weighted equations and a genuine common annulus construct
all differentiated weak equations and their uniform coefficient and load
budgets. The actual almost-everywhere gradient limit gives strong L2 limits
of every first-field base by bounded convergence on the genuine finite ball.
The proved cutoff energy bound, reflexive graph closure and actual second
weak-derivative assembly then construct H2 for the original local H1 graph.
No first-field estimate, derivative equation, H2 limit or smoothness premise
is added. The next source specialization constructs the annular family at
an actual noncritical original point.
Author: Codex AI; reused pinned PDEAtlas and Mathlib
native differentiation, Lp convergence and weak compactness retain attribution.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem exists_native_H2_of_actual_capped_annular_gradient_limit {n : ℕ} [Fact (0 < n)]
    {Ω N : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (z : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r) (hBall : closedBall z r ⊆ Ω)
    (hN : IsOpen N) (hNball : N ⊆ ball z r)
    (p : ℝ) (hp : 1 < p) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (E0 c B : ℝ) (hE0 : 0 ≤ E0) (hc : 0 < c) (hB : 0 < B)
    (ε L : ℕ → ℝ) (hε : ∀ j,0 < ε j) (hε1 : ∀ j,ε j ≤ 1) (hL : ∀ j,1 ≤ L j)
    (U : ℕ → WkpSpaceOn n 1 2 Ω)
    (hweak : ∀ j,∀ T : Wkp0SpaceOn n 1 2 Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T)
        (domainMeasure n Ω) ∧
      (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T x
        ∂domainMeasure n Ω)=0)
    (henergy : ∀ j,(∫ x,nativeCappedRelativeSize p (ε j) (L j) (U j) x ∂domainMeasure n Ω) ≤ E0)
    (hAnnulus : ∀ j,∀ᵐ x ∂volume.restrict (ball z r),
      c ≤ ‖wkpGradientCLM (U j) x‖ ∧ ‖wkpGradientCLM (U j) x‖ ≤ B)
    (W0 : WkpSpaceOn n 1 2 (ball z r))
    (hLimit : ∀ᵐ x ∂domainMeasure n (ball z r),
      Tendsto (fun j => wkpGradientCLM (U j) x) atTop (𝓝 (wkpGradientCLM W0 x)))
    (η : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hη : tsupport η.toFun ⊆ ball z r) (hone : ∀ x ∈ N,η.toFun x=1) :
    ∃ V : WkpSpaceOn n 2 2 N,
      lowerOrderCLM (by omega : 1 ≤ 2) V=restrictCLM hN.measurableSet hNball W0 := by
  classical
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball z r) :=
    Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball z hr)
  letI : IsFiniteMeasure (domainMeasure n (ball z r)) := ⟨by
    simpa only [domainMeasure,Measure.restrict_apply_univ] using
      isBounded_ball.measure_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))⟩
  obtain ⟨α,Λ,M,hα,hΛ,hM,hSystem⟩ := exists_actual_capped_annular_first_field_system
    hΩ hΩb hΩne z r hr hBall p hp b hb hbc E0 c B hE0 hc hB
  choose W Q A F hW hQ hQB hEll hCoeff hForce hEquation using
    fun j => hSystem (ε j) (L j) (hε j) (hε1 j) (hL j) (U j) (hweak j) (henergy j) (hAnnulus j)
  let T (i : Fin n) (j : ℕ) := partialDerivCLM i (W j)
  have hRep (i : Fin n) (j : ℕ) :
      (wkpBaseCoordinateCLM (T i j) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n (ball z r)] fun x => wkpGradientCLM (U j) x i :=
    native_first_field_base_ae_ambient_gradient isOpen_ball.measurableSet
      (ball_subset_closedBall.trans hBall) (U j) (W j) (hW j) i
  have hBases (i : Fin n) (j : ℕ) : ∀ᵐ x ∂domainMeasure n (ball z r),
      ‖wkpBaseCoordinateCLM (T i j) x‖ ≤ B := by
    filter_upwards [hRep i j,hAnnulus j] with x hx hax
    rw [hx]
    exact (PiLp.norm_apply_le (wkpGradientCLM (U j) x) i).trans hax.2
  have hPoint (i : Fin n) : ∀ᵐ x ∂domainMeasure n (ball z r),
      Tendsto (fun j => wkpBaseCoordinateCLM (T i j) x) atTop
        (𝓝 (wkpCoordinateCLM (singleDerivIndex n i) W0 x)) := by
    have hAll : ∀ᵐ x ∂domainMeasure n (ball z r),∀ j,
        wkpBaseCoordinateCLM (T i j) x=wkpGradientCLM (U j) x i := ae_all_iff.mpr (hRep i)
    filter_upwards [hAll,hLimit,wkpGradientCLM_apply_ae W0] with x hx hlim hW0
    have heq : (fun j => wkpBaseCoordinateCLM (T i j) x)=
        (fun j => wkpGradientCLM (U j) x i) := funext hx
    rw [heq]
    have ht := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp hlim
    change Tendsto (fun j => wkpGradientCLM (U j) x i) atTop (𝓝 (wkpGradientCLM W0 x i)) at ht
    rw [hW0 i] at ht
    exact ht
  have hTarget (i : Fin n) : ∀ᵐ x ∂domainMeasure n (ball z r),
      ‖wkpCoordinateCLM (singleDerivIndex n i) W0 x‖ ≤ B := by
    have hAll := ae_all_iff.mpr (hBases i)
    filter_upwards [hPoint i,hAll] with x hx hBound
    exact le_of_tendsto hx.norm (Filter.Eventually.of_forall hBound)
  have hStrong (i : Fin n) : Tendsto (fun j => wkpBaseCoordinateCLM (T i j)) atTop
      (𝓝 (wkpCoordinateCLM (singleDerivIndex n i) W0)) :=
    WeightedCalderon.tendsto_L2_of_ae_tendsto_bounded
      (fun j => wkpBaseCoordinateCLM (T i j)) (wkpCoordinateCLM (singleDerivIndex n i) W0)
        B hB.le (hBases i) (hTarget i) (hPoint i)
  let m : ℝ := (measureUnivNNReal (domainMeasure n (ball z r)) : ℝ) ^ ((2 : ENNReal).toReal⁻¹)
  have hm : 0 ≤ m := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  have hForceNorm (i : Fin n) (j : ℕ) : ‖F j i‖ ≤ m*M :=
    Lp.norm_le_of_ae_bound hM (hForce j i)
  have hBaseNorm (i : Fin n) (j : ℕ) : ‖wkpBaseCoordinateCLM (T i j)‖ ≤ m*B :=
    Lp.norm_le_of_ae_bound hB.le (hBases i j)
  exact exists_native_H2_of_uniform_weak_first_field_equations
    hN hNball W0 T A (fun i j => F j i) α Λ (m*M) (m*B)
      hΛ (mul_nonneg hm hM) (mul_nonneg hm hB.le) hEll hCoeff hForceNorm hBaseNorm (fun i j => hEquation j i) hStrong η hη hone


end WeightedCalderon.CriticalRegularity
