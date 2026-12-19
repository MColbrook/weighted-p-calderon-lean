module

public import CrossExponentTrace
public import BoundedTruncation
public import PDE.Spaces.Sobolev.Boundary.ZeroTrace.Composition.Smooth
public import PDE.Spaces.Sobolev.Inequalities.Poincare.BoundedDomain
public import PDEAtlasRepresentatives
public import Mathlib

/-!
# Actual higher-integrability and zero-trace compatibility

The exponent compatibility is proved for the actual Sobolev representatives,
not assumed as a property of an abstract trace. Bounded smooth truncations
use the actual zero-boundary weak chain rule of PDEAtlas, with its derivative,
zero value, smoothness and Lipschitz hypotheses supplied explicitly.

Reused foundations: PDEAtlas Team, Apache-2.0, immutable commit
5667695a5658fd715b2b0066e961f33fe056b258, rechecked in Lean 4.35.0;
Mathlib's actual Lp lower semicontinuity under almost-everywhere convergence.
Author of the new compatibility and upgrade arguments: Codex AI agent
Codex AI. This file is authored work, not an independent review.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Sobolev
open SobolevSpace.GraphSpace
open SobolevSpace.Trace.C1

variable {m : ℕ} {Ω : TopologicalSpace.Opens (Space (m + 1))}
    [SobolevSpace.Boundary.C1ExtensionAtlas (m + 1) (Ω : Set (Space (m + 1)))]
    [IsFiniteMeasure (volume.restrict (Ω : Set (Space (m + 1))))]
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]

/-- Exponent restriction preserves the actual function and every actual
weak derivative, so the two independently constructed graphs coincide. -/
theorem MemW1p.lowerExponent_toAtlasSobolev
    {u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hpq : ENNReal.ofReal p ≤ ENNReal.ofReal q)
    (hp : MemW1p Ω p u g) (hq : MemW1p Ω q u g) :
    lowerExponentOfFiniteMeasureCLM hpq hq.toAtlasSobolev = hp.toAtlasSobolev := by
  apply Subtype.ext
  apply PiLp.ext
  intro a
  apply Lp.ext
  filter_upwards [lowerExponentOfFiniteMeasure_apply_ae hpq hq.toAtlasSobolev a,
    hq.toAtlasSobolev_coordinate_ae a, hp.toAtlasSobolev_coordinate_ae a] with x hx hqx hpx
  exact hx.trans (hqx.trans hpx.symm)

/-- Once actual higher Sobolev integrability holds, genuine zero trace at
the lower exponent implies genuine zero trace at the higher exponent. -/
theorem hasZeroTrace_of_higher_integrability
    {u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hpq : ENNReal.ofReal p ≤ ENNReal.ofReal q)
    (hp : MemW1p Ω p u g) (hq : MemW1p Ω q u g)
    (hz : HasZeroTrace Ω p u g) : HasZeroTrace Ω q u g := by
  apply (hasZeroTrace_iff_atlasW0 hq).mpr
  apply CrossExponentTrace.mem_Wkp0_of_lowerExponent hpq hq.toAtlasSobolev
  rw [hp.lowerExponent_toAtlasSobolev hpq hq]
  exact (hasZeroTrace_iff_atlasW0 hp).mp hz

/-- The actual smooth bounded truncation inside the actual supported
Sobolev closure. All hypotheses of the reused weak chain rule are proved. -/
def boundedTruncation
    (U : Wkp0SpaceOn (m + 1) 1 (ENNReal.ofReal p) (Ω : Set (Space (m + 1))))
    (k : ℕ) : Wkp0SpaceOn (m + 1) 1 (ENNReal.ofReal p) (Ω : Set (Space (m + 1))) :=
  smoothCompositionWkp0 Ω.isOpen.measurableSet ENNReal.ofReal_ne_top
    (BoundedTruncation.contDiff_value k) (BoundedTruncation.continuous_slope k)
    (BoundedTruncation.hasDerivAt_value k) (BoundedTruncation.value_zero k)
    (BoundedTruncation.lipschitz_value k) (BoundedTruncation.abs_slope_le_one k) U

theorem boundedTruncation_value_ae
    (U : Wkp0SpaceOn (m + 1) 1 (ENNReal.ofReal p) (Ω : Set (Space (m + 1)))) (k : ℕ) :
    atlasValue (boundedTruncation U k).val =ᵐ[domainMeasure Ω]
      fun x ↦ BoundedTruncation.value k (atlasValue U.val x) := by
  exact smoothCompositionWkp0_base_ae Ω.isOpen.measurableSet ENNReal.ofReal_ne_top
    (BoundedTruncation.contDiff_value k) (BoundedTruncation.continuous_slope k)
    (BoundedTruncation.hasDerivAt_value k) (BoundedTruncation.value_zero k)
    (BoundedTruncation.lipschitz_value k) (BoundedTruncation.abs_slope_le_one k) U

theorem boundedTruncation_gradient_ae
    (U : Wkp0SpaceOn (m + 1) 1 (ENNReal.ofReal p) (Ω : Set (Space (m + 1)))) (k : ℕ) :
    atlasGradient (boundedTruncation U k).val =ᵐ[domainMeasure Ω]
      fun x ↦ BoundedTruncation.slope k (atlasValue U.val x) • atlasGradient U.val x := by
  have hr : ∀ᵐ x ∂domainMeasure Ω, ∀ i : Fin (m + 1),
      wkpCoordinateCLM (singleDerivIndex (m + 1) i) (boundedTruncation U k).val x =
        BoundedTruncation.slope k (atlasValue U.val x) *
          wkpCoordinateCLM (singleDerivIndex (m + 1) i) U.val x := by
    apply ae_all_iff.mpr
    intro i
    exact smoothCompositionWkp0_derivative_ae Ω.isOpen.measurableSet ENNReal.ofReal_ne_top
      (BoundedTruncation.contDiff_value k) (BoundedTruncation.continuous_slope k)
      (BoundedTruncation.hasDerivAt_value k) (BoundedTruncation.value_zero k)
      (BoundedTruncation.lipschitz_value k) (BoundedTruncation.abs_slope_le_one k) U i
  filter_upwards [hr, wkpGradientCLM_apply_ae (boundedTruncation U k).val,
    wkpGradientCLM_apply_ae U.val] with x hx htk hU
  ext i
  exact (htk i).trans ((hx i).trans (congrArg
    (fun z : ℝ ↦ BoundedTruncation.slope k (atlasValue U.val x) * z) (hU i).symm))

/-- Each bounded truncation has actual square-integrable values and
gradient whenever the original actual gradient is square integrable. -/
theorem boundedTruncation_memW12
    (U : Wkp0SpaceOn (m + 1) 1 (ENNReal.ofReal p) (Ω : Set (Space (m + 1))))
    (hg : MemLp (atlasGradient U.val) (ENNReal.ofReal (2 : ℝ)) (domainMeasure Ω)) (k : ℕ) :
    MemW1p Ω 2 (atlasValue (boundedTruncation U k).val)
      (atlasGradient (boundedTruncation U k).val) := by
  letI : IsFiniteMeasure (domainMeasure Ω) := by
    change IsFiniteMeasure (volume.restrict (Ω : Set (Space (m + 1))))
    infer_instance
  have ht := atlasSobolev_memW1p (boundedTruncation U k).val
  refine ⟨?_, ?_, ht.weakGradient⟩
  · apply MemLp.of_bound ht.value_memLp.aestronglyMeasurable
      (BoundedTruncation.radius k * (Real.pi / 2))
    filter_upwards [boundedTruncation_value_ae U k] with x hx
    rw [hx, Real.norm_eq_abs]
    exact BoundedTruncation.abs_value_le_bound k _
  · apply hg.of_le ht.gradient_memLp.aestronglyMeasurable
    filter_upwards [boundedTruncation_gradient_ae U k] with x hx
    rw [hx, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (BoundedTruncation.abs_slope_le_one k _)

/-- A single actual bounded-domain Poincare constant bounds the L² value
by any actual L² vector field dominating the actual weak gradient. -/
theorem exists_poincare_two_value_bound (hΩb : Bornology.IsBounded (Ω : Set (Space (m + 1)))) :
    ∃ C : ℝ≥0, ∀ {u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
      (hu : MemW1p Ω 2 u g) (hz : HasZeroTrace Ω 2 u g)
      (G : Lp (Space (m + 1)) 2 (domainMeasure Ω)),
      (∀ᵐ x ∂domainMeasure Ω, ‖g x‖ ≤ ‖G x‖) →
      eLpNorm u 2 (domainMeasure Ω) ≤ ENNReal.ofReal ((C : ℝ) * (m + 1) * ‖G‖) := by
  obtain ⟨C, hC⟩ := SobolevSpace.GraphSpace.exists_poincare_H10
    (Nat.succ_pos m) hΩb
  refine ⟨C, ?_⟩
  intro u g hu hz G hG
  let V := domainW1pTwoEquivH1 hu.toAtlasSobolev
  have hVz : V ∈ (h10SubmoduleOn (n := m + 1) (Ω := (Ω : Set (Space (m + 1))))).toSubmodule :=
    (domainW1pTwoEquivH1_mem_H10_iff hu.toAtlasSobolev).mpr
      ((hasZeroTrace_iff_atlasW0 hu).mp hz)
  let H : H¹₀((Ω : Set (Space (m + 1)))) := ⟨V, hVz⟩
  have hP := hC H
  have hb : (wkpCoordinateCLM (baseIndex (m + 1) 1) V : Space (m + 1) → ℝ)
      =ᵐ[domainMeasure Ω] u := by
    rw [show (wkpCoordinateCLM (baseIndex (m + 1) 1) V : Space (m + 1) → ℝ) =
      (wkpCoordinateCLM (baseIndex (m + 1) 1) hu.toAtlasSobolev : Space (m + 1) → ℝ) from
      domainW1pTwoEquivH1_coordinate hu.toAtlasSobolev _]
    exact hu.toAtlasSobolev_value_ae
  have hderiv : ∀ i : Fin (m + 1),
      ‖wkpCoordinateCLM (singleDerivIndex (m + 1) i) V‖ ≤ ‖G‖ := by
    intro i
    apply Lp.norm_le_norm_of_ae_le
    have hd : (wkpCoordinateCLM (singleDerivIndex (m + 1) i) V : Space (m + 1) → ℝ)
        =ᵐ[domainMeasure Ω] fun x ↦ g x i := by
      rw [domainW1pTwoEquivH1_coordinate hu.toAtlasSobolev _]
      simpa only [wkpCoordinateCLM_apply, atlasRows, firstOrderRows_singleDerivIndex] using
        hu.toAtlasSobolev_coordinate_ae (singleDerivIndex (m + 1) i)
    filter_upwards [hd, hG] with x hx hgx
    rw [hx]
    exact (PiLp.norm_apply_le (g x) i).trans hgx
  have hsum : (∑ i : Fin (m + 1),
      ‖wkpCoordinateCLM (singleDerivIndex (m + 1) i) V‖) ≤ (m + 1) * ‖G‖ := by
    calc
      _ ≤ ∑ _i : Fin (m + 1), ‖G‖ := Finset.sum_le_sum (fun i _ ↦ hderiv i)
      _ = _ := by simp
  have hreal : (eLpNorm u 2 (domainMeasure Ω)).toReal ≤ (C : ℝ) * (m + 1) * ‖G‖ := by
    have hbNorm : ‖wkpCoordinateCLM (baseIndex (m + 1) 1) V‖ =
        (eLpNorm u 2 (domainMeasure Ω)).toReal := by
      rw [Lp.norm_def]
      change (eLpNorm (wkpCoordinateCLM (baseIndex (m + 1) 1) V) 2
        (domainMeasure Ω)).toReal = _
      rw [eLpNorm_congr_ae hb]
    change ‖wkpCoordinateCLM (baseIndex (m + 1) 1) V‖ ≤
      (C : ℝ) * ∑ i : Fin (m + 1), ‖wkpCoordinateCLM (singleDerivIndex (m + 1) i) V‖ at hP
    rw [← hbNorm]
    exact hP.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsum C.coe_nonneg)
  have huFinite : eLpNorm u 2 (domainMeasure Ω) ≠ ∞ := by
    simpa only [ENNReal.ofReal_ofNat] using hu.value_memLp.ne
  rw [← ENNReal.ofReal_toReal huFinite]
  exact ENNReal.ofReal_le_ofReal hreal

end WeightedCalderon.WeakProblem

namespace WeightedCalderon.BoundedTruncation

open Filter MeasureTheory
open scoped ENNReal Topology

/-- Fatou's lemma passes a uniform actual L² bound for the bounded
truncations to the original measurable function. -/
theorem memLp_two_of_truncations_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (C : ℝ≥0∞) (hC : C < ∞)
    (hbound : ∀ k, eLpNorm (fun x ↦ value k (f x)) 2 μ ≤ C) :
    MemLp f 2 μ := by
  apply lt_of_le_of_lt ?_ hC
  apply Lp.eLpNorm_le_of_ae_tendsto (u := (atTop : Filter ℕ)) (Eventually.of_forall hbound)
    (fun k ↦ (contDiff_value k).continuous.comp_aestronglyMeasurable hf) hf
  exact Eventually.of_forall fun x ↦ tendsto_value (f x)

end WeightedCalderon.BoundedTruncation
