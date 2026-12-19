module

public import SingularH10Minimum
public import SingularWeightedMinimum
public import HilbertGradientControl
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Actual H1-zero-trace reconstruction from the singular energy completion

For 1<p<2 the literal critical-set constraint and the fixed-background
upper gradient bound give a quantitative unweighted H1 estimate. We first
prove that estimate on actual finite-energy zero-trace Sobolev graphs, then
extend their genuine H1 representatives to the actual weighted-gradient
closure. The background bound is displayed; global nonlinear C1 regularity
is not asserted here. No reconstruction or source-solution conclusion is
supplied as a structure field.

Attribution: the actual H1 upgrade uses the project's proved truncation,
Poincare and trace chain. Extension to the completion reuses Mathlib's
`LinearMap.extendOfNorm` (Moritz Doll and Zhouhang Zhou, Apache-2.0), in the
pinned Lean 4.35.0/mathlib environment. New bridge: Codex AI agent
Codex AI. Source: local-source-kernels and the singular form
space in weighted_p_calderon.tex.
-/

@[expose] public section

set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.SingularSource

open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology
open SobolevSpace.GraphSpace

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

variable (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
  (c N : ℝ) (hc : 0 < c) (hN : 0 < N)
  (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
  (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
  (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
  (hγlo : ∀ᵐ x ∂domainMeasure D.carrier, c ≤ γ x)
  (haBound : ∀ᵐ x ∂domainMeasure D.carrier, ‖a x‖ ≤ N)

local notation "hγnonneg" => hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)
local notation "Z" => SingularCompletion.zeroFormSubmodule hp γ a hγm ham hγnonneg
local notation "T" => SingularCompletion.zeroWeightedGradient hp γ a hγm ham hγnonneg
local notation "M" => SingularCompletion.weightedGradientClosure hp γ a hγm ham hγnonneg
local notation "H10" => H¹₀((D.carrier : Set (Space (m + 1))))

include hp2 N hN haBound in
 theorem exists_zeroForm_H10 (V : Z) :
    ∃ U : H10,
      (wkpCoordinateCLM (baseIndex (m + 1) 1) U.val : Space (m + 1) → ℝ)
        =ᵐ[domainMeasure D.carrier] graphValue (Ω := D.carrier) (p := p) V.val ∧
      (wkpGradientCLM U.val : Space (m + 1) → Space (m + 1))
        =ᵐ[domainMeasure D.carrier] graphGradient (Ω := D.carrier) (p := p) V.val := by
  have h0 : SingularRecovery.IsAdmissible γ a
      (0 : Lp (Space (m + 1)) (ENNReal.ofReal p) (domainMeasure D.carrier))
      (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1)))) :=
    (SingularCompletion.zeroFormSubmodule hp γ a hγm ham hγnonneg).zero_mem
  obtain ⟨hu, hz⟩ := singular_admissible_memW12_hasZeroTrace D hp hp2 c N hc hN γ a
    hγm ham hγlo haBound 0 h0 V.val V.property
  exact exists_H10_of_memW12_hasZeroTrace D hu hz

 def zeroH10Lift (V : Z) : H10 :=
  Classical.choose (exists_zeroForm_H10 D hp hp2 c N hc hN γ a hγm ham hγlo haBound V)

 theorem zeroH10Lift_spec (V : Z) :
    (wkpCoordinateCLM (baseIndex (m + 1) 1)
      (zeroH10Lift D hp hp2 c N hc hN γ a hγm ham hγlo haBound V).val : Space (m + 1) → ℝ)
        =ᵐ[domainMeasure D.carrier] graphValue (Ω := D.carrier) (p := p) V.val ∧
    (wkpGradientCLM
      (zeroH10Lift D hp hp2 c N hc hN γ a hγm ham hγlo haBound V).val : Space (m + 1) → Space (m + 1))
        =ᵐ[domainMeasure D.carrier] graphGradient (Ω := D.carrier) (p := p) V.val :=
  Classical.choose_spec (exists_zeroForm_H10 D hp hp2 c N hc hN γ a hγm ham hγlo haBound V)

 def zeroH10Linear : Z →ₗ[ℝ] H10 where
  toFun := zeroH10Lift D hp hp2 c N hc hN γ a hγm ham hγlo haBound
  map_add' U V := by
    apply Subtype.ext
    apply wkpBaseCoordinateCLM_injective D.carrier.isOpen
    change wkpCoordinateCLM (baseIndex (m + 1) 1)
        (zeroH10Lift D hp hp2 c N hc hN γ a hγm ham hγlo haBound (U + V)).val =
      wkpCoordinateCLM (baseIndex (m + 1) 1)
        ((zeroH10Lift D hp hp2 c N hc hN γ a hγm ham hγlo haBound U).val +
          (zeroH10Lift D hp hp2 c N hc hN γ a hγm ham hγlo haBound V).val)
    rw [map_add]
    apply Lp.ext
    have hsum := (zeroH10Lift_spec D hp hp2 c N hc hN γ a hγm ham hγlo haBound (U + V)).1
    have hU := (zeroH10Lift_spec D hp hp2 c N hc hN γ a hγm ham hγlo haBound U).1
    have hV := (zeroH10Lift_spec D hp hp2 c N hc hN γ a hγm ham hγlo haBound V).1
    have hvadd := Lp.coeFn_add (W1p0.fnL U.val) (W1p0.fnL V.val)
    filter_upwards [hsum, hU, hV, hvadd,
      Lp.coeFn_add (wkpCoordinateCLM (baseIndex (m + 1) 1)
        (zeroH10Lift D hp hp2 c N hc hN γ a hγm ham hγlo haBound U).val)
        (wkpCoordinateCLM (baseIndex (m + 1) 1)
          (zeroH10Lift D hp hp2 c N hc hN γ a hγm ham hγlo haBound V).val)]
      with x hs hu hv hi ho
    simpa only [graphValue, Submodule.coe_add, map_add, Pi.add_apply] using
      hs.trans (hi.trans ((congrArg₂ (· + ·) hu hv).symm.trans ho.symm))
  map_smul' s V := by
    apply Subtype.ext
    apply wkpBaseCoordinateCLM_injective D.carrier.isOpen
    change wkpCoordinateCLM (baseIndex (m + 1) 1)
        (zeroH10Lift D hp hp2 c N hc hN γ a hγm ham hγlo haBound (s • V)).val =
      wkpCoordinateCLM (baseIndex (m + 1) 1)
        (s • (zeroH10Lift D hp hp2 c N hc hN γ a hγm ham hγlo haBound V).val)
    rw [map_smul]
    apply Lp.ext
    have hs := (zeroH10Lift_spec D hp hp2 c N hc hN γ a hγm ham hγlo haBound (s • V)).1
    have hv := (zeroH10Lift_spec D hp hp2 c N hc hN γ a hγm ham hγlo haBound V).1
    filter_upwards [hs, hv, Lp.coeFn_smul s (W1p0.fnL V.val),
      Lp.coeFn_smul s (wkpCoordinateCLM (baseIndex (m + 1) 1)
        (zeroH10Lift D hp hp2 c N hc hN γ a hγm ham hγlo haBound V).val)] with x hsx hvx hi ho
    simpa only [graphValue, Submodule.coe_smul, map_smul, Pi.smul_apply, RingHom.id_apply] using
      hsx.trans (hi.trans ((congrArg (s • ·) hvx).symm.trans ho.symm))

 theorem exists_zeroH10Linear_norm_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ V : Z,
      ‖zeroH10Linear D hp hp2 c N hc hN γ a hγm ham hγlo haBound V‖ ≤ K * ‖T V‖ := by
  obtain ⟨C, hC, hP⟩ := exists_H10_norm_le_gradient D
  let s := Real.sqrt (singularL2Constant p c N)
  have hs : 0 < s := Real.sqrt_pos.mpr (singularL2Constant_pos p c N hp hc hN)
  refine ⟨C * s⁻¹, mul_pos hC (inv_pos.mpr hs), ?_⟩
  intro V
  let U := zeroH10Linear D hp hp2 c N hc hN γ a hγm ham hγlo haBound V
  have hgrad := (zeroH10Lift_spec D hp hp2 c N hc hN γ a hγm ham hγlo haBound V).2
  have hcrit : ∀ᵐ x ∂domainMeasure D.carrier,
      a x = 0 → graphGradient (Ω := D.carrier) (p := p) V.val x = 0 := by
    simpa only [SingularRecovery.IsAdmissible, zero_add, graphGradient, domainMeasure] using V.property.1
  have hnorm : ‖wkpGradientCLM U.val‖ ≤ ‖s⁻¹ • T V‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hgrad, hcrit, hγlo, haBound,
      SingularCompletion.coeFn_zeroWeightedGradient hp γ a hγm ham hγnonneg V,
      Lp.coeFn_smul s⁻¹ (T V)] with x hg hc0 hγx hax hTx hscale
    have hb := quadratic_ge_singularL2Constant p c N (γ x) hp hp2 hc hN hγx
      (a x) (graphGradient (Ω := D.carrier) (p := p) V.val x) hax hc0
    rw [← tensorSqrt_norm_sq p (γ x) hp (lt_of_lt_of_le hc hγx).le] at hb
    have hsq : s ^ 2 = singularL2Constant p c N := Real.sq_sqrt (singularL2Constant_pos p c N hp hc hN).le
    have hh : s * ‖graphGradient (Ω := D.carrier) (p := p) V.val x‖ ≤ ‖T V x‖ := by
      apply (sq_le_sq₀ (mul_nonneg hs.le (norm_nonneg _)) (norm_nonneg _)).mp
      rw [mul_pow, hsq, hTx]
      exact hb
    have hh' : ‖graphGradient (Ω := D.carrier) (p := p) V.val x‖ ≤ s⁻¹ * ‖T V x‖ :=
      (le_inv_mul_iff₀ hs).mpr hh
    change ‖wkpGradientCLM U.val x‖ ≤ ‖(s⁻¹ • T V) x‖
    rw [hscale, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le)]
    exact (congrArg norm hg).le.trans hh'
  have hnorm' : ‖wkpGradientCLM U.val‖ ≤ s⁻¹ * ‖T V‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le)] using hnorm
  exact (hP U).trans ((mul_le_mul_of_nonneg_left hnorm' hC.le).trans_eq (by ring))

 def gradientEmbedding : Z →ₗ[ℝ] (M).toSubmodule :=
  (T).codRestrict (M).toSubmodule (SingularCompletion.weightedGradient_mem_closure hp γ a hγm ham hγnonneg)

 theorem gradientEmbedding_denseRange :
    DenseRange (gradientEmbedding D hp c hc γ a hγm ham hγlo) := by
  let g := T
  have hd : DenseRange (Set.inclusion (show Set.range g ⊆ closure (Set.range g) from subset_closure)) :=
    (denseRange_inclusion_iff subset_closure).mpr subset_rfl
  have hs : Function.Surjective (fun V : Z => (⟨g V, ⟨V, rfl⟩⟩ : Set.range g)) := by
    rintro ⟨y, V, rfl⟩
    exact ⟨V, rfl⟩
  exact hd.comp hs.denseRange (by fun_prop)

 def h10Representative : (M).toSubmodule →L[ℝ] H10 :=
  (zeroH10Linear D hp hp2 c N hc hN γ a hγm ham hγlo haBound).extendOfNorm
    (gradientEmbedding D hp c hc γ a hγm ham hγlo)

 theorem h10Representative_on_generator (V : Z) :
    h10Representative D hp hp2 c N hc hN γ a hγm ham hγlo haBound
      (gradientEmbedding D hp c hc γ a hγm ham hγlo V) =
        zeroH10Linear D hp hp2 c N hc hN γ a hγm ham hγlo haBound V := by
  obtain ⟨K, _, hK⟩ := exists_zeroH10Linear_norm_bound D hp hp2 c N hc hN γ a hγm ham hγlo haBound
  exact LinearMap.extendOfNorm_eq (gradientEmbedding_denseRange D hp c hc γ a hγm ham hγlo)
    ⟨K, hK⟩ V

 theorem exists_h10Representative_norm_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ z : (M).toSubmodule,
      ‖h10Representative D hp hp2 c N hc hN γ a hγm ham hγlo haBound z‖ ≤ K * ‖z‖ := by
  obtain ⟨K, hK, hb⟩ := exists_zeroH10Linear_norm_bound D hp hp2 c N hc hN γ a hγm ham hγlo haBound
  exact ⟨K, hK, LinearMap.norm_extendOfNorm_apply_le
    (gradientEmbedding_denseRange D hp c hc γ a hγm ham hγlo) K hb⟩

end WeightedCalderon.SingularSource

end
