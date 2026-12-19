module

public import CappedLevelEllipticity
public import CappedExponentialCoefficient
public import PDE.Analysis.MeasureTheory.Lp.EssentialSupremum

/-!
# Actual uniformly elliptic coefficient classes on capped gradient levels

The literal capped Jacobian is kept on the fixed annulus delta<=|q|<=N
and replaced by a positive constant diagonal matrix outside it. Actual
measurability constructs genuine native L-infinity entries and actual
uniform ellipticity. One positive lower constant and finite norm cap are
chosen before every epsilon in (0,1] and L>=1. No coefficient or
ellipticity certificate is assumed. The clipped field is not asserted to
be the full differentiated PDE coefficient outside that annulus.
Reuse: Mathlib native Lp construction, pinned PDEAtlas Jacobian identities.
Author of the new level construction: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

def cappedLevelMatrixEntry {n : ℕ} (p ε L δ N α : ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℝ :=
  if δ ≤ ‖a‖ ∧ ‖a‖ ≤ N then jacobianMatrix (cappedRegularizedFlux p 1 ε L) a i j
  else if i=j then α else 0

theorem exists_uniform_capped_level_coefficients {n : ℕ}
    (p δ N : ℝ) (hp : 1 < p) (hδ : 0 < δ) (hN : δ ≤ N) :
    ∃ α Λ : ℝ, 0 < α ∧ 0 ≤ Λ ∧
      ∀ ε L : ℝ, 0 < ε → ε ≤ 1 → 1 ≤ L →
      ∀ {V : Set (EuclideanSpace ℝ (Fin n))}
        (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        AEStronglyMeasurable g (domainMeasure n V) →
        ∃ B : Fin n → Fin n → DerivLp n ∞ V,
          (∀ i j, (B i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
            fun x => cappedLevelMatrixEntry p ε L δ N α (g x) i j) ∧
          (∀ i j, ‖B i j‖ ≤ Λ) ∧ AEUniformlyElliptic B α := by
  classical
  obtain ⟨α,Λ,hα,hΛ,hlevel⟩ := exists_uniform_capped_tensor_bounds_on_level
    (E := EuclideanSpace ℝ (Fin n)) p δ N hp hδ hN
  let C := max α Λ
  have hC : 0 ≤ C := hα.le.trans (le_max_left _ _)
  refine ⟨α,C,hα,hC,?_⟩
  intro ε L hε hε1 hL V g hg
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hA : ContDiff ℝ 1 (cappedRegularizedFlux p 1 ε L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    (cappedRegularizedFlux_contDiff p 1 ε L hε hLp).of_le (by simp)
  have hdiff a := hA.differentiable_one a
  have hcontinuous (i j : Fin n) : Continuous (fun a : EuclideanSpace ℝ (Fin n) =>
      jacobianMatrix (cappedRegularizedFlux p 1 ε L) a i j) :=
    ((contDiff_pi.mp (contDiff_pi.mp (contDiff_jacobianMatrix (r := 0) hA) i)) j).continuous
  have hnorm (a : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
      ‖cappedLevelMatrixEntry p ε L δ N α a i j‖ ≤ C := by
    by_cases ha : δ ≤ ‖a‖ ∧ ‖a‖ ≤ N
    · simp only [cappedLevelMatrixEntry,ite_eq_left ha]
      have ht := (hlevel ε L hε hε1 hL a ha.1 ha.2).1
      rw [jacobianMatrix_apply_eq_fderiv (hdiff a),
        (hasFDerivAt_cappedRegularizedFlux p 1 ε L hε hLp a).fderiv]
      have htc : ‖cappedRegularizedTensor p 1 ε L a‖ ≤ C := ht.trans (le_max_right α Λ)
      exact ((PiLp.norm_apply_le _ i).trans
        ((cappedRegularizedTensor p 1 ε L a).le_opNorm _)).trans
          (by simpa only [EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs,abs_one,mul_one] using htc)
    · simp only [cappedLevelMatrixEntry,ite_eq_right ha]
      split_ifs
      · simpa only [Real.norm_eq_abs,abs_of_pos hα] using (le_max_left α Λ)
      · simpa only [norm_zero] using hC
  have hmem (i j : Fin n) : MemLp
      (fun x => cappedLevelMatrixEntry p ε L δ N α (g x) i j) ∞ (domainMeasure n V) := by
    have hset : NullMeasurableSet {x | δ ≤ ‖g x‖ ∧ ‖g x‖ ≤ N} (domainMeasure n V) :=
      (nullMeasurableSet_le aemeasurable_const hg.norm.aemeasurable).inter
        (nullMeasurableSet_le hg.norm.aemeasurable aemeasurable_const)
    have hm : AEStronglyMeasurable
        (fun x => cappedLevelMatrixEntry p ε L δ N α (g x) i j) (domainMeasure n V) := by
      exact AEStronglyMeasurable.piecewise hset
        (((hcontinuous i j).comp_aestronglyMeasurable hg).mono_measure Measure.restrict_le_self)
        aestronglyMeasurable_const
    exact memLp_top_of_bound hm C (Eventually.of_forall fun x => hnorm (g x) i j)
  let B (i j : Fin n) : DerivLp n ∞ V := (hmem i j).toLp _
  have hrep (i j : Fin n) : (B i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => cappedLevelMatrixEntry p ε L δ N α (g x) i j := (hmem i j).coeFn_toLp
  refine ⟨B,hrep,?_,hα,?_⟩
  · intro i j
    exact Lp.norm_top_le_of_ae_bound hC ((hrep i j).mono (fun x hx => by rw [hx]; exact hnorm (g x) i j))
  · filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hrep i))] with x hx
    intro ξ
    let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ξ
    by_cases hax : δ ≤ ‖g x‖ ∧ ‖g x‖ ≤ N
    · have hpos := (hlevel ε L hε hε1 hL (g x) hax.1 hax.2).2 z
      have henergy : ⟪cappedRegularizedTensor p 1 ε L (g x) z,z⟫_ℝ =
          ∑ i : Fin n,∑ j : Fin n,B i j x*ξ j*ξ i := by
        rw [← (hasFDerivAt_cappedRegularizedFlux p 1 ε L hε hLp (g x)).fderiv,PiLp.inner_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [← PDE.Elliptic.Regularity.Quasilinear.sum_jacobianMatrix_mul (hdiff (g x)) z i]
        simp only [RCLike.inner_apply,RCLike.conj_to_real,z,hx,cappedLevelMatrixEntry,ite_eq_left hax,Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
      rw [henergy,EuclideanSpace.real_norm_sq_eq z] at hpos
      simpa only [z,pow_two] using hpos
    · have heq : (∑ i : Fin n,∑ j : Fin n,B i j x*ξ j*ξ i) = α*∑ i : Fin n,ξ i*ξ i := by
        simp only [hx,cappedLevelMatrixEntry,ite_eq_right hax]
        simp [Finset.mul_sum,mul_assoc]
      rw [heq]


end WeightedCalderon.CriticalRegularity
