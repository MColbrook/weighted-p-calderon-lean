module

public import CappedScaleNormalizedFlux
public import CappedRelativeLevelEllipticity

/-!
# Actual native clipped coefficients uniform in the local gradient amplitude

The true scale-normalized capped flux has uniform annular tensor bounds
on theta*mu<=|q|<=mu<=B. Actual measurable native L-infinity entries and
positive ellipticity are then constructed, with constants before mu,
epsilon,L,domain and measurable gradient. The true normalized Jacobian
is retained precisely on the relative annulus and replaced by a positive
diagonal field elsewhere. No actual PDE equality outside it is claimed.
Author: Codex AI; reuse the previously checked
native annular construction with the actual normalized Frechet derivative.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

def cappedRelativeLevelMatrixEntry {n : ℕ} (p μ ε L θ α : ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℝ :=
  if θ*μ ≤ ‖a‖ ∧ ‖a‖ ≤ μ then jacobianMatrix (cappedScaleNormalizedFlux p μ ε L) a i j
  else if i=j then α else 0
theorem exists_uniform_relative_capped_level_coefficients {n : ℕ}
    (p θ B : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ α Λ : ℝ, 0 < α ∧ 0 ≤ Λ ∧
      ∀ μ ε L : ℝ, 0 < μ → μ ≤ B → 0 < ε → 1 ≤ L →
      ∀ {V : Set (EuclideanSpace ℝ (Fin n))}
        (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        AEStronglyMeasurable g (domainMeasure n V) →
        ∃ B : Fin n → Fin n → DerivLp n ∞ V,
          (∀ i j, (B i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
            fun x => cappedRelativeLevelMatrixEntry p μ ε L θ α (g x) i j) ∧
          (∀ i j, ‖B i j‖ ≤ Λ) ∧ AEUniformlyElliptic B α := by
  classical
  obtain ⟨α,Λ,hα,hΛ,hlevel⟩ := exists_uniform_normalized_capped_tensor_relative_level_bounds
    (E := EuclideanSpace ℝ (Fin n)) p θ B hp hθ hθ1
  let C := max α Λ
  have hC : 0 ≤ C := hα.le.trans (le_max_left _ _)
  refine ⟨α,C,hα,hC,?_⟩
  intro μ ε L hμ hμB hε hL V g hg
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hA : ContDiff ℝ 1 (cappedScaleNormalizedFlux p μ ε L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    (cappedScaleNormalizedFlux_contDiff p μ ε L hε hLp).of_le (by simp)
  have hdiff a := hA.differentiable_one a
  have hcontinuous (i j : Fin n) : Continuous (fun a : EuclideanSpace ℝ (Fin n) =>
      jacobianMatrix (cappedScaleNormalizedFlux p μ ε L) a i j) :=
    ((contDiff_pi.mp (contDiff_pi.mp (contDiff_jacobianMatrix (r := 0) hA) i)) j).continuous
  have hnorm (a : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
      ‖cappedRelativeLevelMatrixEntry p μ ε L θ α a i j‖ ≤ C := by
    by_cases ha : (θ*μ) ≤ ‖a‖ ∧ ‖a‖ ≤ μ
    · simp only [cappedRelativeLevelMatrixEntry,ite_eq_left ha]
      have ht := (hlevel μ ε L hμ hμB hε hL a ha.1 ha.2).1
      rw [jacobianMatrix_apply_eq_fderiv (hdiff a),
        (hasFDerivAt_cappedScaleNormalizedFlux p μ ε L hε hLp a).fderiv]
      have htc : ‖(((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedTensor p 1 ε L a)‖ ≤ C := ht.trans (le_max_right α Λ)
      exact ((PiLp.norm_apply_le _ i).trans
        (((((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedTensor p 1 ε L a)).le_opNorm _)).trans
          (by simpa only [EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs,abs_one,mul_one] using htc)
    · simp only [cappedRelativeLevelMatrixEntry,ite_eq_right ha]
      split_ifs
      · simpa only [Real.norm_eq_abs,abs_of_pos hα] using (le_max_left α Λ)
      · simpa only [norm_zero] using hC
  have hmem (i j : Fin n) : MemLp
      (fun x => cappedRelativeLevelMatrixEntry p μ ε L θ α (g x) i j) ∞ (domainMeasure n V) := by
    have hset : NullMeasurableSet {x | (θ*μ) ≤ ‖g x‖ ∧ ‖g x‖ ≤ μ} (domainMeasure n V) :=
      (nullMeasurableSet_le aemeasurable_const hg.norm.aemeasurable).inter
        (nullMeasurableSet_le hg.norm.aemeasurable aemeasurable_const)
    have hm : AEStronglyMeasurable
        (fun x => cappedRelativeLevelMatrixEntry p μ ε L θ α (g x) i j) (domainMeasure n V) := by
      exact AEStronglyMeasurable.piecewise hset
        (((hcontinuous i j).comp_aestronglyMeasurable hg).mono_measure Measure.restrict_le_self)
        aestronglyMeasurable_const
    exact memLp_top_of_bound hm C (Eventually.of_forall fun x => hnorm (g x) i j)
  let B (i j : Fin n) : DerivLp n ∞ V := (hmem i j).toLp _
  have hrep (i j : Fin n) : (B i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => cappedRelativeLevelMatrixEntry p μ ε L θ α (g x) i j := (hmem i j).coeFn_toLp
  refine ⟨B,hrep,?_,hα,?_⟩
  · intro i j
    exact Lp.norm_top_le_of_ae_bound hC ((hrep i j).mono (fun x hx => by rw [hx]; exact hnorm (g x) i j))
  · filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hrep i))] with x hx
    intro ξ
    let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ξ
    by_cases hax : (θ*μ) ≤ ‖g x‖ ∧ ‖g x‖ ≤ μ
    · have hpos := (hlevel μ ε L hμ hμB hε hL (g x) hax.1 hax.2).2 z
      have henergy : ⟪(((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedTensor p 1 ε L (g x)) z,z⟫_ℝ =
          ∑ i : Fin n,∑ j : Fin n,B i j x*ξ j*ξ i := by
        rw [← (hasFDerivAt_cappedScaleNormalizedFlux p μ ε L hε hLp (g x)).fderiv,PiLp.inner_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [← PDE.Elliptic.Regularity.Quasilinear.sum_jacobianMatrix_mul (hdiff (g x)) z i]
        simp only [RCLike.inner_apply,RCLike.conj_to_real,z,hx,cappedRelativeLevelMatrixEntry,ite_eq_left hax,Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
      rw [henergy,EuclideanSpace.real_norm_sq_eq z] at hpos
      simpa only [z,pow_two] using hpos
    · have heq : (∑ i : Fin n,∑ j : Fin n,B i j x*ξ j*ξ i) = α*∑ i : Fin n,ξ i*ξ i := by
        simp only [hx,cappedRelativeLevelMatrixEntry,ite_eq_right hax]
        simp [Finset.mul_sum,mul_assoc]
      rw [heq]


end WeightedCalderon.CriticalRegularity
