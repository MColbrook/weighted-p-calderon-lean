module

public import CappedNormalizedMatrix
public import DomainUniformExponentialCoefficient

/-!
# Actual log weights give full normalized native matrix structure

The smooth compact logarithmic weight constructs its genuine global
exponential cap. Actual normalized native Jacobian classes are symmetric
and positive semidefinite for every p>1. A common full-field upper cap
before all domains, amplitudes,epsilon,L follows for p>=2. No such global
upper cap is claimed for p<2, and no global positive lower bound enters
this statement. The actual source normalized system supplies all the
literal coefficient representatives used by this structural theorem.
Author: Codex AI; reuse the genuine smooth compact
weight bounds and actual normalized Jacobian proofs.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set PDE.Analysis SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem exists_uniform_full_normalized_capped_native_structure {n : ℕ}
    (p : ℝ) (hp : 1 < p) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b) :
    ∃ Λ : ℝ, 0 < Λ ∧
      ∀ {V : Set (EuclideanSpace ℝ (Fin n))}, ∀ μ ε L : ℝ, 0 < ε → 0 < L →
      ∀ (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      (∀ᵐ x ∂domainMeasure n V, ‖g x‖ ≤ μ) →
      ∀ (A : Fin n → Fin n → DerivLp n ∞ V),
      (∀ i j, (A i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
        fun x => Real.exp (b x)*jacobianMatrix (cappedScaleNormalizedFlux p μ ε L) (g x) i j) →
      (∀ᵐ x ∂domainMeasure n V, ∀ i j, A i j x=A j i x) ∧
      (∀ᵐ x ∂domainMeasure n V, ∀ ξ : Fin n → ℝ, 0 ≤ ∑ i,∑ j,A i j x*ξ j*ξ i) ∧
      (2 ≤ p → ∀ i j, ‖A i j‖ ≤ Λ) := by
  obtain ⟨B0,B1,hB0,hB1,hbounds⟩ := smooth_compact_scalar_and_gradient_bounds b hb hbc
  let G := Real.exp B0
  let Λ := G*max 1 (p-1)
  have hG : 0 < G := Real.exp_pos _
  have hmax : 0 < max 1 (p-1) := zero_lt_one.trans_le (le_max_left _ _)
  have hCap (x : EuclideanSpace ℝ (Fin n)) : ‖Real.exp (b x)‖ ≤ G := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hbounds x).1)
  refine ⟨Λ,mul_pos hG hmax,?_⟩
  intro V μ ε L hε hL g hg A hA
  obtain ⟨hs,hp0⟩ := normalized_capped_native_symmetric_nonnegative p μ ε L hp hε hL
    (fun x => Real.exp (b x)) g (.of_forall fun x => (Real.exp_pos _).le) A hA
  refine ⟨hs,hp0,?_⟩
  intro hp2
  exact normalized_capped_native_global_upper_of_two_le p μ ε L G hp2 hε hL hG.le
    (fun x => Real.exp (b x)) g (.of_forall hCap) hg A hA


end WeightedCalderon.CriticalRegularity
