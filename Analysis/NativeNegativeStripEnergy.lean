module

public import NativeNegativeStripCoercivity
public import NativePositiveMatrixEnergy

/-!
# Actual integrated positive-strip energy and upper matrix bound

The true pointwise strip coercivity is integrated using actual L2 square
norm identities and the genuine integrable native matrix pairing. It
compares the cutoff doubly truncated derivative norm with the original
negative-tail metric energy, without global positive lower ellipticity.
An independent true multiplication-matrix upper bound controls the cutoff
derivative/tail energy from actual native infinity coefficient norms.
Author: Codex AI; reuse the separately authored
root positive-matrix pairing and pinned native multiplier/integral norms.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

theorem native_negative_strip_energy_le {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (θ ν μ : ℝ) (hθν : θ < ν) (hνμ : ν ≤ μ)
    (A D : Fin n → Fin n → DerivLp n ∞ V) {α : ℝ} (hD : AEUniformlyElliptic D α)
    (hApos : AEPositiveSemidefiniteCoefficient A)
    (hmatch : ∀ i j, ∀ᵐ x ∂domainMeasure n V,
      0 < wkpBaseCoordinateCLM (u-wkpConstant θ) x → A i j x=D i j x)
    (q : DerivLp n ∞ V) :
    α*(∑ i : Fin n,‖(q • wkpCoordinateCLM (singleDerivIndex n i) (nativeNegativeStrip u ν μ) : DerivLp n 2 V)‖^2) ≤
      nativeMatrixBilinear A (fun i => q • wkpCoordinateCLM (singleDerivIndex n i) (nativeLowerTruncation u μ))
        (fun i => q • wkpCoordinateCLM (singleDerivIndex n i) (nativeLowerTruncation u μ)) := by
  let X (i : Fin n) : DerivLp n 2 V := q • wkpCoordinateCLM (singleDerivIndex n i) (nativeLowerTruncation u μ)
  let Y (i : Fin n) : DerivLp n 2 V := q • wkpCoordinateCLM (singleDerivIndex n i) (nativeNegativeStrip u ν μ)
  have hpt := native_negative_strip_coercivity_ae u θ ν μ hθν hνμ A D hD hApos hmatch q
  have hyi (i : Fin n) : Integrable (fun x => (Y i x)^2) (domainMeasure n V) := (Lp.memLp (Y i)).integrable_sq
  have hysum : Integrable (fun x => ∑ i : Fin n,(Y i x)^2) (domainMeasure n V) :=
    integrable_finsetSum _ (fun i _ => hyi i)
  have hQ := native_matrix_bilinear_integral A X X
  calc
    _ = α*(∑ i : Fin n,∫ x,(Y i x)^2 ∂domainMeasure n V) := by
      congr 1
      exact Finset.sum_congr rfl (fun i _ => Lp.norm_sq_eq_integral_sq (Y i))
    _ = ∫ x,α*(∑ i : Fin n,(Y i x)^2) ∂domainMeasure n V := by
      rw [integral_const_mul,integral_finsetSum _ (fun i _ => hyi i)]
    _ ≤ ∫ x,∑ i : Fin n,∑ j : Fin n,A i j x*X j x*X i x ∂domainMeasure n V :=
      integral_mono_ae (hysum.const_mul α) hQ.1 hpt
    _ = _ := hQ.2.symm

theorem native_matrix_derivative_tail_energy_upper {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ V) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hA : ∀ i j, ‖A i j‖ ≤ Λ) (d : Fin n → DerivLp n ∞ V) (t : DerivLp n 2 V) :
    nativeMatrixBilinear A (fun i => d i • t) (fun i => d i • t) ≤
      Λ*(∑ i : Fin n,‖d i‖)^2*‖t‖^2 := by
  classical
  have hentry (i j : Fin n) :
      ⟪multiplicationCoefficientOperator A i j (d j • t),d i • t⟫_ℝ ≤ Λ*‖d j‖*‖d i‖*‖t‖^2 := by
    change ⟪A i j • (d j • t),d i • t⟫_ℝ ≤ _
    calc
      _ ≤ ‖A i j‖*‖d j • t‖*‖d i • t‖ :=
        (le_abs_self _).trans (Lp.abs_inner_lpSMul_le _ _ _)
      _ ≤ Λ*(‖d j‖*‖t‖)*(‖d i‖*‖t‖) := by
        gcongr
        · exact hA i j
        · exact Lp.norm_smul_le _ _
        · exact Lp.norm_smul_le _ _
      _ = _ := by ring
  refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hentry i j))).trans_eq ?_
  calc
    (∑ i : Fin n,∑ j : Fin n,Λ*‖d j‖*‖d i‖*‖t‖^2) =
        ∑ i : Fin n,(Λ*‖d i‖*‖t‖^2)*(∑ j : Fin n,‖d j‖) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    _ = Λ*(∑ i : Fin n,‖d i‖)^2*‖t‖^2 := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum]
      ring


end WeightedCalderon.CriticalRegularity
