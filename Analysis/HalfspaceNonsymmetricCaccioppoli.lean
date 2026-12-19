module
public import HalfspaceNonsymmetricWindowEnergy

/-! Native one-test Caccioppoli for nonsymmetric coercive window matrices
and arbitrary H1 upper tails. There is NO trace-order premise. The genuine
squared-cutoff H1 test is admissible for an all-H1 natural boundary law.
Only attained-window coefficient and load bounds are used. The larger
entry-square constant retains the actual dimension loss; the halfspace
need not have finite measure. Reuse: attributed true tail/cutoff and
localized L2 moment/load proofs. New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient WeightedCalderon.CriticalRegularity
open scoped ENNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

 theorem halfspace_window_nonsymmetric_H1_vector_caccioppoli_of_test {m : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin (m+1)))) (hE : MeasurableSet E)
    (hμE : domainMeasure (m+1) (HalfSpace.upper (m+1)) E ≠ ∞)
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : ℝ) (hk : 0 ≤ k)
    (α Λ : ℝ) (hα : 0 < α) (hΛ : 0 ≤ Λ)
    (hEll : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ E → k < wkpBaseCoordinateCLM U x → ∀ ξ : Fin (m+1) → ℝ,
        α*(∑ i,ξ i*ξ i) ≤ ∑ i,∑ j,A i j x*ξ j*ξ i)
    (hAnorm : ∀ i j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ E → k < wkpBaseCoordinateCLM U x → ‖A i j x‖ ≤ Λ)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hη : ∀ x,0 ≤ η x ∧ η x ≤ 1) (hηE : tsupport η.toFun ⊆ E)
    (hEq : nativeMatrixBilinear A (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) U)
      (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i)
        (cutoffCLM (squaredCutoff η) (halfspaceUpperTailState k hk U))) =
      -(∑ j,⟪F j,wkpCoordinateCLM (singleDerivIndex (m+1) j)
        (cutoffCLM (squaredCutoff η) (halfspaceUpperTailState k hk U))⟫_ℝ))
    (K : ℝ) (hK : 0 ≤ K) (hD : ∀ x,‖fderiv ℝ η.toFun x‖ ≤ K)
    (M : Fin (m+1) → ℝ) (hM : ∀ j,0 ≤ M j)
    (hF : ∀ j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ E → k < wkpBaseCoordinateCLM U x → ‖F j x‖ ≤ M j) :
    let T := halfspaceUpperTailState k hk U
    α^2*‖wkpGradientCLM (cutoffCLM η T)‖^2 ≤
      (16*((((m+1 : ℕ) : ℝ)^2)*max Λ α)^2+6*α^2)*(m+1)*K^2*
        (∫ x in E,‖wkpBaseCoordinateCLM T x‖^2 ∂domainMeasure (m+1) (HalfSpace.upper (m+1)))+
      8*(∑ j,(M j)^2)*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (E ∩ {x | k < wkpBaseCoordinateCLM U x}) := by
  let B := halfspaceWindowMatrix E hE U k A α
  let T := halfspaceUpperTailState k hk U
  let μ := domainMeasure (m+1) (HalfSpace.upper (m+1))
  let e := μ.real (E ∩ {x | k < wkpBaseCoordinateCLM U x})
  let I := ∫ x in E,‖wkpBaseCoordinateCLM T x‖^2 ∂μ
  let q : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop η
  let X := fun i : Fin (m+1) => q • wkpCoordinateCLM (singleDerivIndex (m+1) i) T
  let Y := fun i : Fin (m+1) => partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i • wkpBaseCoordinateCLM T
  let G := fun j => halfspaceSuperlevelLoad k U (F j)
  let b := ∑ i : Fin (m+1),∑ j : Fin (m+1),‖B i j‖
  have he := halfspace_window_nonsymmetric_H1_vector_energy_of_test E hE A F U k hk η hηE α hα hEll hEq
  change α^2*(∑ i,‖X i‖^2) ≤ (8*b^2+2*α^2)*(∑ i,‖Y i‖^2)+
    4*(∑ j,‖(q • G j : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))‖^2) at he
  have hload : (∑ j,‖(q • G j : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))‖^2) ≤
      (∑ j,(M j)^2)*e := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      halfspace_cutoff_window_load_norm_sq_le (F j) U k (M j) (hM j) η hη E hE hμE hηE (hF j)
  have hcut := native_H1_cutoff_gradient_sq_le η T
  have hcutα := mul_le_mul_of_nonneg_left hcut (sq_nonneg α)
  change α^2*‖wkpGradientCLM (cutoffCLM η T)‖^2 ≤
    α^2*(2*(∑ i,‖X i‖^2)+2*(∑ i,‖Y i‖^2)) at hcutα
  have hcore : α^2*‖wkpGradientCLM (cutoffCLM η T)‖^2 ≤
      (16*b^2+6*α^2)*(∑ i,‖Y i‖^2)+8*(∑ j,(M j)^2)*e := by
    nlinarith only [he,hload,hcutα]
  have hY (i : Fin (m+1)) : ‖Y i‖^2 ≤ K^2*I :=
    halfspace_cutoff_derivative_tail_moment_bound U k hk η E hE hηE K hK hD i
  have hsum : (∑ i,‖Y i‖^2) ≤ (m+1)*K^2*I :=
    (Finset.sum_le_sum (fun i _ => hY i)).trans_eq (by
      simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring)
  have hB (i j : Fin (m+1)) : ‖B i j‖ ≤ max Λ α := by
    simpa only [abs_of_pos hα] using halfspaceWindowMatrix_norm_le E hE U k A α Λ hΛ hAnorm i j
  have hco : b ≤ ((m+1 : ℕ) : ℝ)^2*max Λ α :=
    (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hB i j))).trans_eq (by
      simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
      ring)
  have hb : 0 ≤ b := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  have hco2 := pow_le_pow_left₀ hb hco 2
  have hcoef : 16*b^2+6*α^2 ≤ 16*((((m+1 : ℕ) : ℝ)^2)*max Λ α)^2+6*α^2 := by
    linarith only [hco2]
  have hp := mul_le_mul hcoef hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity : 0 ≤ 16*((((m+1 : ℕ) : ℝ)^2)*max Λ α)^2+6*α^2)
  change α^2*‖wkpGradientCLM (cutoffCLM η T)‖^2 ≤
    (16*((((m+1 : ℕ) : ℝ)^2)*max Λ α)^2+6*α^2)*(m+1)*K^2*I+8*(∑ j,(M j)^2)*e
  calc
    _ ≤ (16*b^2+6*α^2)*(∑ i,‖Y i‖^2)+8*(∑ j,(M j)^2)*e := hcore
    _ ≤ (16*((((m+1 : ℕ) : ℝ)^2)*max Λ α)^2+6*α^2)*((m+1)*K^2*I)+8*(∑ j,(M j)^2)*e := by
      linarith only [hp]
    _ = _ := by ring

end WeightedCalderon.Extension
