module
public import HalfspaceWindowMatrixEnergy
public import HalfspaceWindowLoadBounds
public import HalfspaceCutoffTail

/-! True chart-window Caccioppoli from one actual original hard-tail equation.
Actual trace order and support construct the H10 test. The original matrix
is retained only on E intersect the active upper set; all genuine test
rows vanish off that set, so a fixed positive diagonal is harmless there.
ONLY actual coefficients/loads on that window and the literal tested
original equation are required. No extended all-test halfspace PDE, energy
estimate, unknown continuity or cap-uniform source budget is assumed.
Reuse: author's checked active Caccioppoli algebra and its attributed native
trace/tail/matrix/cutoff foundations; window support and load identities
are proved in the imports. New window assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace SobolevSpace.GraphSpace.DifferenceQuotient
open WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev Topology Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000

 theorem halfspace_window_vector_caccioppoli_of_test {m : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin (m+1)))) (hE : MeasurableSet E)
    (hμE : domainMeasure (m+1) (HalfSpace.upper (m+1)) E ≠ ∞)
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (k : ℝ) (hk : 0 ≤ k)
    (htrace : ∀ᵐ y : EuclideanSpace ℝ (Fin m),trace m U y ≤ k)
    (α Λ : ℝ) (hα : 0 < α) (hΛ : 0 ≤ Λ)
    (hSym : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ E → k < wkpBaseCoordinateCLM U x → ∀ i j,A i j x = A j i x)
    (hEll : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ E → k < wkpBaseCoordinateCLM U x → ∀ ξ : Fin (m+1) → ℝ,
        α*(∑ i,ξ i*ξ i) ≤ ∑ i,∑ j,A i j x*ξ j*ξ i)
    (hAnorm : ∀ i j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ E → k < wkpBaseCoordinateCLM U x → ‖A i j x‖ ≤ Λ)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hη : ∀ x,0 ≤ η x ∧ η x ≤ 1)
    (hηE : tsupport η.toFun ⊆ E)
    (hEq : interiorVariableCoeffForm (multiplicationCoefficientOperator A) U
      (halfspaceTraceUpperCutoffTest η k hk U htrace) =
        -(∑ j,⟪F j,derivCoordCLM j (halfspaceTraceUpperCutoffTest η k hk U htrace)⟫))
    (K : ℝ) (hK : 0 ≤ K) (hD : ∀ x,‖fderiv ℝ η.toFun x‖ ≤ K)
    (M : Fin (m+1) → ℝ) (hM : ∀ j,0 ≤ M j)
    (hF : ∀ j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ E → k < wkpBaseCoordinateCLM U x → ‖F j x‖ ≤ M j) :
    let T := halfspaceUpperTailState k hk U
    α^2*‖wkpGradientCLM (cutoffCLM η T)‖^2 ≤
      (16*α*((m+1 : ℕ) : ℝ)^2*max Λ α+6*α^2)*(m+1)*K^2*
        (∫ x in E,‖wkpBaseCoordinateCLM T x‖^2 ∂domainMeasure (m+1) (HalfSpace.upper (m+1)))+
      24*(∑ j,(M j)^2)*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (E ∩ {x | k < wkpBaseCoordinateCLM U x}) := by
  let B := halfspaceWindowMatrix E hE U k A α
  let T := halfspaceUpperTailState k hk U
  let μ := domainMeasure (m+1) (HalfSpace.upper (m+1))
  let e := μ.real (E ∩ {x | k < wkpBaseCoordinateCLM U x})
  let I := ∫ x in E,‖wkpBaseCoordinateCLM T x‖^2 ∂μ
  let q : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop η
  let X : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)) :=
    fun i => q • wkpCoordinateCLM (singleDerivIndex (m+1) i) T
  let Y : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)) :=
    fun i => partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i • wkpBaseCoordinateCLM T
  let G := fun j => halfspaceSuperlevelLoad k U (F j)
  let v := halfspaceUpperCutoffState U k hk htrace η (fun x => (hη x).1)
  have he := halfspace_window_matrix_vector_energy_of_test E hE A F U k hk htrace η hηE hEq α hα hSym hEll
  change α^2*(∑ i,‖X i‖^2) ≤ 8*α*nativeMatrixBilinear B Y Y+
    12*(∑ j,‖(q • G j : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))‖^2)+2*α^2*(∑ j,‖Y j‖^2) at he
  have hload : (∑ j,‖(q • G j : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))‖^2) ≤
      (∑ j,(M j)^2)*e := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      halfspace_cutoff_window_load_norm_sq_le (F j) U k (M j) (hM j) η hη E hE hμE hηE (hF j)
  have hcut := native_admissible_cutoff_gradient_sq_le η T v rfl
  have hcutα := mul_le_mul_of_nonneg_left hcut (sq_nonneg α)
  change α^2*‖wkpGradientCLM (cutoffCLM η T)‖^2 ≤
    α^2*(2*(∑ i,‖X i‖^2)+2*(∑ i,‖Y i‖^2)) at hcutα
  have hmatrix := mul_le_mul_of_nonneg_left (native_matrix_bilinear_le_coefficient_sum B Y)
    (by positivity : 0 ≤ 16*α)
  have hcore : α^2*‖wkpGradientCLM (cutoffCLM η T)‖^2 ≤
      (16*α*(∑ i : Fin (m+1),∑ j : Fin (m+1),‖B i j‖)+6*α^2)*(∑ i,‖Y i‖^2)+
        24*(∑ j,(M j)^2)*e := by
    nlinarith only [he,hload,hcutα,hmatrix]
  have hY (i : Fin (m+1)) : ‖Y i‖^2 ≤ K^2*I :=
    halfspace_cutoff_derivative_tail_moment_bound U k hk η E hE hηE K hK hD i
  have hsum : (∑ i,‖Y i‖^2) ≤ (m+1)*K^2*I :=
    (Finset.sum_le_sum (fun i _ => hY i)).trans_eq (by
      simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring)
  have hB (i j : Fin (m+1)) : ‖B i j‖ ≤ max Λ α := by
    simpa only [abs_of_pos hα] using halfspaceWindowMatrix_norm_le E hE U k A α Λ hΛ hAnorm i j
  have hco : (∑ i : Fin (m+1),∑ j : Fin (m+1),‖B i j‖) ≤ ((m+1 : ℕ) : ℝ)^2*max Λ α :=
    (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hB i j))).trans_eq (by
      simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
      ring)
  have hcoef : 16*α*(∑ i : Fin (m+1),∑ j : Fin (m+1),‖B i j‖)+6*α^2 ≤
      16*α*((m+1 : ℕ) : ℝ)^2*max Λ α+6*α^2 := by
    have hc := mul_le_mul_of_nonneg_left hco (by positivity : 0 ≤ 16*α)
    linarith only [hc]
  have hp := mul_le_mul hcoef hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by have hm : 0 ≤ max Λ α := hΛ.trans (le_max_left _ _);positivity :
      0 ≤ 16*α*((m+1 : ℕ) : ℝ)^2*max Λ α+6*α^2)
  change α^2*‖wkpGradientCLM (cutoffCLM η T)‖^2 ≤
    (16*α*((m+1 : ℕ) : ℝ)^2*max Λ α+6*α^2)*(m+1)*K^2*I+24*(∑ j,(M j)^2)*e
  calc
    _ ≤ (16*α*(∑ i : Fin (m+1),∑ j : Fin (m+1),‖B i j‖)+6*α^2)*(∑ i,‖Y i‖^2)+
        24*(∑ j,(M j)^2)*e := hcore
    _ ≤ (16*α*((m+1 : ℕ) : ℝ)^2*max Λ α+6*α^2)*((m+1)*K^2*I)+
        24*(∑ j,(M j)^2)*e := by linarith only [hp]
    _ = _ := by ring

end WeightedCalderon.Extension
