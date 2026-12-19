module
public import NativeVectorNegativeTesting
public import NativePrimitiveCaccioppoli

/-! Negative-tail gradient energy for a true vector divergence load and actual
bounded flux primitives. The one-test load is restricted to the actual lower
set; finite sums of genuine L2 pairings are bounded with no derivative of the
load. The primitive row and drift are literal native identities. In particular,
no upper derivative-matrix bound or higher coefficient jet enters this estimate.
Attributed adaptation of NativePrimitiveCaccioppoli and NativePrimitiveCrossBound,
retaining their upstream PDEAtlas/native graph attribution. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

theorem actual_vector_negative_tail_primitive_gradient_energy
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (F : Fin n → DerivLp n 2 Ω) (u : WkpSpaceOn n 1 2 Ω)
    (hEq : ∀ v : H10SpaceOn n Ω,
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v =
        -(∑ j,⟪F j,derivCoordCLM j v⟫_ℝ))
    (κ : ℝ) (hκ : -1 ≤ κ)
    (hlower : ∀ᵐ x ∂domainMeasure n Ω,-1 ≤ wkpBaseCoordinateCLM u x)
    (H : Fin n → WkpSpaceOn n 1 2 Ω) (β : DerivLp n ∞ Ω) (k : Fin n)
    (hRow : ∀ i,(∑ j : Fin n,A i j • wkpCoordinateCLM (singleDerivIndex n j) u) =
      wkpCoordinateCLM (singleDerivIndex n k) (H i)-β • wkpBaseCoordinateCLM (H i))
    (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hH : ∀ i,∀ᵐ x ∂domainMeasure n Ω,‖wkpBaseCoordinateCLM (H i) x‖ ≤ C)
    (hF : ∀ j,∀ᵐ x ∂domainMeasure n Ω,‖F j x‖ ≤ M)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hη : tsupport η.toFun ⊆ Ω) :
    let T := nativeLowerTruncation u κ
    let q : DerivLp n ∞ Ω := testFunctionLpTop η
    let d := fun i : Fin n => partialTestFunctionLpTop (Ω := Ω) η i
    let e := fun i : Fin n => partialTestFunctionLpTop (Ω := Ω)
      (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η) k
    let B := (n : ℝ)*M
    let D := ∑ i : Fin n,‖d i‖
    let K := ‖d k‖*D+‖q‖*(∑ i : Fin n,‖e i‖)+‖β‖*‖q‖*D
    α^2*(∑ i : Fin n,‖(q • wkpCoordinateCLM (singleDerivIndex n i) T :
      DerivLp n 2 Ω)‖^2) ≤
      ((2*C*D+‖q‖*B)^2+4*α*(κ+1)*(C*K+‖q‖*B*D))*
        (domainMeasure n Ω).real {x | wkpBaseCoordinateCLM u x < κ} := by
  obtain ⟨G,hG,heq⟩ := actual_vector_negative_part_single_equation A F u hEq κ η hη
  let T := nativeLowerTruncation u κ
  let q : DerivLp n ∞ Ω := testFunctionLpTop η
  let d := fun i : Fin n => partialTestFunctionLpTop (Ω := Ω) η i
  let e := fun i : Fin n => partialTestFunctionLpTop (Ω := Ω)
    (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η) k
  let B := (n : ℝ)*M
  let D := ∑ i : Fin n,‖d i‖
  let K := ‖d k‖*D+‖q‖*(∑ i : Fin n,‖e i‖)+‖β‖*‖q‖*D
  let t := wkpBaseCoordinateCLM T
  let X := fun i : Fin n => q • wkpCoordinateCLM (singleDerivIndex n i) T
  let Y := fun i : Fin n => d i • t
  let XP : PiLp 2 (fun _ : Fin n => DerivLp n 2 Ω) := WithLp.toLp 2 X
  let μE := (domainMeasure n Ω).real {x | wkpBaseCoordinateCLM u x < κ}
  let m := μE^(1/2 : ℝ)
  have hμE : 0 ≤ μE := measureReal_nonneg
  have hm : 0 ≤ m := Real.rpow_nonneg hμE _
  have hheight : 0 ≤ κ+1 := by linarith
  have hD : 0 ≤ D := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hK : 0 ≤ K := by dsimp only [K];positivity
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) hM
  have hhalf : m*m=μE := by
    dsimp only [m]
    rw [←sq,←Real.sqrt_eq_rpow,Real.sq_sqrt hμE]
  have hsq : m^2=μE := by simpa only [pow_two] using hhalf
  have hXs : (∑ i : Fin n,‖X i‖^2)=‖XP‖^2 := (PiLp.norm_sq_eq_of_L2 _ XP).symm
  have hXi (i : Fin n) : ‖X i‖ ≤ ‖XP‖ := PiLp.norm_apply_le XP i
  have hdi (i : Fin n) : ‖d i‖ ≤ D :=
    Finset.single_le_sum (fun j _ => norm_nonneg (d j)) (Finset.mem_univ i)
  have hTail := native_lower_tail_norm_of_lower_bound u κ hκ hlower
  have hGi (i : Fin n) : ‖G i‖ ≤ M*m :=
    native_negative_restricted_load_norm_le u (F i) (G i) κ M hM (hF i) (hG i)
  have hqGi (i : Fin n) : ‖(q • G i : DerivLp n 2 Ω)‖ ≤ ‖q‖*M*m := by
    exact (Lp.norm_smul_le q (G i)).trans
      ((mul_le_mul_of_nonneg_left (hGi i) (norm_nonneg q)).trans_eq (by ring))
  have hYi (i : Fin n) : ‖Y i‖ ≤ D*‖t‖ :=
    (Lp.norm_smul_le (d i) t).trans (mul_le_mul_of_nonneg_right (hdi i) (norm_nonneg t))
  have hLoadX : -(∑ j,⟪(q • G j : DerivLp n 2 Ω),X j⟫_ℝ) ≤
      ‖q‖*B*m*‖XP‖ := by
    rw [←Finset.sum_neg_distrib]
    calc
      (∑ j,-⟪(q • G j : DerivLp n 2 Ω),X j⟫_ℝ) ≤
          ∑ j : Fin n,‖q‖*M*m*‖XP‖ := by
        apply Finset.sum_le_sum
        intro j _
        exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hqGi j) (hXi j) (norm_nonneg _) (by positivity)))
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];dsimp only [B];ring
  have hLoadY : -(∑ j,⟪(q • G j : DerivLp n 2 Ω),Y j⟫_ℝ) ≤
      ‖q‖*B*m*D*‖t‖ := by
    rw [←Finset.sum_neg_distrib]
    calc
      (∑ j,-⟪(q • G j : DerivLp n 2 Ω),Y j⟫_ℝ) ≤
          ∑ j : Fin n,‖q‖*M*m*(D*‖t‖) := by
        apply Finset.sum_le_sum
        intro j _
        exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hqGi j) (hYi j) (norm_nonneg _) (by positivity)))
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];dsimp only [B];ring
  have hBalance := actual_cutoff_vector_matrix_energy_balance A G T η hη heq
  change nativeMatrixBilinear A X X+2*nativeMatrixBilinear A X Y =
    -(∑ j,⟪(q • G j : DerivLp n 2 Ω),X j⟫_ℝ)-
      2*(∑ j,⟪(q • G j : DerivLp n 2 Ω),Y j⟫_ℝ) at hBalance
  have hPrincipal := aeUniformlyElliptic_energy_le A hA X
  change α*(∑ i : Fin n,⟪X i,X i⟫_ℝ) ≤ nativeMatrixBilinear A X X at hPrincipal
  simp only [real_inner_self_eq_norm_sq,hXs] at hPrincipal
  have hCross := native_negative_tail_primitive_cross_bound A u κ H β k hRow C hC hH η hη
  change |nativeMatrixBilinear A X Y| ≤ C*m*D*‖X k‖+C*m*‖t‖*K at hCross
  have hCrossBudget : |nativeMatrixBilinear A X Y| ≤
      C*m*D*‖XP‖+C*(κ+1)*μE*K := by
    apply hCross.trans
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (hXi k) (by positivity)
    · calc
        C*m*‖t‖*K ≤ C*m*((κ+1)*m)*K :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hTail.1 (mul_nonneg hC hm)) hK
        _ = _ := by rw [show C*m*((κ+1)*m)*K=C*(κ+1)*(m*m)*K by ring,hhalf]
  have hLoadYBudget : ‖q‖*B*m*D*‖t‖ ≤ ‖q‖*B*(κ+1)*μE*D := by
    calc
      ‖q‖*B*m*D*‖t‖ ≤ ‖q‖*B*m*D*((κ+1)*m) :=
        mul_le_mul_of_nonneg_left hTail.1 (by positivity)
      _ = _ := by rw [show ‖q‖*B*m*D*((κ+1)*m)=‖q‖*B*(κ+1)*(m*m)*D by ring,hhalf]
  let P := 2*C*D+‖q‖*B
  let Z := 2*(κ+1)*(C*K+‖q‖*B*D)
  have hIneq : α*‖XP‖^2 ≤ P*m*‖XP‖+μE*Z := by
    have hNeg := neg_le_abs (nativeMatrixBilinear A X Y)
    dsimp only [P,Z]
    nlinarith only [hPrincipal,hBalance,hNeg,hCrossBudget,hLoadX,hLoadY,hLoadYBudget]
  have hIneqα := mul_le_mul_of_nonneg_left hIneq hA.1.le
  have hSquare := sq_nonneg (α*‖XP‖-P*m)
  have hResult : α^2*‖XP‖^2 ≤ P^2*m^2+2*α*μE*Z := by
    nlinarith only [hIneqα,hSquare]
  change α^2*(∑ i : Fin n,‖X i‖^2) ≤ _
  rw [hXs]
  apply hResult.trans_eq
  rw [hsq]
  dsimp only [P,Z]
  ring

end WeightedCalderon.CriticalRegularity
