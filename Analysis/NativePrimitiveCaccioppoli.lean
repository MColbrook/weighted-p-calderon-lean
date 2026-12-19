module

public import NativePrimitiveCrossBound
public import NativeCutoffEnergyBalance

/-!
# Actual negative-tail Caccioppoli from bounded flux primitives

The genuine original weak equation constructs the actual negative-part
squared-cutoff test and its restricted load. True lower ellipticity,
the exact native energy balance, the proved primitive cross estimate,
actual lower-set load/tail norms and a real square absorption give the
literal gradient-square measure estimate. No upper derivative-matrix
norm, negative-tail PDE, energy estimate or numerical absorption premise
is used. The actual source primitive system supplies the row and cap
inputs when this generic estimate is specialized to the singular PDE.
Reuse: pinned native elliptic energy and Lp calculus; preceding actual
primitive identities. New proof: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

theorem native_negative_tail_primitive_gradient_energy_le_measure {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ} (hA : AEUniformlyElliptic A α)
    (f : DerivLp n 2 Ω) (u : WkpSpaceOn n 1 2 Ω)
    (hu : IsInteriorWeakDivergenceSolution A f u)
    (κ : ℝ) (hκ : -1 ≤ κ) (hlower : ∀ᵐ x ∂domainMeasure n Ω,-1 ≤ wkpBaseCoordinateCLM u x)
    (H : Fin n → WkpSpaceOn n 1 2 Ω) (β : DerivLp n ∞ Ω) (k : Fin n)
    (hRow : ∀ i,(∑ j : Fin n,A i j • wkpCoordinateCLM (singleDerivIndex n j) u)=
      wkpCoordinateCLM (singleDerivIndex n k) (H i)-β • wkpBaseCoordinateCLM (H i))
    (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hH : ∀ i,∀ᵐ x ∂domainMeasure n Ω,‖wkpBaseCoordinateCLM (H i) x‖ ≤ C)
    (hf : ∀ᵐ x ∂domainMeasure n Ω,‖f x‖ ≤ M)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ Ω) :
    let T := nativeLowerTruncation u κ
    let q : DerivLp n ∞ Ω := testFunctionLpTop η
    let d (i : Fin n) : DerivLp n ∞ Ω := partialTestFunctionLpTop η i
    let e (i : Fin n) : DerivLp n ∞ Ω := partialTestFunctionLpTop
      (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η) k
    α^2*(∑ i : Fin n,‖(q • wkpCoordinateCLM (singleDerivIndex n i) T : DerivLp n 2 Ω)‖^2) ≤
      (4*C^2*(∑ i : Fin n,‖d i‖)^2+
        2*α*(M*(κ+1)*‖q‖^2+2*C*(κ+1)*
          (‖d k‖*(∑ i : Fin n,‖d i‖)+‖q‖*(∑ i : Fin n,‖e i‖)+
            ‖β‖*‖q‖*(∑ i : Fin n,‖d i‖))))*
        (domainMeasure n Ω).real {x | wkpBaseCoordinateCLM u x < κ} := by
  obtain ⟨g,hg,heq⟩ := native_negative_part_actual_single_equation A f u hu κ η hη
  let T := nativeLowerTruncation u κ
  let q : DerivLp n ∞ Ω := testFunctionLpTop η
  let d (i : Fin n) : DerivLp n ∞ Ω := partialTestFunctionLpTop η i
  let e (i : Fin n) : DerivLp n ∞ Ω := partialTestFunctionLpTop
    (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η) k
  let t := wkpBaseCoordinateCLM T
  let X (i : Fin n) : DerivLp n 2 Ω := q • wkpCoordinateCLM (singleDerivIndex n i) T
  let Y (i : Fin n) : DerivLp n 2 Ω := d i • t
  let G : PiLp 2 (fun _ : Fin n => DerivLp n 2 Ω) := WithLp.toLp 2 X
  let D : ℝ := ∑ i : Fin n,‖d i‖
  let K : ℝ := ‖d k‖*D+‖q‖*(∑ i : Fin n,‖e i‖)+‖β‖*‖q‖*D
  let μE := (domainMeasure n Ω).real {x | wkpBaseCoordinateCLM u x < κ}
  let m : ℝ := μE^(1/2 : ℝ)
  let v : H¹₀(Ω) := cutoffH1ToH10 hΩ.isOpen (squaredCutoff η)
    ((tsupport_squaredCutoff_subset η).trans hη) T
  have hμE : 0 ≤ μE := measureReal_nonneg
  have hm : 0 ≤ m := Real.rpow_nonneg hμE _
  have hHeight : 0 ≤ κ+1 := by linarith
  have hD : 0 ≤ D := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hhalf : m*m=μE := by dsimp [m]; rw [← sq,← Real.sqrt_eq_rpow,Real.sq_sqrt hμE]
  have hSqM : m^2=μE := by simpa only [pow_two] using hhalf
  have hGs : (∑ i : Fin n,‖X i‖^2)=‖G‖^2 := (PiLp.norm_sq_eq_of_L2 _ G).symm
  have hXk : ‖X k‖ ≤ ‖G‖ := PiLp.norm_apply_le G k
  have hTail := native_lower_tail_norm_of_lower_bound u κ hκ hlower
  have hgBound := native_negative_restricted_load_norm_le u f g κ M hM hf hg
  have hBalance := native_cutoff_matrix_energy_balance_of_single_equation A g T η hη heq
  change nativeMatrixBilinear A X X+2*nativeMatrixBilinear A X Y=loadFunctional g v at hBalance
  have hPrincipal := aeUniformlyElliptic_energy_le A hA X
  change α*(∑ i : Fin n,⟪X i,X i⟫_ℝ) ≤ nativeMatrixBilinear A X X at hPrincipal
  simp only [real_inner_self_eq_norm_sq,hGs] at hPrincipal
  have hCross := native_negative_tail_primitive_cross_bound A u κ H β k hRow C hC hH η hη
  change |nativeMatrixBilinear A X Y| ≤ C*m*D*‖X k‖+C*m*‖t‖*K at hCross
  have hCrossBudget : |nativeMatrixBilinear A X Y| ≤ C*m*D*‖G‖+C*(κ+1)*μE*K := by
    apply hCross.trans
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left hXk (by positivity)
    · calc
        C*m*‖t‖*K ≤ C*m*((κ+1)*m)*K := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hTail.1 (mul_nonneg hC hm)) hK
        _ = C*(κ+1)*(m*m)*K := by ring
        _ = _ := by rw [hhalf]
  have hvbase : baseCoordCLM v=q • (q • t) := by
    rw [baseCoordCLM_cutoffH1ToH10]
    change testFunctionLpTop (Ω := Ω) (TestFunction.mul η η) • t=_
    rw [testFunctionLpTop_mul,lpSMul_top_top_two_assoc]
  have hqbase : ‖baseCoordCLM v‖ ≤ ‖q‖^2*‖t‖ := by
    rw [hvbase,sq,mul_assoc]
    exact (Lp.norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_left (Lp.norm_smul_le _ _) (norm_nonneg _))
  have hLoad : loadFunctional g v ≤ ‖g‖*‖q‖^2*‖t‖ := by
    exact (le_abs_self _).trans ((abs_real_inner_le_norm g (baseCoordCLM v)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hqbase (norm_nonneg _)))
  have hLoadBudget : loadFunctional g v ≤ M*(κ+1)*‖q‖^2*μE := by
    apply hLoad.trans
    calc
      ‖g‖*‖q‖^2*‖t‖ ≤ (M*m)*‖q‖^2*((κ+1)*m) := by
        gcongr <;> first | exact hgBound | exact hTail.1
      _ = M*(κ+1)*‖q‖^2*(m*m) := by ring
      _ = _ := by rw [hhalf]
  let F : ℝ := M*(κ+1)*‖q‖^2+2*C*(κ+1)*K
  have hIneq : α*‖G‖^2 ≤ 2*C*m*D*‖G‖+μE*F := by
    have hNeg := neg_le_abs (nativeMatrixBilinear A X Y)
    dsimp [F]
    nlinarith only [hPrincipal,hBalance,hNeg,hCrossBudget,hLoadBudget]
  have hIneqα := mul_le_mul_of_nonneg_left hIneq hA.1.le
  have hSquare := sq_nonneg (α*‖G‖-2*C*m*D)
  have hResult : α^2*‖G‖^2 ≤ 4*C^2*m^2*D^2+2*α*μE*F := by
    nlinarith only [hIneqα,hSquare]
  calc
    α^2*(∑ i : Fin n,‖X i‖^2)=α^2*‖G‖^2 := by rw [hGs]
    _ ≤ 4*C^2*m^2*D^2+2*α*μE*F := hResult
    _ = (4*C^2*D^2+2*α*F)*μE := by rw [hSqM]; ring


end WeightedCalderon.CriticalRegularity
