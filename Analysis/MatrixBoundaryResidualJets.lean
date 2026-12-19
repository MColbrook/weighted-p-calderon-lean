module
public import MatrixGlobalBoundaryWordEvaluation
public import Proof.CalderonN.ProductDerivativeWords

/-! ALL standard Frechet-jet bounds for the actual zero-Dirichlet source
solve up to the whole smooth boundary. The finite coordinate expansion
turns constructed bounded word readouts into a genuine multilinear norm
bound, with ONE constant before all actual forcings and representatives.
No jet or residual estimate is an input.
Codex AI. The finite coordinate norm proof adapts
MatrixInteriorJets (Codex AI), itself attributed to
OpenAICalderon Proof/CalderonN/ClassicalInteriorJets.lean,
606ebcb3305a1780744151f8455e6ab81243e8fc, BSD-3-Clause,
Copyright (c) 2026 Catalin I. Carstea and Lauri Oksanen.
PDEAtlas coordinate derivative calculus and Mathlib multilinear norms reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set MeasureTheory
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open CalderonN
open scoped ContDiff Sobolev ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem boundary_norm_multilinear_le_sum_coordinate {n k : ℕ}
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin k => Space n) ℝ)
    (C : (Fin k → Fin n) → ℝ) (hC : ∀ q, 0 ≤ C q)
    (hF : ∀ q, |F (fun j => EuclideanSpace.single (q j) (1 : ℝ))| ≤ C q) :
    ‖F‖ ≤ ∑ q, C q := by
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun q _ => hC q)
  intro v
  let B := EuclideanSpace.basisFun (Fin n) ℝ
  let t (q : Fin k → Fin n) := ∏ j, B.repr (v j) (q j)
  have hv : v = fun j => ∑ i, B.repr (v j) i • B i :=
    funext fun j => (B.sum_repr (v j)).symm
  have hE : F v = ∑ q : Fin k → Fin n,
      t q * F (fun j => EuclideanSpace.single (q j) (1 : ℝ)) := by
    rw [hv,F.map_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [F.map_smul_univ,smul_eq_mul]
    simp only [t,B,EuclideanSpace.basisFun_apply]
  have hT (q : Fin k → Fin n) : |t q| ≤ ∏ j, ‖v j‖ := by
    unfold t
    rw [Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun j _ => abs_nonneg ((B.repr (v j)) (q j)))
      (fun j _ => ?_)
    rw [show B.repr (v j) (q j) = (v j) (q j) from rfl,← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ _
  rw [Real.norm_eq_abs,hE,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [abs_mul,mul_comm (C q)]
  exact mul_le_mul (hT q) (hF q) (abs_nonneg _)
    (Finset.prod_nonneg fun j _ => norm_nonneg _)

private theorem boundary_directionalWord_map_single {n : ℕ}
    (w : List (Fin n)) (f : Space n → ℝ) :
    directionalWord (w.map (fun i => EuclideanSpace.single i (1 : ℝ))) f =
      PDE.iteratedPartialDeriv w f := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.map_cons,directionalWord,PDE.iteratedPartialDeriv,ih]
    rfl

theorem exists_matrixDirichletSource_boundary_jet_bound {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    {α : ℝ} (hA : AEUniformlyElliptic A α)
    (a : Fin (m+1) → Fin (m+1) → Space (m+1) → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hArep : ∀ i j, (A i j : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] a i j)
    (hElliptic : ∀ x∈(D.carrier : Set (Space (m+1))),
      MatrixEllipticLowerBound (fun i j => a i j x) α)
    (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : WkpSpaceOn (m+1) (k+(m+1)+1) 2
          (D.carrier : Set (Space (m+1)))) (v : Space (m+1) → ℝ),
        ContDiff ℝ ∞ v →
        v =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          (wkpBaseCoordinateCLM
            (matrixDirichletSource (by omega) D.bounded A hA
              (wkpBaseCoordinateCLM F)).val : Space (m+1) → ℝ) →
        ∀ x∈closure (D.carrier : Set (Space (m+1))),
          ‖iteratedFDeriv ℝ k v x‖ ≤ C * ‖F‖ := by
  have hwords (q : Fin k → Fin (m+1)) :
      ∃ (J : Space (m+1) →
          (WkpSpaceOn (m+1) (k+(m+1)+1) 2
            (D.carrier : Set (Space (m+1))) →L[ℝ] ℝ)) (C : ℝ),
        0 < C ∧ (∀ x, ‖J x‖ ≤ C) ∧
        ∀ (F : WkpSpaceOn (m+1) (k+(m+1)+1) 2
            (D.carrier : Set (Space (m+1)))) (v : Space (m+1) → ℝ),
          ContDiff ℝ ∞ v →
          v =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
            (wkpBaseCoordinateCLM
              (matrixDirichletSource (by omega) D.bounded A hA
                (wkpBaseCoordinateCLM F)).val : Space (m+1) → ℝ) →
          ∀ x∈closure (D.carrier : Set (Space (m+1))),
            J x F = PDE.iteratedPartialDeriv (List.ofFn q) v x := by
    have h := exists_matrixDirichletSource_boundary_word_evaluation
      D A hA a ha hArep hElliptic (List.ofFn q)
    rw [List.length_ofFn] at h
    exact h
  choose J C hC hJ hEval using hwords
  let B := (∑ q : Fin k → Fin (m+1), C q) + 1
  have hsum : 0 ≤ ∑ q : Fin k → Fin (m+1), C q :=
    Finset.sum_nonneg fun q _ => (hC q).le
  refine ⟨B,by dsimp [B]; linarith,?_⟩
  intro F v hv hrep x hx
  have hc : ‖iteratedFDeriv ℝ k v x‖ ≤
      ∑ q : Fin k → Fin (m+1), C q * ‖F‖ := by
    apply boundary_norm_multilinear_le_sum_coordinate _
      (fun q => C q * ‖F‖) (fun q => mul_nonneg (hC q).le (norm_nonneg _))
    intro q
    rw [← directionalWord_ofFn_eq_iteratedFDeriv hv]
    change |directionalWord (List.ofFn
      ((fun i => EuclideanSpace.single i (1 : ℝ)) ∘ q)) v x| ≤ _
    rw [← List.map_ofFn,boundary_directionalWord_map_single,
      ← hEval q F v hv hrep x hx,← Real.norm_eq_abs]
    exact ((J q x).le_opNorm F).trans
      (mul_le_mul_of_nonneg_right (hJ q x) (norm_nonneg F))
  apply hc.trans
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (norm_nonneg F)

end WeightedCalderon.DistributionRegularity
