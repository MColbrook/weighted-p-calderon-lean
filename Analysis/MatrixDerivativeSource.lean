module

public import UniformLocalSource
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! Genuine H^{-1} derivative loads and their constructed matrix Dirichlet
source operator. The load is literally W ↦ -inner(q,partial_i W), built as a
bounded continuous linear map from actual L2 data. Actual Lax-Milgram supplies
the inverse and all-H10 identity; no negative-Sobolev inverse or norm bound is
a certificate. This is the derivative-test estimate route for true harmonic
distributions. AI-author Codex AI; reuses PDEAtlas Team
Lax-Milgram and native coordinates plus Mathlib Riesz/CLM norms (Apache-2.0). -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open MeasureTheory Set
open SobolevSpace.GraphSpace PDE.Analysis.Variational
open scoped ENNReal Sobolev InnerProductSpace

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 def matrixDerivativeLoad (Ω : Set E) (i : Fin n) :
    DerivLp n 2 Ω →L[ℝ] StrongDual ℝ (H¹₀(Ω)) := by
  let D := derivCoordCLM (n := n) (Ω := Ω) i
  let L : DerivLp n 2 Ω →ₗ[ℝ] StrongDual ℝ (H¹₀(Ω)) :=
    { toFun := fun q => -((InnerProductSpace.toDual ℝ (DerivLp n 2 Ω)) q).comp D
      map_add' := by
        intro q r
        ext W
        change -((InnerProductSpace.toDual ℝ (DerivLp n 2 Ω)) (q+r)) (D W) =
          -((InnerProductSpace.toDual ℝ (DerivLp n 2 Ω)) q) (D W) +
          -((InnerProductSpace.toDual ℝ (DerivLp n 2 Ω)) r) (D W)
        simp only [map_add,ContinuousLinearMap.add_apply]
        ring
      map_smul' := by
        intro r q
        ext W
        change -((InnerProductSpace.toDual ℝ (DerivLp n 2 Ω)) (r • q)) (D W) =
          r * (-((InnerProductSpace.toDual ℝ (DerivLp n 2 Ω)) q) (D W))
        simp only [map_smul,ContinuousLinearMap.smul_apply,RingHom.id_apply,smul_eq_mul]
        ring }
  exact L.mkContinuous ‖D‖ (fun q => by
    change ‖-((InnerProductSpace.toDual ℝ (DerivLp n 2 Ω)) q).comp D‖ ≤ ‖D‖*‖q‖
    rw [norm_neg]
    calc
      _ ≤ ‖(InnerProductSpace.toDual ℝ (DerivLp n 2 Ω)) q‖ * ‖D‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖D‖*‖q‖ := by rw [(InnerProductSpace.toDual ℝ _).norm_map,mul_comm])

 theorem matrixDerivativeLoad_apply (Ω : Set E) (i : Fin n)
    (q : DerivLp n 2 Ω) (W : H¹₀(Ω)) :
    matrixDerivativeLoad Ω i q W = -⟪q,derivCoordCLM i W⟫_ℝ := by
  change -((InnerProductSpace.toDual ℝ (DerivLp n 2 Ω)) q) (derivCoordCLM i W) = _
  rw [InnerProductSpace.toDual_apply_apply]

 def matrixDerivativeSource (Ω : Set E) (hn : 0 < n)
    (hΩb : Bornology.IsBounded Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ}
    (hA : AEUniformlyElliptic A α) (i : Fin n) :
    DerivLp n 2 Ω →L[ℝ] H¹₀(Ω) :=
  (solveCLM (V := H¹₀(Ω)) (variableCoeffForm (multiplicationCoefficientOperator A))
    (variableCoeffForm_isCoercive hn hΩb (multiplicationCoefficientOperator A)
      (integratedElliptic_multiplication_of_ae A hA))).comp (matrixDerivativeLoad Ω i)

 theorem matrixDerivativeSource_weak (Ω : Set E) (hn : 0 < n)
    (hΩb : Bornology.IsBounded Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ}
    (hA : AEUniformlyElliptic A α) (i : Fin n) (q : DerivLp n 2 Ω) (W : H¹₀(Ω)) :
    variableCoeffForm (multiplicationCoefficientOperator A)
      (matrixDerivativeSource Ω hn hΩb A hA i q) W = -⟪q,derivCoordCLM i W⟫_ℝ := by
  let B := variableCoeffForm (multiplicationCoefficientOperator A)
  let hc := variableCoeffForm_isCoercive hn hΩb (multiplicationCoefficientOperator A)
    (integratedElliptic_multiplication_of_ae A hA)
  change B (solveCLM (V := H¹₀(Ω)) B hc (matrixDerivativeLoad Ω i q)) W = _
  simpa only [solveCLM_apply,matrixDerivativeLoad_apply] using
    solve.isWeakSolution B hc (matrixDerivativeLoad Ω i q) W

 theorem matrixDerivativeSource_bound (Ω : Set E) (hn : 0 < n)
    (hΩb : Bornology.IsBounded Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ}
    (hA : AEUniformlyElliptic A α) (i : Fin n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : DerivLp n 2 Ω,
      ‖matrixDerivativeSource Ω hn hΩb A hA i q‖ ≤ B*‖q‖ :=
  ⟨‖matrixDerivativeSource Ω hn hΩb A hA i‖,norm_nonneg _,
    (matrixDerivativeSource Ω hn hΩb A hA i).le_opNorm⟩


end WeightedCalderon.DistributionRegularity
end
