module

public import UniformLocalSource
public import CutoffCommutatorDensity

/-! A cutoff resolvent identity for the actual unshifted Dirichlet inverse.
The forcing is the literal weak Leibniz commutator, constructed in L2;
uniqueness of the genuine coercive form identifies its inverse with the
actual cutoff state. This is a preparatory identity for common-collar
comparison, and makes no smoothing or Green-kernel assertion.
Reuse: the attributed PDEAtlas cutoff/variational proofs in the imports.
New proof assembly: Codex AI. -/

@[expose] public noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ} {Ω : Set (ℝ^n)}

/-- The actual L-infinity base coordinates of a W1-infinity matrix. -/
def w1MatrixBase (A : Fin n → Fin n → W^{1,∞}(Ω)) :
    Fin n → Fin n → DerivLp n ∞ Ω :=
  fun i j => ((A i j : WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1) : DerivLp n ∞ Ω)

/-- The cutoff of the canonical inverse is the same canonical inverse of
its constructed commutator load. The final equality retains the sign of
the resolvent correction, without introducing an inverse witness. -/
theorem matrixDirichletSource_cutoff_resolvent
    (hn : 0 < n) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (A : Fin n → Fin n → W^{1,∞}(Ω)) {α : ℝ}
    (hA : AEUniformlyElliptic (w1MatrixBase A) α)
    (F : DerivLp n 2 Ω) (ρ : 𝓓((⊤ : Opens (ℝ^n)), ℝ)) :
    ∃ g : DerivLp n 2 Ω,
      (g : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω]
        cutoffCommutatorExpression A (matrixDirichletSource hn hΩb (w1MatrixBase A) hA F) F ρ ∧
      (tsupport ρ.toFun).indicator (g : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω] (g : ℝ^n → ℝ) ∧
      cutoffH10 hΩ ρ (matrixDirichletSource hn hΩb (w1MatrixBase A) hA F) =
        matrixDirichletSource hn hΩb (w1MatrixBase A) hA g ∧
      matrixDirichletSource hn hΩb (w1MatrixBase A) hA F -
          cutoffH10 hΩ ρ (matrixDirichletSource hn hΩb (w1MatrixBase A) hA F) =
        matrixDirichletSource hn hΩb (w1MatrixBase A) hA (F-g) := by
  let S := matrixDirichletSource hn hΩb (w1MatrixBase A) hA
  have hu : ∀ v : H¹₀(Ω),
      (∑ i : Fin n, ∑ j : Fin n,
        inner ℝ (((A i j : WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1) : DerivLp n ∞ Ω) •
          derivCoordCLM j (S F))
          (derivCoordCLM i (cutoffH10 hΩ ρ v))) =
        inner ℝ F (baseCoordCLM (cutoffH10 hΩ ρ v)) := by
    intro v
    simpa only [variableCoeffForm_apply, multiplicationCoefficientOperator_apply,
      loadFunctional_apply, w1MatrixBase] using
        matrixDirichletSource_weak hn hΩb (w1MatrixBase A) hA F (cutoffH10 hΩ ρ v)
  obtain ⟨g,hg,hs,hweak⟩ := exists_actual_cutoff_commutator hΩ A (S F) F ρ hu
  have hc : cutoffH10 hΩ ρ (S F) = S g := by
    apply matrixDirichletSource_unique hn hΩb (w1MatrixBase A) hA g
    exact (isWeakSolution_iff_isWeakDivergenceSolution hΩ (w1MatrixBase A) g
      (cutoffH10 hΩ ρ (S F))).mpr hweak
  refine ⟨g,hg,hs,hc,?_⟩
  change S F - cutoffH10 hΩ ρ (S F) = S (F-g)
  rw [hc,map_sub]


end WeightedCalderon.GreenSource
