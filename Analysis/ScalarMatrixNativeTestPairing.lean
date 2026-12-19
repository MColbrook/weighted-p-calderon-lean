module
public import ScalarMatrixCompactAdjoint
public import ScalarMatrixGermLocality
public import SmoothMatrixTests
import Mathlib.Tactic

/-! Literal agreement of the scalar negative-divergence formula and the genuine
native matrix test, including actual ofFun test action and point-source action.
No normalization or weak equation is a certificate.
New assembly: Codex AI; earlier attributed operator and
Mathlib Apache-2.0 distribution tools are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem scalarMatrixNegativeDivergence_eq_native_matrix_test
    (Ω : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j,ContDiff ℝ ∞ (a i j)) (phi : 𝓓(Ω,ℝ)) (x : E) :
    scalarMatrixNegativeDivergence a phi x = matrixTestOperator a ha Ω phi x := by
  change scalarMatrixNegativeDivergence a phi x = -CalderonN.Elliptic.Lop a phi x
  exact scalarMatrixNegativeDivergence_eq_negative_row_divergence a ha phi phi.contDiff x

theorem ofFun_scalar_matrix_test_action
    (Ω : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j,ContDiff ℝ ∞ (a i j)) (f : E → ℝ)
    (hf : LocallyIntegrableOn f (Ω : Set E)) (phi : 𝓓(Ω,ℝ)) :
    Distribution.ofFun Ω f (volume.restrict (Ω : Set E)) ⊤
      (matrixTestOperator a ha Ω phi) =
      ∫ x,f x * scalarMatrixNegativeDivergence a phi x := by
  have hfr : LocallyIntegrableOn f (Ω : Set E) (volume.restrict (Ω : Set E)) :=
    hf.mono_measure Measure.restrict_le_self
  rw [Distribution.ofFun_apply hfr]
  have hOn : (∫ x,(matrixTestOperator a ha Ω phi) x • f x
      ∂volume.restrict (Ω : Set E)) =
      ∫ x in (Ω : Set E),f x * scalarMatrixNegativeDivergence a phi x := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only
      rw [← scalarMatrixNegativeDivergence_eq_native_matrix_test]
      simp only [smul_eq_mul,mul_comm]
  rw [hOn]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [scalarMatrixNegativeDivergence_zero_off_tsupport a phi x
    (fun h => hx (phi.tsupport_subset h)),mul_zero]

theorem ofFun_matrix_point_source_action
    (Ω : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j,ContDiff ℝ ∞ (a i j)) (q : E) (P F : E → ℝ)
    (hP : LocallyIntegrableOn P (Ω : Set E))
    (hPoint : ∀ phi : E → ℝ,ContDiff ℝ ∞ phi → HasCompactSupport phi →
      tsupport phi ⊆ (Ω : Set E) →
      (∫ x,P x * scalarMatrixNegativeDivergence a phi x) =
        phi q + ∫ x,F x * phi x ∂volume.restrict (Ω : Set E))
    (phi : 𝓓(Ω,ℝ)) :
    Distribution.ofFun Ω P (volume.restrict (Ω : Set E)) ⊤
      (matrixTestOperator a ha Ω phi) =
      phi q + ∫ x,F x * phi x ∂volume.restrict (Ω : Set E) := by
  exact (ofFun_scalar_matrix_test_action Ω a ha P hP phi).trans
    (hPoint phi phi.contDiff phi.hasCompactSupport phi.tsupport_subset)

end WeightedCalderon.DistributionRegularity
