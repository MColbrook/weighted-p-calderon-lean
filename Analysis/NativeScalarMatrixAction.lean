module
public import ScalarMatrixNativeTestPairing
public import NativeLocalMatrixOperatorCLM
import Mathlib.Tactic

/-! Literal global integral actions and support of the genuine native scalar
matrix operator. Codex AI; earlier attributed native tools reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem native_ofFun_action_eq_global_integral
    (Ω : Opens E) (f : E → ℝ)
    (hf : LocallyIntegrableOn f (Ω : Set E)) (phi : 𝓓(Ω,ℝ)) :
    Distribution.ofFun Ω f (volume.restrict (Ω : Set E)) ⊤ phi=
      ∫ x,f x*phi x := by
  rw [Distribution.ofFun_apply (hf.mono_measure Measure.restrict_le_self)]
  change (∫ x in (Ω : Set E),phi x*f x)=_
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by
      have hz : phi x=0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx (phi.tsupport_subset h))
      rw [hz,zero_mul])]
  exact integral_congr_ae (ae_of_all _ (fun x => mul_comm _ _))

theorem native_global_matrix_function_action
    (hn : 0<n) (Ω : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j,ContDiff ℝ ∞ (a i j))
    (f : E → ℝ) (hf : LocallyIntegrableOn f (Ω : Set E))
    (phi : 𝓓(Ω,ℝ)) :
    Distribution.ofFun Ω f (volume.restrict (Ω : Set E)) ⊤
      (nativeLocalMatrixOperatorCLM hn Ω a (fun i j => (ha i j).contDiffOn) phi)=
      ∫ x,f x*scalarMatrixNegativeDivergence a phi x := by
  have he : nativeLocalMatrixOperatorCLM hn Ω a (fun i j => (ha i j).contDiffOn) phi=
      matrixTestOperator a ha Ω phi := by
    ext x
    exact nativeLocalMatrixOperatorCLM_apply hn Ω a (fun i j => (ha i j).contDiffOn) phi x
  rw [he]
  exact ofFun_scalar_matrix_test_action Ω a ha f hf phi

theorem native_global_matrix_test_tsupport
    (hn : 0<n) (Ω : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j,ContDiff ℝ ∞ (a i j)) (phi : 𝓓(Ω,ℝ)) :
    tsupport (nativeLocalMatrixOperatorCLM hn Ω a
      (fun i j => (ha i j).contDiffOn) phi : E → ℝ)⊆tsupport (phi : E → ℝ) := by
  have he : (nativeLocalMatrixOperatorCLM hn Ω a
      (fun i j => (ha i j).contDiffOn) phi : E → ℝ)=
      fun x => -CalderonN.Elliptic.Lop a phi x := by
    funext x
    exact nativeLocalMatrixOperatorCLM_apply hn Ω a (fun i j => (ha i j).contDiffOn) phi x
  rw [he]
  exact matrix_negative_divergence_tsupport a phi

end WeightedCalderon.DistributionRegularity
