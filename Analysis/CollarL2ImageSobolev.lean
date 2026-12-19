module
public import CollarL2ImageReconstruction
public import MatrixCollarSobolevOperator

/-! Genuine all-order boundary Sobolev operators on the closure of the
ACTUAL L2 value image of a homogeneous zero-trace family. The H10 reading
is constructed by the proved same-value Caccioppoli estimate and dense
extension. Its real weak equation is preserved by continuity; the
actual smooth-SPD boundary bootstrap and injective Banach lift then
construct every higher graph operator. No higher-regularity or point
readout certificate is supplied. Imported proofs retain attribution;
new assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

 theorem actual_homogeneous_L2_image_all_order_operators
    {m : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G)
    (R : X →L[ℝ] H¹₀((D.carrier : Set (Space (m+1)))))
    (V : Set (Space (m+1)))
    (hR : ∀ z : X,∀ σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      tsupport σ.toFun ⊆ V → ∀ v : H¹₀((D.carrier : Set (Space (m+1)))),
      variableCoeffForm (multiplicationCoefficientOperator
        (w1MatrixBase (globalSmoothTensorGraph D G hG 1))) (R z)
        (cutoffH10 D.carrier.isOpen σ v) = 0)
    (η : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hηV : tsupport η.toFun ⊆ V)
    (W : Set (Space (m+1))) (hW : IsOpen W) (hηone : EqOn η.toFun (fun _ => 1) W) :
    let L := baseCoordCLM.comp R
    ∀ (q : ℕ) (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)),tsupport ψ.toFun ⊆ W →
      ∃ A : (readoutRangeClosure L).toSubmodule →L[ℝ]
          W^{q,2}((D.carrier : Set (Space (m+1)))),
        (∀ z,wkpBaseCoordinateCLM (A z) =
          mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ) z.val) ∧
        ∃ B : ℝ,0 < B ∧ ∀ z,‖A z‖ ≤ B*‖z‖ := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  let L : X →L[ℝ] DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) := baseCoordCLM.comp R
  obtain ⟨α,hA⟩ := globalSmoothTensorGraph_exists_uniformlyElliptic D G hG 1
  obtain ⟨J,hJ,hbase,hPDE⟩ := exists_actual_homogeneous_L2_image_H10_readout
    D.carrier.isOpen (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA R V hR η hηV
  dsimp only
  intro q ψ hψ
  let B0 : (readoutRangeClosure L).toSubmodule →L[ℝ]
      DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) :=
    (baseCoordCLM.comp (cutoffH10 D.carrier.isOpen ψ)).comp J
  have hB0 (z : (readoutRangeClosure L).toSubmodule) :
      B0 z = mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ) z.val := by
    refine (readoutDenseMap_denseRange L).induction ?_ ?_ z
    · rintro _ ⟨w,rfl⟩
      change baseCoordCLM (cutoffH10 D.carrier.isOpen ψ (J (readoutDenseMap L w))) = _
      rw [hJ,cutoffH10_nested_of_eq_one D.carrier.isOpen η ψ
        (fun x hx => hηone (hψ hx)),baseCoordCLM_cutoffH10]
      rfl
    · exact isClosed_eq (by fun_prop) (by fun_prop)
  obtain ⟨A,hAA⟩ := ContinuousLinearMap.exists_lift_of_injective
    (wkpBaseCoordinateCLM (m := q) (p := 2) (Ω := (D.carrier : Set (Space (m+1))))) B0
    (wkpBaseCoordinateCLM_injective D.carrier.isOpen) (fun z =>
      smoothMatrix_homogeneous_collar_all_orders D G hG W hW (J z)
        (fun σ hσ v => hPDE W hW hηone z σ hσ v) q ψ hψ)
  refine ⟨A,?_,‖A‖+1,by positivity,?_⟩
  · intro z
    exact (DFunLike.congr_fun hAA z).trans (hB0 z)
  · intro z
    exact (A.le_opNorm z).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)) (norm_nonneg z))

end WeightedCalderon.GreenSource
