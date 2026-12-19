module
public import NativeMatrixTestPairing

/-! Actual native compact-test inverse for an arbitrary symmetric smooth
matrix with a genuine AE L-infinity graph and ellipticity. The actual
H1 compact-test IBP holds against every native H01 state. Symmetry and
coercive uniqueness therefore identify the SAME native source inverse.
Codex AI, reusing attributed NativeMatrixTestPairing
and UniformLocalSource. No inverse-action certificate is supplied. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource WeightedCalderon.WeakProblem
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions ContDiff
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem nativeMatrixSource_compact_test_inverse
    (Ω : Opens (Space n)) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set (Space n)))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set (Space n)))
    (a : Fin n → Fin n → Space n → ℝ) (ha : ∀ i j,ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x,a i j x=a j i x)
    (hArep : ∀ i j,(A i j : Space n → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set (Space n))] a i j)
    {α : ℝ} (hA : AEUniformlyElliptic A α) (φ : 𝓓(Ω,ℝ)) :
    matrixDirichletSource hn hΩb A hA (matrixOperatorSource Ω a ha φ)=
      nativeTestH10 Ω φ := by
  have hsym : AESymmetricCoefficient A := by
    intro i j
    filter_upwards [hArep i j,hArep j i] with x hij hji
    rw [hij,hji]
    exact hs i j x
  have hS := symmetricCoefficientOperator_multiplication_of_ae A hsym
  apply (matrixDirichletSource_unique hn hΩb A hA
    (matrixOperatorSource Ω a ha φ) (nativeTestH10 Ω φ) ?_).symm
  intro W
  calc
    _ = variableCoeffForm (multiplicationCoefficientOperator A) W
        (nativeTestH10 Ω φ) := variableCoeffForm_symm hS _ _
    _ = ⟪wkpBaseCoordinateCLM W.val,matrixOperatorSource Ω a ha φ⟫_ℝ := by
      change interiorVariableCoeffForm (multiplicationCoefficientOperator A) W.val
        (nativeTestH10 Ω φ)=_
      exact nativeH1_matrixTest_pairing Ω A a ha hs hArep W.val φ
    _ = loadFunctional (matrixOperatorSource Ω a ha φ) W := by
      rw [loadFunctional_apply,real_inner_comm]
      rfl

theorem nativeMatrixSource_compact_test_base_ae
    (Ω : Opens (Space n)) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set (Space n)))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set (Space n)))
    (a : Fin n → Fin n → Space n → ℝ) (ha : ∀ i j,ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x,a i j x=a j i x)
    (hArep : ∀ i j,(A i j : Space n → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set (Space n))] a i j)
    {α : ℝ} (hA : AEUniformlyElliptic A α) (φ : 𝓓(Ω,ℝ)) :
    (baseCoordCLM (matrixDirichletSource hn hΩb A hA
      (matrixOperatorSource Ω a ha φ)) : Space n → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set (Space n))] φ := by
  rw [nativeMatrixSource_compact_test_inverse Ω hn hΩb A a ha hs hArep hA φ]
  exact baseCoordCLM_testFunction_apply_ae
    (⟨globalizeNativeTest φ,φ.tsupport_subset⟩ :
      TestFunctionOn n (Ω : Set (Space n)))

end WeightedCalderon.DistributionRegularity
