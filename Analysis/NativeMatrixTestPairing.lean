module

public import NativeH1TestIBP
public import MatrixFluxLpIdentities

/-! True H1/compact-test formal self-adjointness and harmonic weak equation.
Actual L2 flux/source identities, the genuine H1 weak IBP and actual coefficient
symmetry prove the test pairing. Density of the REAL H10 compact core then
turns the literal native distribution law into the actual all-H10 matrix weak
equation. Neither that equation nor any elliptic regularity is a certificate.
AI-author Codex AI; native PDEAtlas multiplication/density
and Mathlib L2/distribution calculus retain their Apache-2.0 attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
open SobolevSpace.GraphSpace

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 theorem nativeH1_matrixTest_pairing (Ω : Opens E)
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E))
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x, a i j x = a j i x)
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (u : WkpSpaceOn n 1 2 (Ω : Set E)) (φ : 𝓓(Ω,ℝ)) :
    interiorVariableCoeffForm (multiplicationCoefficientOperator A) u (nativeTestH10 Ω φ) =
      ⟪wkpBaseCoordinateCLM u,matrixOperatorSource Ω a ha φ⟫_ℝ := by
  have hsym : AESymmetricCoefficient A := by
    intro i j
    filter_upwards [hArep i j,hArep j i] with x hx hy
    rw [hx,hy]
    exact hs i j x
  have hS := symmetricCoefficientOperator_multiplication_of_ae A hsym
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n,
        ⟪multiplicationCoefficientOperator A i j (wkpCoordinateCLM (singleDerivIndex n j) u),
          nativeCoordinateSource Ω i φ⟫_ℝ := by
      rw [interiorVariableCoeffForm_apply]
      simp_rw [nativeCoordinateSource_eq_deriv_nativeTestH10]
    _ = ∑ i : Fin n, ∑ j : Fin n,
        ⟪wkpCoordinateCLM (singleDerivIndex n j) u,
          multiplicationCoefficientOperator A j i (nativeCoordinateSource Ω i φ)⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact (hS i j _ _).trans (real_inner_comm _ _)
    _ = ∑ i : Fin n, ∑ j : Fin n,
        ⟪wkpCoordinateCLM (singleDerivIndex n i) u,
          multiplicationCoefficientOperator A i j (nativeCoordinateSource Ω j φ)⟫_ℝ := by
      rw [Finset.sum_comm]
    _ = ∑ i : Fin n, ⟪wkpCoordinateCLM (singleDerivIndex n i) u,
        matrixFluxSource Ω a ha φ i⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [matrixFluxSource_eq_sum Ω A a ha hArep φ i,inner_sum]
    _ = ⟪wkpBaseCoordinateCLM u,matrixOperatorSource Ω a ha φ⟫_ℝ := by
      rw [matrixOperatorSource_eq_neg_sum,inner_neg_right,inner_sum]
      simp only [nativeH1_coordinate_test_IBP,Finset.sum_neg_distrib,neg_neg,matrixFluxSource]

 theorem nativeH1_matrixTest_integral (Ω : Opens E)
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E))
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x, a i j x = a j i x)
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (u : WkpSpaceOn n 1 2 (Ω : Set E)) (φ : 𝓓(Ω,ℝ)) :
    Integrable (fun x => wkpBaseCoordinateCLM u x * matrixTestOperator a ha Ω φ x)
      (SobolevSpace.domainMeasure n (Ω : Set E)) ∧
      (∫ x, wkpBaseCoordinateCLM u x * matrixTestOperator a ha Ω φ x
        ∂SobolevSpace.domainMeasure n (Ω : Set E)) =
          interiorVariableCoeffForm (multiplicationCoefficientOperator A) u (nativeTestH10 Ω φ) := by
  refine ⟨(Lp.memLp (wkpBaseCoordinateCLM u)).integrable_mul
    (TauCeti.memLp_testFunction (mu := volume) 2 (matrixTestOperator a ha Ω φ)),?_⟩
  have he : ⟪wkpBaseCoordinateCLM u,matrixOperatorSource Ω a ha φ⟫_ℝ =
      ∫ x, wkpBaseCoordinateCLM u x * matrixTestOperator a ha Ω φ x
        ∂SobolevSpace.domainMeasure n (Ω : Set E) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [nativeCompactTestSource_ae (Ω : Set E)
      (globalizeNativeTest (matrixTestOperator a ha Ω φ))] with x hx
    have hx' : matrixOperatorSource Ω a ha φ x = matrixTestOperator a ha Ω φ x := hx
    rw [hx']
    simp only [RCLike.inner_apply,conj_trivial,mul_comm]
  exact he.symm.trans (nativeH1_matrixTest_pairing Ω A a ha hs hArep u φ).symm

 theorem nativeH1_matrix_harmonic_of_distribution (Ω : Opens E)
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E))
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x, a i j x = a j i x)
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (u : WkpSpaceOn n 1 2 (Ω : Set E)) (T : 𝓓'(Ω,ℝ))
    (hrep : T = Distribution.ofFun Ω (wkpBaseCoordinateCLM u : E → ℝ)
      (volume.restrict (Ω : Set E)) ⊤)
    (hT : ∀ φ : 𝓓(Ω,ℝ), T (matrixTestOperator a ha Ω φ) = 0) :
    IsInteriorWeakDivergenceSolution A 0 u := by
  have hloc : LocallyIntegrableOn (wkpBaseCoordinateCLM u : E → ℝ) Ω
      (volume.restrict (Ω : Set E)) :=
    ((Lp.memLp (wkpBaseCoordinateCLM u)).locallyIntegrable (by norm_num)).locallyIntegrableOn Ω
  have hc (φ : 𝓓(Ω,ℝ)) :
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) u (nativeTestH10 Ω φ) = 0 := by
    have ht := hT φ
    rw [hrep,Distribution.ofFun_apply hloc] at ht
    have hz : (∫ x, wkpBaseCoordinateCLM u x * matrixTestOperator a ha Ω φ x
        ∂SobolevSpace.domainMeasure n (Ω : Set E)) = 0 := by
      simpa only [smul_eq_mul,mul_comm] using ht
    exact (nativeH1_matrixTest_integral Ω A a ha hs hArep u φ).2.symm.trans hz
  have hcore (φ : TestFunctionOn n (Ω : Set E)) :
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) u (testFunctionToH10 φ) = 0 := by
    let ψ : 𝓓(Ω,ℝ) := ⟨φ.1,φ.1.contDiff,φ.1.hasCompactSupport,φ.property⟩
    have he : nativeTestH10 Ω ψ = testFunctionToH10 φ := by
      unfold nativeTestH10
      congr 1
    rw [← he]
    exact hc ψ
  have hall : (interiorVariableCoeffForm (multiplicationCoefficientOperator A) u :
      H¹₀((Ω : Set E)) → ℝ) = fun _ => 0 :=
    denseRange_testFunctionToH10Linear.equalizer
      (interiorVariableCoeffForm (multiplicationCoefficientOperator A) u).continuous
      continuous_const (by funext φ; exact hcore φ)
  refine ⟨Ω.isOpen,?_⟩
  intro W
  simpa only [loadFunctional_apply,inner_zero_left] using congrFun hall W


end WeightedCalderon.DistributionRegularity
end
