module

public import MatrixDerivativeSource
public import NativeDerivativeTest

/-! True derivative-test source inverse action and its H1 norm estimate in the
UNDifferentiated test's L2 norm. All-H10 IBP and actual source uniqueness identify
the original L2-source solve with the constructed derivative dual-load solve.
No bound of a test derivative by its value norm is asserted or used.
AI-author Codex AI; native PDEAtlas Lax-Milgram/IBP and
Mathlib exact test inclusion/Lp identities retain their attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 theorem matrixSource_derivativeTest_eq
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α) (i : Fin n) (φ : 𝓓(Ω,ℝ)) :
    matrixDirichletSource hn hΩb A hA (nativeCoordinateSource Ω i φ) =
      matrixDerivativeSource (Ω : Set E) hn hΩb A hA i
        (nativeCompactTestSource (Ω : Set E) (globalizeNativeTest φ)) := by
  symm
  apply matrixDirichletSource_unique hn hΩb A hA _ _
  intro W
  rw [matrixDerivativeSource_weak,nativeCoordinateSource_load]

 theorem nativeCoordinateTest_enlarge {O Ω : Opens E}
    (h : O ≤ Ω) (i : Fin n) (φ : 𝓓(O,ℝ)) :
    enlargeNativeTest h (nativeCoordinateTest i φ) =
      nativeCoordinateTest i (enlargeNativeTest h φ) := by
  ext x
  change nativeCoordinateTest i φ x = nativeCoordinateTest i (enlargeNativeTest h φ) x
  rw [nativeCoordinateTest_apply,nativeCoordinateTest_apply]
  rfl

 theorem exists_matrixSource_derivativeTest_bound
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α) (i : Fin n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (O : Opens E) (h : O ≤ Ω) (φ : 𝓓(O,ℝ)),
      ‖matrixDirichletSource hn hΩb A hA
        (nativeCompactTestSource (Ω : Set E) (globalizeNativeTest (nativeCoordinateTest i φ)))‖ ≤
          B*‖TauCeti.testFunctionLp (mu := volume) 2 φ‖ := by
  obtain ⟨B,hB,hbound⟩ := matrixDerivativeSource_bound (Ω : Set E) hn hΩb A hA i
  refine ⟨B,hB,?_⟩
  intro O h φ
  let ψ := enlargeNativeTest h φ
  have hq : nativeCompactTestSource (Ω : Set E) (globalizeNativeTest ψ) =
      nativeCompactTestSource (Ω : Set E) (globalizeNativeTest φ) := by
    congr 1
  have hd : nativeCoordinateSource Ω i ψ = nativeCompactTestSource (Ω : Set E)
      (globalizeNativeTest (nativeCoordinateTest i φ)) := by
    unfold nativeCoordinateSource
    congr 1
  rw [← hd,matrixSource_derivativeTest_eq]
  have hb := hbound (nativeCompactTestSource (Ω : Set E) (globalizeNativeTest ψ))
  rw [hq,nativeCompactTestSource_norm_nativeTest O Ω h φ] at hb
  exact hb


end WeightedCalderon.DistributionRegularity
end
