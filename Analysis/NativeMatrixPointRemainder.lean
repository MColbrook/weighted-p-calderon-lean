module
public import NativeH1SourceDistribution
public import ScalarMatrixNativeTestPairing
import Mathlib.Tactic

/-! The genuine native harmonic remainder has the sign U - P + S(F).
The point laws cancel the point evaluation, and the ACTUAL weak H1 source
identity cancels the rough forcing. Neither U nor its pole is assumed L2.
New assembly: Codex AI; root's genuine H1 source distribution
identity and prior attributed native calculus are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace
open SobolevSpace.GraphSpace
open scoped ContDiff Topology ENNReal Distributions Sobolev
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def nativeMatrixPointRemainder
    (Ω : Opens E) (U : 𝓓'(Ω,ℝ)) (P : E → ℝ)
    (u : WkpSpaceOn n 1 2 (Ω : Set E)) : 𝓓'(Ω,ℝ) :=
  U - Distribution.ofFun Ω P (volume.restrict (Ω : Set E)) ⊤ +
    Distribution.ofFun Ω (wkpBaseCoordinateCLM u : E → ℝ)
      (volume.restrict (Ω : Set E)) ⊤

theorem nativeMatrixPointRemainder_harmonic
    (Ω : Opens E) (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E))
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j,ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x,a i j x = a j i x)
    (hArep : ∀ i j,(A i j : E → ℝ) =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (F : DerivLp n 2 (Ω : Set E)) (u : WkpSpaceOn n 1 2 (Ω : Set E))
    (hu : IsInteriorWeakDivergenceSolution A F u)
    (q : E) (U : 𝓓'(Ω,ℝ))
    (hU : ∀ phi : 𝓓(Ω,ℝ),U (matrixTestOperator a ha Ω phi) = phi q)
    (P : E → ℝ) (hP : LocallyIntegrableOn P (Ω : Set E))
    (hPoint : ∀ phi : E → ℝ,ContDiff ℝ ∞ phi → HasCompactSupport phi →
      tsupport phi ⊆ (Ω : Set E) →
      (∫ x,P x * scalarMatrixNegativeDivergence a phi x) =
        phi q + ∫ x,F x * phi x ∂volume.restrict (Ω : Set E)) :
    ∀ phi : 𝓓(Ω,ℝ),
      nativeMatrixPointRemainder Ω U P u (matrixTestOperator a ha Ω phi) = 0 := by
  intro phi
  have hUPhi := hU phi
  have hPPhi := ofFun_matrix_point_source_action Ω a ha q P F hP hPoint phi
  have hSPhi := nativeH1_matrix_source_distribution_action
    Ω A a ha hs hArep F u hu phi
  change U (matrixTestOperator a ha Ω phi) -
    Distribution.ofFun Ω P (volume.restrict (Ω : Set E)) ⊤
      (matrixTestOperator a ha Ω phi) +
    Distribution.ofFun Ω (wkpBaseCoordinateCLM u : E → ℝ)
      (volume.restrict (Ω : Set E)) ⊤
      (matrixTestOperator a ha Ω phi) = 0
  rw [hUPhi,hPPhi,hSPhi]
  ring

end WeightedCalderon.DistributionRegularity
