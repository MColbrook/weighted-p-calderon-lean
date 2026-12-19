module

public import CompactTestSources

/-! Inclusion of genuine compact smooth tests from an actual open
regular region into the physical domain, with their actual physical L2
source classes. Values are the same global test function and the proved
support remains inside the larger domain. No PDE or reading is assumed.
New proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal Sobolev Topology

variable {n : ℕ}

 def openTestInclusion (Ω U : TopologicalSpace.Opens (Space n))
    (hUΩ : (U : Set (Space n)) ⊆ (Ω : Set (Space n))) : SmoothTest U →ₗ[ℝ] SmoothTest Ω where
  toFun φ := ⟨φ,φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset.trans hUΩ⟩
  map_add' φ ψ := by apply TestFunction.ext;intro x;rfl
  map_smul' t φ := by apply TestFunction.ext;intro x;rfl

 def regularTestSource (Ω U : TopologicalSpace.Opens (Space n))
    (hΩb : Bornology.IsBounded (Ω : Set (Space n)))
    (hUΩ : (U : Set (Space n)) ⊆ (Ω : Set (Space n))) :
    SmoothTest U →ₗ[ℝ] DerivLp n 2 (Ω : Set (Space n)) :=
  (compactTestSource Ω hΩb).comp (openTestInclusion Ω U hUΩ)

 theorem regularTestSource_ae (Ω U : TopologicalSpace.Opens (Space n))
    (hΩb : Bornology.IsBounded (Ω : Set (Space n)))
    (hUΩ : (U : Set (Space n)) ⊆ (Ω : Set (Space n))) (φ : SmoothTest U) :
    (regularTestSource Ω U hΩb hUΩ φ : Space n → ℝ) =ᵐ[domainMeasure Ω] φ :=
  compactTestSource_ae Ω hΩb (openTestInclusion Ω U hUΩ φ)

end WeightedCalderon.GreenSource
end
