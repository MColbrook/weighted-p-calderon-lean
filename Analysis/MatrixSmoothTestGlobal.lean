module

public import MatrixSourceSmoothTest
public import NativeMatrixHarmonicSmoothGlobal

/-! The ACTUAL matrix Dirichlet inverse of a true global compact smooth test
has ONE smooth reading on its entire open source domain, including the forcing
support. Genuine local smooth-source estimates and countable representative
gluing prove the conclusion. No reading or global higher norm is supplied.
Codex AI, adapting the separately attributed relatively-compact
ball gluing proof of NativeMatrixHarmonicSmoothGlobal by Codex AI.
PDEAtlas higher regularity/Morrey/coherence and Mathlib topology are Apache-2.0. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
open SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem matrixSource_exists_smooth_test_global
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (Ω : Set E))
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (φ : 𝓓((⊤ : Opens E),ℝ)) :
    ∃ f : E → ℝ, ContDiffOn ℝ ∞ f (Ω : Set E) ∧
      f =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)]
        (wkpBaseCoordinateCLM
          ((matrixDirichletSource hn hΩb A hA
            (nativeCompactTestSource (Ω : Set E) φ)).val) : E → ℝ) := by
  let u := (matrixDirichletSource hn hΩb A hA
    (nativeCompactTestSource (Ω : Set E) φ)).val
  obtain ⟨f,hf,hrep⟩ :=
    MeasureTheory.exists_contDiffAt_ae_eq_of_locally (𝕜 := ℝ) (μ := volume)
      (k := ∞) (Ω := (Ω : Set E))
      (f := (wkpBaseCoordinateCLM u : E → ℝ)) (by
        intro x hx
        obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
        let V := Metric.ball x (r/2)
        have hcl : closure V ⊆ Metric.closedBall x (r/2) :=
          closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
        have hVc : IsCompact (closure V) :=
          (isCompact_closedBall x (r/2)).of_isClosed_subset isClosed_closure hcl
        have hVΩ : closure V ⊆ (Ω : Set E) :=
          hcl.trans ((Metric.closedBall_subset_ball (by linarith)).trans hball)
        obtain ⟨g,hg,hgrep⟩ := matrixSource_exists_smooth_test
          Ω hn hΩb A hA a ha hArep V Metric.isOpen_ball hVc hVΩ φ
        exact ⟨V,Metric.isOpen_ball,Metric.mem_ball_self (by linarith),
          subset_closure.trans hVΩ,g,hg,hgrep⟩)
  exact ⟨f,fun x hx => (hf x hx).contDiffWithinAt,hrep⟩

end WeightedCalderon.DistributionRegularity
end
