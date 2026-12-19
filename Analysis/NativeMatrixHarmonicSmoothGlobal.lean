module

public import NativeMatrixHarmonicSmooth

/-! A genuine homogeneous native H1 solution has ONE smooth representative on
its entire open domain. Relatively compact ball estimates and the actual
countable local-representative gluing theorem prove this; no global Hk bound
or representative certificate is supplied. AI-author Codex AI.
PDEAtlas local representative/coherence (Apache-2.0) is reused with attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
open SobolevSpace.GraphSpace
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem nativeH1_harmonic_exists_smooth
    (Ω : Opens E) (hn : 0 < n)
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (Ω : Set E))
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (u : WkpSpaceOn n 1 2 (Ω : Set E))
    (hu : IsInteriorWeakDivergenceSolution A 0 u) :
    ∃ f : E → ℝ, ContDiffOn ℝ ∞ f (Ω : Set E) ∧
      f =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)]
        (wkpBaseCoordinateCLM u : E → ℝ) := by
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
        obtain ⟨g,hg,hgrep⟩ := nativeH1_harmonic_exists_smooth_on
          Ω hn A hA a ha hArep u hu V Metric.isOpen_ball hVc hVΩ
        exact ⟨V,Metric.isOpen_ball,Metric.mem_ball_self (by linarith),
          subset_closure.trans hVΩ,g,hg,hgrep⟩)
  exact ⟨f,fun x hx => (hf x hx).contDiffWithinAt,hrep⟩

end WeightedCalderon.DistributionRegularity
end
