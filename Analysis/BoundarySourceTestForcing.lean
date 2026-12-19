module

public import RegularTestSources
public import LocalTestForcing

/-! True global smooth compact negative DJ divergence and its genuine
ambient L2 source class. The regular region is a literal set with its
openness proof, avoiding generic Opens-eta elaboration. Coefficients need
be smooth and noncritical only on that region, with no global lower band.
Reuse: LocalTestForcing's actual supported flux/ambient IBP, Codex AI
Codex AI, retaining Mathlib/PDEAtlas attribution; actual
regular source inclusion by Codex AI.
New assembly: Codex AI. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open SobolevSpace.GraphSpace
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 def sourceSmoothTestOn {n : ℕ} (R : TopologicalSpace.Opens (Space n)) (φ : SmoothTest R) :
    TestFunctionOn n (R : Set (Space n)) :=
  ⟨⟨φ,φ.contDiff,φ.hasCompactSupport,subset_univ _⟩,φ.tsupport_subset⟩

 def regularDJTestForcing {n : ℕ} (R : Set (Space n)) (hR : IsOpen R)
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ ∞ γ R) (ha : ContDiffOn ℝ ∞ a R)
    (hne : ∀ x ∈ R, a x ≠ 0) (φ : TestFunctionOn n R) : SmoothTest ⟨R,hR⟩ :=
  uniformTestForcing R hR p γ a hγ ha hne φ

 theorem regularDJTestForcing_tsupport_subset {n : ℕ} (R : Set (Space n)) (hR : IsOpen R)
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ ∞ γ R) (ha : ContDiffOn ℝ ∞ a R)
    (hne : ∀ x ∈ R, a x ≠ 0) (φ : TestFunctionOn n R) :
    tsupport (regularDJTestForcing R hR p γ a hγ ha hne φ : Space n → ℝ) ⊆ tsupport φ.1.toFun :=
  uniformTestForcing_tsupport_subset R hR p γ a hγ ha hne φ

 theorem regularTestSource_DJForcing_eq_localLp {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (R : Set (Space n)) (hR : IsOpen R)
    (hΩb : Bornology.IsBounded (Ω : Set (Space n))) (hRΩ : R ⊆ Ω)
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ ∞ γ R) (ha : ContDiffOn ℝ ∞ a R)
    (hne : ∀ x ∈ R, a x ≠ 0) (φ : TestFunctionOn n R) :
    regularTestSource Ω ⟨R,hR⟩ hΩb hRΩ (regularDJTestForcing R hR p γ a hγ ha hne φ) =
      localDJForcingLp R Ω hR p γ a hγ ha hne φ := by
  apply Lp.ext
  filter_upwards [regularTestSource_ae Ω ⟨R,hR⟩ hΩb hRΩ
    (regularDJTestForcing R hR p γ a hγ ha hne φ),
    localDJForcingLp_ae R Ω hR p γ a hγ ha hne φ] with x hx hy
  exact hx.trans hy.symm

end WeightedCalderon.SuperquadraticSource
