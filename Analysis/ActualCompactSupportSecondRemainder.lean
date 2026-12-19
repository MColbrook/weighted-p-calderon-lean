module
public import ActualCompactUniformSecondRemainder
/-! Literal D023 support specialization. No PDE representative or convergence
certificate is an input. The stronger quantitative compact-field theorem is
proved in the imported new companion. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon
open Set Filter
open scoped Topology InnerProductSpace ContDiff
set_option autoImplicit false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem actual_second_remainder_uniform_on_smooth_compact_regular_support
    (R : Set E) (p : ℝ) (hp : 1<p) (γ : E→ℝ) (a c : E→E)
    (hγ : ContinuousOn γ R) (ha : ContinuousOn a R) (hne : ∀x∈R,a x≠0)
    (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c) (hcR : tsupport c ⊆ R) :
    TendstoUniformlyOn (fun t x => secondRemainder p (γ x) t (a x) (c x))
      (fun x => ⟪c x,fluxDerivative p (γ x) (a x) (c x)⟫_ℝ) (𝓝[≠] 0) (tsupport c) ∧
    TendstoUniformlyOn (fun t x => secondRemainderGradient p (γ x) t (a x) (c x))
      (fun x => (2:ℝ)•fluxDerivative p (γ x) (a x) (c x)) (𝓝[≠] 0) (tsupport c) := by
  exact actual_second_remainder_tendstoUniformlyOn_compact_regular
    (tsupport c) hcc p hp γ a c (hγ.mono hcR) (ha.mono hcR)
      hc.continuous.continuousOn (fun x hx => hne x (hcR hx))

end WeightedCalderon
end
