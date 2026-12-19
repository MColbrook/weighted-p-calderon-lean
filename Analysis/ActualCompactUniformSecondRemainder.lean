module
public import ActualUniformSecondRemainder
public import Mathlib.Topology.UniformSpace.UniformConvergence
/-! D023: actual two-sided uniform convergence on every compact regular set.
Only genuine continuous coefficient/reference/competitor fields and a true
nonzero reference on the compact set are used. Constants are derived from
compactness; no uniform Taylor or convergence certificate is an input.
Codex AI, reusing the attributed parents. -/
@[expose] public noncomputable section
namespace WeightedCalderon
open Set Metric Filter
open scoped Topology InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} {X : Type*} [TopologicalSpace X]
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_actual_compact_uniform_second_remainder_estimate
    (K : Set X) (hK : IsCompact K) (p : ℝ) (hp : 1 < p)
    (γ : X → ℝ) (a c : X → E) (hγ : ContinuousOn γ K)
    (ha : ContinuousOn a K) (hc : ContinuousOn c K) (hne : ∀ x ∈ K,a x ≠ 0) :
    ∃ r > 0, ∃ C > 0, ∀ t : ℝ, t ≠ 0 → |t| ≤ r → ∀ x ∈ K,
      |secondRemainder p (γ x) t (a x) (c x) -
        ⟪c x,fluxDerivative p (γ x) (a x) (c x)⟫_ℝ| ≤ C*|t| ∧
      ‖secondRemainderGradient p (γ x) t (a x) (c x) -
        (2:ℝ)•fluxDerivative p (γ x) (a x) (c x)‖ ≤ C*|t| := by
  obtain ⟨d,hd,hda⟩ := hK.exists_forall_le' ha.norm (fun x hx => norm_pos_iff.mpr (hne x hx))
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn ha
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc
  obtain ⟨G,hG⟩ := hK.exists_bound_of_continuousOn hγ
  let M := 1+|A|+|B|
  let Γ := 1+|G|
  have hM : 0 < M := by dsimp [M]; positivity
  have hΓ : 0 < Γ := by dsimp [Γ]; positivity
  obtain ⟨r,hr,C,hC,hE⟩ := exists_actual_uniform_second_remainder_estimate
    p d M Γ hp hd hM hΓ
  refine ⟨r,hr,C,hC,fun t ht htr x hx => ?_⟩
  have hax : ‖a x‖ ≤ M := (hA x hx).trans (by dsimp [M]; linarith [le_abs_self A,abs_nonneg B])
  have hcx : ‖c x‖ ≤ M := (hB x hx).trans (by dsimp [M]; linarith [le_abs_self B,abs_nonneg A])
  have hγx : |γ x| ≤ Γ := by
    have hg := hG x hx
    rw [Real.norm_eq_abs] at hg
    exact hg.trans (by dsimp [Γ]; linarith [le_abs_self G])
  exact (hE (γ x) (a x) (c x) hγx (hda x hx) hax hcx t ht htr).symm

private theorem actual_uniform_limit_of_linear_error
    {Y : Type*} [NormedAddCommGroup Y] (F : ℝ → X → Y) (f : X → Y) (K : Set X)
    (r C : ℝ) (hr : 0 < r) (hC : 0 < C)
    (hE : ∀ t : ℝ,t ≠ 0 → |t| ≤ r → ∀ x ∈ K,‖F t x-f x‖ ≤ C*|t|) :
    TendstoUniformlyOn F f (𝓝[≠] 0) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := min r (ε/(C+1))
  have hδ : 0 < δ := lt_min hr (div_pos hε (by positivity))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) hδ),
    self_mem_nhdsWithin] with t ht ht0 x hx
  have htδ : |t| < δ := by simpa only [mem_ball,dist_zero_right,Real.norm_eq_abs] using ht
  have htr : |t| ≤ r := htδ.le.trans (min_le_left _ _)
  have hte : |t| < ε/(C+1) := htδ.trans_le (min_le_right _ _)
  have hsmall : C*|t| < ε := by
    have := (lt_div_iff₀ (by positivity : 0<C+1)).mp hte
    nlinarith [abs_nonneg t]
  rw [dist_comm,dist_eq_norm]
  exact (hE t ht0 htr x hx).trans_lt hsmall

theorem actual_second_remainder_tendstoUniformlyOn_compact_regular
    (K : Set X) (hK : IsCompact K) (p : ℝ) (hp : 1 < p)
    (γ : X → ℝ) (a c : X → E) (hγ : ContinuousOn γ K)
    (ha : ContinuousOn a K) (hc : ContinuousOn c K) (hne : ∀ x ∈ K,a x ≠ 0) :
    TendstoUniformlyOn (fun t x => secondRemainder p (γ x) t (a x) (c x))
      (fun x => ⟪c x,fluxDerivative p (γ x) (a x) (c x)⟫_ℝ) (𝓝[≠] 0) K ∧
    TendstoUniformlyOn (fun t x => secondRemainderGradient p (γ x) t (a x) (c x))
      (fun x => (2:ℝ)•fluxDerivative p (γ x) (a x) (c x)) (𝓝[≠] 0) K := by
  obtain ⟨r,hr,C,hC,hE⟩ := exists_actual_compact_uniform_second_remainder_estimate
    K hK p hp γ a c hγ ha hc hne
  constructor
  · apply actual_uniform_limit_of_linear_error _ _ K r C hr hC
    intro t ht htr x hx
    simpa only [Real.norm_eq_abs] using (hE t ht htr x hx).1
  · exact actual_uniform_limit_of_linear_error _ _ K r C hr hC
      (fun t ht htr x hx => (hE t ht htr x hx).2)

end WeightedCalderon
end
