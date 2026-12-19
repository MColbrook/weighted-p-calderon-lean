module
public import AnnularGreenCutoffPairing
public import Proof.CalderonN.NormalGreenTransfer

/-! Actual pole-value reproduction for the SAME original normal cutoff and harmonic state, from annular Green data. Adapted from pinned BSD-3-Clause OpenAICalderon NormalGreenCutoff.pairing_eq_value, with the true harmonic germ discharging Laplacian-support separation. NO new premise and no column L1. AI adaptation Codex AI. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN Set Filter MeasureTheory
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
variable {dim : ℕ} [NeZero dim]

theorem annular_normalGreenCutoff_pairing_eq_value
    {Y Ω : Set (X dim)} (hΩ : IsOpen Ω) {γ g : (MetricField dim)}
    {ρ : ℝ} {E V : (X dim) × (X dim) → (X dim)} (hNΩ : normalPairDomain Y γ ρ E ⊆ Ω ×ˢ Y)
    (hExact : ∀ z ∈ normalVelocityDomain Y γ ρ, V (E z,z.1) = z.2)
    (hInv : ∀ q ∈ normalPairDomain Y γ ρ E,
      (q.2,V q) ∈ normalVelocityDomain Y γ ρ ∧ E (q.2,V q) = q.1)
    {O : Set ((X dim) × (X dim))} {r u φ : (X dim) → ℝ} {y : (X dim)} (hy : y ∈ Y) {η : ℝ}
    (h : NormalGreenCutoff Y γ ρ E V O r u y η φ)
    (hCenter : E (y,0) = y) (hu : Harmonic Ω g u)
    {F G : (X dim) × (X dim) → ℝ} (hG : AnnularGreenGerm Ω g G)
    (hEq : ∀ x, (x,y) ∈ normalPairDomain Y γ ρ E → x ≠ y → F (x,y) = G (x,y)) :
    greenCutoffPairing g F φ y = u y := by
  have hyV : (y,(0 : (X dim))) ∈ normalVelocityDomain Y γ ρ := by
    have hρ : 0 < ρ := by linarith [h.inner_pos,h.outer_lt,h.width_pos]
    exact ⟨hy,by simp [metricPair,pow_pos hρ]⟩
  have hyN : (y,y) ∈ normalPairDomain Y γ ρ E := ⟨(y,0),hyV,Prod.ext hCenter rfl⟩
  have hZero : V (y,y) = 0 := by simpa only [hCenter] using hExact (y,0) hyV
  have hyInn : y ∈ closedBallImage γ E (fun _ => r y-η) y :=
    ⟨0,by simp [disk,metricPair,sq_nonneg],hCenter⟩
  have hφy : φ y = u y := (h.inner y hyInn).eq_of_nhds
  have hSep := laplace_support_avoids_pole_of_harmonic_germ hΩ (hNΩ hyN).1 hu (h.inner y hyInn)
  rw [← hφy]
  apply greenCutoffPairing_eq_value_of_annularGreenGerm hΩ hG h.smooth h.compact
    (fun x hx => (hNΩ (h.outer hx).1).1) (hNΩ hyN).1 hSep
  intro x hx
  have hs := h.source_subset_shell hΩ hNΩ hExact hInv hy hu hx
  refine hEq x hs.1 (fun he => ?_)
  subst x
  have hs' : (r y-η)^2 < normalRadialSq γ V (y,y) := hs.2.1
  simp only [normalRadialSq,hZero,metricPair,PiLp.zero_apply,mul_zero,Finset.sum_const_zero] at hs'
  exact (sq_nonneg _).not_gt hs'


end WeightedCalderon.GreenSource
end
