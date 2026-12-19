module
public import AnnularGreenHarmonic
public import Proof.CalderonN.GreenCutoffPairing

/-! Compact annular Green pairing, from the genuinely weaker Green interface.
The scalar pairing proof is adapted from pinned BSD-3-Clause OpenAICalderon
GreenCutoffPairing. The only extra support premise is discharged by actual
harmonic germs in AnnularNormalGreenTransfer. AI adaptation Codex AI. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN Set Filter MeasureTheory Metric
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
variable {dim : ℕ} [NeZero dim]

/-- A genuine local harmonic germ makes the compact Laplacian vanish on
a genuine neighborhood of the pole, hence its topological support avoids it. -/
theorem laplace_support_avoids_pole_of_harmonic_germ
    {Ω : Set (X dim)} (hΩ : IsOpen Ω) {g : MetricField dim}
    {u φ : X dim → ℝ} {y : X dim} (hy : y ∈ Ω)
    (hu : Harmonic Ω g u) (hφu : φ =ᶠ[𝓝 y] u) :
    y ∉ tsupport (laplace g φ) := by
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (hφu.and (hΩ.mem_nhds hy))
  have heq : EqOn φ u (ball y r) := fun z hz => (hB hz).1
  have hz : EqOn (laplace g φ) 0 (ball y r) := by
    intro z hzr
    exact (laplace_congrOn isOpen_ball (fun _ _ => rfl) heq hzr).trans
      (hu.2 z (hB hzr).2)
  have hs : Function.support (laplace g φ) ⊆ (ball y r)ᶜ := by
    intro z hzs hzb
    exact hzs (hz hzb)
  have ht : tsupport (laplace g φ) ⊆ (ball y r)ᶜ :=
    closure_minimal hs isOpen_ball.isClosed_compl
  exact fun h => ht h (mem_ball_self hr)

theorem greenCutoffPairing_eq_value_of_annularGreenGerm
    {Ω : Set (X dim)} (hΩ : IsOpen Ω) {g : (MetricField dim)} {G F : (X dim) × (X dim) → ℝ}
    (hG : AnnularGreenGerm Ω g G) {φ : (X dim) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω) {y : (X dim)} (hy : y ∈ Ω)
    (hSep : y ∉ tsupport (laplace g φ))
    (hEq : EqOn (fun x => F (x,y)) (fun x => G (x,y)) (tsupport (greenCutoffSource g φ))) :
    greenCutoffPairing g F φ y = φ y := by
  have hFzero (x : (X dim)) (hx : x ∉ Ω) : F (x,y) * greenCutoffSource g φ x = 0 :=
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun h =>
      hx (hφΩ (tsupport_greenCutoffSource_subset g φ h)))
  unfold greenCutoffPairing
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hFzero]
  refine (setIntegral_congr_fun hΩ.measurableSet (fun x _ => ?_)).trans (hG.2.2 y hy φ hφ hφc hφΩ hSep)
  by_cases hx : x ∈ tsupport (greenCutoffSource g φ)
  · rw [show F (x,y) = G (x,y) from hEq hx]
    unfold greenCutoffSource chartVolume
    ring
  · have hn := image_eq_zero_of_notMem_tsupport hx
    calc
      _ = (G (x,y)) * greenCutoffSource g φ x := by rw [hn,mul_zero,mul_zero]
      _ = _ := by unfold greenCutoffSource chartVolume; ring


end WeightedCalderon.GreenSource
end
