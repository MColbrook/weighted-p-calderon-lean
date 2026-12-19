module

public import AnchoredPropagation
public import RegularAccessibility
public import TestWeightedCoercivity

/-! The actual superquadratic anchored L2 estimate on every compact subset
of a regular-neighborhood component joined to an exterior point. Actual ball
Poincare, local tensor ellipticity, the genuine exterior zero condition and
connected propagation discharge every analytic estimate. No tube estimate
or source solver is an assumed field. This is the value estimate needed to
extend actual test restrictions to the weighted completion; construction
of the H1 representatives and identification with the source's full union
of boundary-accessible regular components remain subsequent work.
New bridge: Codex AI; reused proofs attributed in imports. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.AnchoredBall

open MeasureTheory Filter Set Metric
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient

variable {m : ℕ}

 theorem exists_anchored_compact_test_bound
    (D : SmoothBoundedDomain (m + 1)) (p c C N : ℝ)
    (hp : 2 < p) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 < N)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγlo : ∀ x ∈ D.carrier, c ≤ γ x) (hγhi : ∀ x ∈ D.carrier, γ x ≤ C)
    (hahi : ∀ x ∈ D.carrier, ‖a x‖ ≤ N)
    (x₀ : Space (m + 1)) (hx₀ : x₀ ∉ closure (D.carrier : Set (Space (m + 1))))
    (K : Set (Space (m + 1))) (hK : IsCompact K)
    (hKU : K ⊆ accessibleFrom D.carrier a x₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ φ : SmoothTest D.carrier,
      (∫ x in K, (φ x) ^ 2) ≤ B *
        ∫ x, ‖tensorSqrt p (γ x) (a x)
          (gradient (φ : Space (m + 1) → ℝ) x)‖ ^ 2 ∂domainMeasure D.carrier := by
  letI : Fact (0 < m + 1) := ⟨Nat.succ_pos m⟩
  let U := accessibleFrom D.carrier a x₀
  let P (u : Space (m + 1) → ℝ) := ∃ φ : SmoothTest D.carrier, u = (φ : Space (m + 1) → ℝ)
  let E (u : Space (m + 1) → ℝ) :=
    ∫ x, ‖tensorSqrt p (γ x) (a x) (gradient u x)‖ ^ 2 ∂domainMeasure D.carrier
  have hE (u) (_hu : P u) : 0 ≤ E u := integral_nonneg (fun _ => sq_nonneg _)
  have hInt : ∀ u, P u → AEMeasurable u volume ∧ Integrable (fun x => (u x)^2) volume := by
    rintro u ⟨φ, rfl⟩
    refine ⟨φ.continuous.aemeasurable, ?_⟩
    have hmem : MemLp (φ : Space (m + 1) → ℝ) 2 volume :=
      φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
    have hi := (memLp_two_iff_integrable_sq_norm φ.continuous.aestronglyMeasurable).mp hmem
    simpa only [Real.norm_eq_abs, sq_abs] using hi
  obtain ⟨CP, hCP, hPoincare⟩ := exists_smooth_ball_mean_energy_bound (n := m + 1)
  have hLocal : ∀ z ∈ U, ∃ V : Set (Space (m + 1)), z ∈ V ∧ IsOpen V ∧ volume V ≠ ⊤ ∧ V ⊆ U ∧
      ∃ L : ℝ, ∀ u, P u → ∃ b : ℝ, (∫ x in V, (u x - b)^2) ≤ L * E u := by
    intro z hz
    obtain ⟨r, hr, δ, hδ, hband⟩ := accessibleFrom_subset D.carrier a x₀ hz
    obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.mp ((accessibleFrom_isOpen D.carrier a x₀).mem_nhds hz)
    let R := min r s
    have hR : 0 < R := lt_min hr hs
    have hRr : R ≤ r := min_le_left _ _
    have hRs : R ≤ s := min_le_right _ _
    have hVU : ball z R ⊆ U := by
      intro y hy
      exact hball (lt_of_lt_of_le hy hRs)
    have hwindow : ∀ y ∈ (D.carrier : Set (Space (m + 1))) ∩ ball z R, δ ≤ ‖a y‖ := by
      intro y hy
      exact hband y ⟨hy.1, lt_of_lt_of_le hy.2 hRr⟩
    refine ⟨ball z R, mem_ball_self hR, isOpen_ball, measure_ball_lt_top.ne, hVU,
      (CP * R)^2 * (uniformTensorLower p c δ N)⁻¹, ?_⟩
    rintro u ⟨φ, rfl⟩
    refine ⟨⨍ y, φ y ∂SobolevSpace.domainMeasure (m + 1) (ball z R), ?_⟩
    have hmean := hPoincare z R hR (φ : Space (m + 1) → ℝ) φ.contDiff φ.hasCompactSupport
    have hgrad := (test_local_gradient_energy_le_weighted D p c C δ N hp hc hC hδ hN γ a
      hγm ham hγlo hγhi hahi (ball z R) isOpen_ball.measurableSet hwindow φ).2
    exact (hmean.trans (mul_le_mul_of_nonneg_left hgrad (sq_nonneg _))).trans_eq (by ring)
  obtain ⟨r₀, hr₀, hAU, hAout⟩ := exists_exterior_anchor_ball D.carrier a x₀ hx₀
  have hAnchor : ∀ u, P u → (∫ x in ball x₀ r₀, (u x)^2) ≤ (0 : ℝ) * E u := by
    rintro u ⟨φ, rfl⟩
    have hz (x : Space (m + 1)) (hx : x ∈ ball x₀ r₀) : φ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hs => hAout hx (φ.tsupport_subset hs))
    have hi : (∫ x in ball x₀ r₀, (φ x)^2) = 0 := by
      calc
        _ = ∫ _x in ball x₀ r₀, (0 : ℝ) :=
          setIntegral_congr_fun isOpen_ball.measurableSet (fun x hx => by rw [hz x hx]; norm_num)
        _ = 0 := by simp
    rw [hi, zero_mul]
  obtain ⟨B, hB, hbound⟩ := AnchoredPropagation.exists_compact_integral_sq_bound_of_local_mean
    (μ := volume) (accessibleFrom_isPreconnected D.carrier a x₀) P E hE hInt hLocal
    isOpen_ball measure_ball_lt_top.ne (nonempty_ball.mpr hr₀) hAU 0 hAnchor hK hKU
  exact ⟨B, hB, fun φ => hbound (φ : Space (m + 1) → ℝ) ⟨φ, rfl⟩⟩

end WeightedCalderon.AnchoredBall

end
