module

public import OriginalGeometricGradientRange
public import GeometricVectorPowerRange

/-!
# Actual original weak gradients have a genuine positive power range

The actual original-data geometric range uses literal two-quarter
windows. Their exact 1/16 formula and the proved vector power conversion
construct one positive exponent gamma<1 and actual range constant before
every centre and radius in the chosen compact interior set. Neither
original continuity nor a Holder/gradient-range certificate is supplied.
Author: Codex AI; reused actual original limit,
real-power and pinned PDEAtlas geometric proof attributions are retained.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem original_weak_gradient_has_actual_power_range {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (u : Space n → ℝ) (g : Space n → Space n)
    (hu : IsWeakSolution D.carrier p γ u g) (ht : SameTrace D.carrier p u f g (gradient f))
    (K : Set (Space n)) (hK : IsCompact K) (hKΩ : K ⊆ D.carrier) :
    ∃ (R0 C : ℝ) (a : ℝ≥0),0 < R0 ∧ R0 ≤ 1 ∧ 0 < C ∧ 0 < a ∧ a < 1 ∧
      ∀ (z : Space n) (R : ℝ),0 < R → R ≤ R0 → closedBall z R ⊆ K →
        ∀ r : ℝ,0 < r → r ≤ R/16 → ∃ c : Space n,
          ∀ᵐ x ∂volume.restrict (ball z r),‖g x-c‖ ≤ C*(r/(R/16))^(a : ℝ) := by
  obtain ⟨R0,B,t,hR0,hR01,hB,ht0,ht1,hGeometric⟩ :=
    original_weak_gradient_has_actual_geometric_range D hn p hp γ hγ f hf u g hu ht K hK hKΩ
  obtain ⟨a,C,ha,ha1,hC,hPower⟩ := exists_vector_power_range_of_geometric_range
    (μ := (volume : Measure (Space n))) (F := Space n)
    (by norm_num : (0 : ℝ) < 1/16) (by norm_num : (1/16 : ℝ) < 1) ht0 ht1
  refine ⟨R0,C*B,a,hR0,hR01,mul_pos hC hB,ha,ha1,?_⟩
  intro z R hR hRR0 hBallK r hr hrR
  have hRanges (N : ℕ) : ∃ c : Space n,
      ∀ᵐ x ∂volume.restrict (ball z ((1/16 : ℝ)^N*(R/16))),‖g x-c‖ ≤ t^N*B := by
    obtain ⟨c,hc⟩ := hGeometric N z R hR hRR0 hBallK
    refine ⟨c,?_⟩
    rw [quarterRadius_two_scales] at hc
    simpa only [mul_comm] using hc
  obtain ⟨c,hc⟩ := hPower g z (R/16) (by positivity) B hB hRanges r hr hrR
  refine ⟨c,?_⟩
  exact hc.mono (fun _ hx => hx.trans_eq (by ring))


end WeightedCalderon.CriticalRegularity
