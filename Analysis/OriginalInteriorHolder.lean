module

public import OriginalPowerGradientRange
public import ContinuousPowerHolder
public import AllOriginalInteriorClassicalGradient

/-!
# Actual original interior C1 with a genuine local Holder gradient, all p>1

The actual original weak gradient has a proved positive power range.
The already constructed continuous classical gradient represents it a.e.
Actual ball geometry and positive-open-measure uniqueness upgrade that
range to a genuine HolderOnWith bound for the literal Mathlib gradient.
No original C1, continuity, Holder, approximation, coefficient or range
certificate is supplied to the final original-data theorem. It covers
all real p>1 and n>=2. The Holder exponent and radius are genuinely
positive; this is a local interior result, not a closure/boundary result.
Reuse: preceding actual original PDE, limit and classical-gradient
constructions; Mathlib real powers and genuine metric Holder predicate.
New quantitative source assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

theorem original_continuous_weak_gradient_is_locally_holder {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (u : Space n → ℝ) (g : Space n → Space n)
    (hu : IsWeakSolution D.carrier p γ u g) (ht : SameTrace D.carrier p u f g (gradient f))
    (a : Space n → Space n) (ha : ContinuousOn a (D.carrier : Set (Space n)))
    (hRep : a =ᵐ[volume.restrict D.carrier] g)
    (z : Space n) (s : ℝ) (hs : 0 < s) (hBall : closedBall z s ⊆ D.carrier) :
    ∃ (r : ℝ) (K α : ℝ≥0),0 < r ∧ r ≤ s ∧ 0 < α ∧ α < 1 ∧ HolderOnWith K α a (ball z r) := by
  obtain ⟨R0,C,α,hR0,hR01,hC,hα,hα1,hPower⟩ :=
    original_weak_gradient_has_actual_power_range D hn p hp γ hγ f hf u g hu ht
      (closedBall z s) (isCompact_closedBall _ _) hBall
  let R := min (s/4) R0
  let ρ := R/8
  let Cphys := C/(R/16)^(α : ℝ)
  have hR : 0 < R := lt_min (by positivity) hR0
  have hRs : R ≤ s/4 := min_le_left _ _
  have hRR0 : R ≤ R0 := min_le_right _ _
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hCphys : 0 ≤ Cphys := by dsimp only [Cphys]; positivity
  have hOuter : ball z ρ ⊆ D.carrier := by
    apply Subset.trans ?_ hBall
    exact ball_subset_closedBall.trans (closedBall_subset_closedBall (by dsimp only [ρ]; linarith))
  have hRanges : ∀ w ∈ ball z (ρ/2),∀ r : ℝ,0 < r → r ≤ ρ/2 →
      ∃ c : Space n,∀ᵐ x ∂volume.restrict (ball w r),‖a x-c‖ ≤ Cphys*r^(α : ℝ) := by
    intro w hw r hr hrρ
    have hwz : dist w z < ρ/2 := hw
    have hClosed : closedBall w R ⊆ closedBall z s := by
      intro x hx
      change dist x z ≤ s
      have hxw : dist x w ≤ R := hx
      have htri := dist_triangle x w z
      dsimp only [ρ] at hwz
      linarith
    have hrR : r ≤ R/16 := by dsimp only [ρ] at hrρ; linarith
    obtain ⟨c,hc⟩ := hPower w R hR hRR0 hClosed r hr hrR
    have hSmallΩ : ball w r ⊆ D.carrier :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith : r ≤ R))).trans
        (hClosed.trans hBall)
    refine ⟨c,?_⟩
    filter_upwards [hc,hRep.filter_mono (ae_mono (Measure.restrict_mono hSmallΩ le_rfl))] with x hx hax
    rw [hax]
    apply hx.trans_eq
    rw [Real.div_rpow hr.le (by positivity : 0 ≤ R/16)]
    dsimp only [Cphys]
    ring
  obtain ⟨K,hK,hHolder⟩ := continuous_power_ranges_give_actual_holder a z ρ Cphys α hρ hCphys
    (ha.mono hOuter) hRanges
  refine ⟨ρ/8,K,α,by positivity,?_,hα,hα1,hHolder⟩
  dsimp only [ρ]
  linarith

theorem original_weak_solution_has_actual_local_C1_holder_gradient {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (u : Space n → ℝ) (g : Space n → Space n)
    (hu : IsWeakSolution D.carrier p γ u g) (ht : SameTrace D.carrier p u f g (gradient f)) :
    ∃ v : Space n → ℝ,ContDiffOn ℝ 1 v (D.carrier : Set (Space n)) ∧
      ContinuousOn (gradient v) (D.carrier : Set (Space n)) ∧
      v =ᵐ[volume.restrict D.carrier] u ∧ gradient v =ᵐ[volume.restrict D.carrier] g ∧
      (∀ x ∈ D.carrier,HasFDerivAt v (innerSL ℝ (gradient v x)) x) ∧
      ∀ (z : Space n) (s : ℝ),0 < s → closedBall z s ⊆ D.carrier →
        ∃ (r : ℝ) (K α : ℝ≥0),0 < r ∧ r ≤ s ∧ 0 < α ∧ α < 1 ∧
          HolderOnWith K α (gradient v) (ball z r) := by
  obtain ⟨v,hvC,hGC,hva,hGa,hvd⟩ :=
    original_weak_solution_has_actual_interior_classical_gradient_of_one_lt D hn p hp γ hγ f hf u g hu ht
  refine ⟨v,hvC,hGC,hva,hGa,hvd,?_⟩
  intro z s hs hBall
  exact original_continuous_weak_gradient_is_locally_holder D hn p hp γ hγ f hf u g hu ht
    (gradient v) hGC hGa z s hs hBall


end WeightedCalderon.CriticalRegularity
