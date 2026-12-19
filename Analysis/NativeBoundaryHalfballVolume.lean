module
public import NativeEvenReflectionCalculus
public import NativeOriginalGradientHalfballIntegral
import Mathlib.Tactic

/-! The actual upper half of a boundary-centred Euclidean ball has EXACTLY
half its real volume. The genuine measure-preserving reflection integral
identity and the actual null flat boundary prove this; no volume-ratio
certificate or numerical approximation is assumed. Empty/negative-radius
balls are covered too. Pinned PDEAtlas/Mathlib reflection, integration and
Lebesgue hyperplane-null proofs are attributed. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem native_boundary_ball_upper_real_volume
    {n : ℕ} [Fact (0 < n)]
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n) (r : ℝ) :
    (domainMeasure n (HalfSpace.upper n)).real (ball P r) =
      volume.real (ball P r) / 2 := by
  let μ := domainMeasure n (HalfSpace.upper n)
  let f := (ball P r).indicator (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ))
  have hs : MeasurableSet (ball P r) := isOpen_ball.measurableSet
  have hμ : μ ≤ volume := Measure.restrict_le_self
  have hfin : μ (ball P r) ≠ ∞ :=
    (lt_of_le_of_lt (hμ (ball P r)) measure_ball_lt_top).ne
  letI : IsFiniteMeasure (μ.restrict (ball P r)) := isFiniteMeasure_restrict.mpr hfin
  have hf : Integrable f μ :=
    (show IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ))
      (ball P r) μ from integrable_const (1 : ℝ)).integrable_indicator hs
  have href (x : EuclideanSpace ℝ (Fin n)) : f (HalfSpace.reflect n x) = f x := by
    simp only [f,Set.indicator_apply,native_reflect_mem_boundary_ball_iff P hP r x]
  have heq :
      (fun x => (HalfSpace.upper n).indicator f x +
        (HalfSpace.lower n).indicator (fun y => f (HalfSpace.reflect n y)) x)
      =ᵐ[volume] f := by
    filter_upwards [compl_mem_ae_iff.mpr (HalfSpace.volume_boundary (n := n))]
      with x hx
    have hne : x (PDE.Common.lastIndex (n := n)) ≠ 0 := hx
    rcases lt_or_gt_of_ne hne with hn | hp
    · have hxL : x ∈ HalfSpace.lower n := hn
      have hxU : x ∉ HalfSpace.upper n := by
        change ¬0 < x (PDE.Common.lastIndex (n := n))
        exact not_lt.mpr hn.le
      simp [hxL,hxU,href]
    · have hxU : x ∈ HalfSpace.upper n := hp
      have hxL : x ∉ HalfSpace.lower n := by
        change ¬x (PDE.Common.lastIndex (n := n)) < 0
        exact not_lt.mpr hp.le
      simp [hxL,hxU]
  have hWhole :
      (∫ x,(HalfSpace.upper n).indicator f x +
        (HalfSpace.lower n).indicator (fun y => f (HalfSpace.reflect n y)) x) =
      volume.real (ball P r) := by
    calc
      _ = ∫ x,f x := integral_congr_ae heq
      _ = _ := by simp [f,integral_indicator hs]
  have hUpper : (∫ x,f x ∂μ) = μ.real (ball P r) := by
    simp [f,integral_indicator hs]
  have hTwice := (native_halfspace_integral_reflection_twice f hf).2
  rw [hWhole,hUpper] at hTwice
  change μ.real (ball P r) = volume.real (ball P r)/2
  linarith only [hTwice]

end WeightedCalderon.CriticalRegularity
