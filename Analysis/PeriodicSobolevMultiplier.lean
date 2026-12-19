module

public import SmoothBoundedMultiplier
public import ScaledPhaseBounds

/-!
# Uniform actual whole-space Sobolev multipliers from periodic coefficient families

For every globally smooth slow/fast/parameter family F with a positive fast
period and every fixed smooth compact cutoff χ, the literal rescaled
coefficient χ(hY)F(hY,Y_b,h) belongs to the actual W^{k,∞} graph. Its norm is
uniform for 0<h≤1 at every fixed order k. All derivative budgets are derived
from compactness and fast periodicity, with no supplied Sobolev bound.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped ENNReal ContDiff Sobolev
open SobolevSpace.GraphSpace

variable {n : ℕ}

def compactPeriodicFamily (χ : Space n → ℝ) (F : (Space n × ℝ) × ℝ → ℝ) :
    (Space n × ℝ) × ℝ → ℝ := fun z => χ z.1.1 * F z

def rescaledCompactPeriodicFunction (b : Fin n) (χ : Space n → ℝ)
    (F : (Space n × ℝ) × ℝ → ℝ) (h : ℝ) (x : Space n) : ℝ :=
  χ (h • x) * F ((h • x, waveCoordinate b x), h)

theorem rescaledCompactPeriodicFunction_eq (b : Fin n) (χ : Space n → ℝ)
    (F : (Space n × ℝ) × ℝ → ℝ) (h : ℝ) (hh : h ≠ 0) :
    rescaledCompactPeriodicFunction b χ F h =
      fun x => phaseFamilyPullback b (fun _ => 0) (compactPeriodicFamily χ F) h (h • x) := by
  funext x
  simp only [rescaledCompactPeriodicFunction, phaseFamilyPullback, compactPeriodicFamily,
    approximationPhase, amplitudeFamilyAt, map_smul, smul_eq_mul, add_zero]
  rw [mul_div_cancel_left₀ _ hh]

/-- A common global scaled derivative bound at each finite order, proved from
compact slow support and fast periodicity alone. -/
theorem exists_compactPeriodic_scaled_derivative_bound
    (b : Fin n) (χ : Space n → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (F : (Space n × ℝ) × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (T : ℝ) (hT : 0 < T) (hFp : IsFastPeriodicFamily T F) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ a : DerivIndex n k, ∀ x : Space n,
        |h| ^ a.toList.length * |iteratedCoordinateDerivative a.toList
          (phaseFamilyPullback b (fun _ => 0) (compactPeriodicFamily χ F) h) x| ≤ D := by
  let B := compactPeriodicFamily χ F
  have hB : ContDiff ℝ ∞ B := (hχ.comp contDiff_fst.fst).mul hF
  have hBp : IsFastPeriodicFamily T B := by
    intro h x s
    change χ x * F ((x, s + T), h) = χ x * F ((x, s), h)
    exact congrArg (fun v : ℝ => χ x * v) (hFp h x s)
  obtain ⟨D, hD, hbound⟩ := iteratedPhaseOperator_uniform_bound_order b (fun _ => 0) B
    contDiff_const hB T hT hBp (tsupport χ) hχc k
  refine ⟨D, hD, fun h hh hh1 a x => ?_⟩
  by_cases hx : x ∈ tsupport χ
  · have hcalc := scaled_iterated_coordinateDerivative_phaseFamilyPullback b (fun _ => 0) B
      contDiff_const hB h hh.ne' a.toList x
    have hbnd : |phaseFamilyPullback b (fun _ => 0)
        (iteratedPhaseOperator b (fun _ => 0) B a.toList) h x| ≤ D := by
      simpa only [List.ofFn_get, phaseFamilyPullback] using hbound a.toList.length a.toList_length_le a.toList.get
        x hx _ h (by rwa [abs_of_pos hh])
    calc
      _ = |h ^ a.toList.length * iteratedCoordinateDerivative a.toList
          (phaseFamilyPullback b (fun _ => 0) B h) x| := by rw [abs_mul, abs_pow]
      _ = |phaseFamilyPullback b (fun _ => 0)
          (iteratedPhaseOperator b (fun _ => 0) B a.toList) h x| := congrArg abs hcalc
      _ ≤ D := hbnd
  · have hz : phaseFamilyPullback b (fun _ => 0) B h =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
      simp only [phaseFamilyPullback, B, compactPeriodicFamily,
        image_eq_zero_of_notMem_tsupport hy, zero_mul]
    have hd := (iteratedCoordinateDerivative_congr_of_eventuallyEq a.toList _ _ x hz).eq_of_nhds
    have hzD : iteratedCoordinateDerivative a.toList (fun _ : Space n => (0 : ℝ)) x = 0 := by
      rw [iteratedCoordinateDerivative_eq_atlas]
      exact PDE.iteratedPartialDeriv_zero a.toList x
    rw [hd, hzD, abs_zero, mul_zero]
    exact hD

/-- Actual W^{k,∞} coefficients for the literal cutoff and oscillatory family
after y=hY. The norm constant is independent of h. -/
theorem exists_uniform_rescaled_compactPeriodic_wholeTopSobolev
    (b : Fin n) (χ : Space n → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (F : (Space n × ℝ) × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (T : ℝ) (hT : 0 < T) (hFp : IsFastPeriodicFamily T F) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, ∀ hh : 0 < h, h ≤ 1 →
      ∃ A : WkpSpaceOn n k (⊤ : ℝ≥0∞) (Set.univ : Set (Space n)),
        (∀ a : DerivIndex n k,
          ((A : WkpAmbientOn n k (⊤ : ℝ≥0∞) (Set.univ : Set (Space n))) a : Space n → ℝ)
            =ᵐ[volume] iteratedCoordinateDerivative a.toList (rescaledCompactPeriodicFunction b χ F h)) ∧
        ‖A‖ ≤ D := by
  obtain ⟨D, hD, hbound⟩ := exists_compactPeriodic_scaled_derivative_bound b χ hχ hχc F hF T hT hFp k
  have hB : ContDiff ℝ ∞ (compactPeriodicFamily χ F) := (hχ.comp contDiff_fst.fst).mul hF
  refine ⟨D, hD, fun h hh hh1 => ?_⟩
  obtain ⟨A, hrows, hnorm⟩ := exists_rescaled_wholeTopSobolev_of_scaled_bound
    (phaseFamilyPullback b (fun _ => 0) (compactPeriodicFamily χ F) h)
    (phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const hB h)
    h D hD (hbound h hh hh1)
  refine ⟨A, ?_, hnorm⟩
  intro a
  simpa only [rescaledCompactPeriodicFunction_eq b χ F h hh.ne'] using hrows a

end WeightedCalderon.Profile
