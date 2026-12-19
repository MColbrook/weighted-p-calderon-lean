module
public import ActualHalfballAverageTraceError
public import ActualDyadicRadiusNear
import Mathlib.Tactic

/-! True L2 approximation of the constructed boundary scalar at EVERY positive
radius. Actual nested-cell integral monotonicity, exact halfball doubling and
an Archimedean dyadic-radius choice prove the passage from dyadic radii.
Constants precede every actual L2 field and centre. Attributed Mathlib/PDEAtlas
measure and quadratic comparison proofs are reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_nonnegative_setAverage_le_of_volume_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {s t : Set X}
    (hs : 0 < μ.real s) (ht : μ t ≠ ∞) (hst : s ⊆ t)
    {D : ℝ} (hVolume : μ.real t ≤ D*μ.real s)
    {f : X → ℝ} (hf : IntegrableOn f t μ) (hNN : ∀ x,0 ≤ f x) :
    (⨍ x in s,f x ∂μ) ≤ D*(⨍ x in t,f x ∂μ) := by
  have hsFinite : μ s ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono hst) ht.lt_top).ne
  have htNN : 0 ≤ ⨍ x in t,f x ∂μ := average_nonneg hNN
  apply (mul_le_mul_iff_right₀ hs).mp
  calc
    μ.real s*(⨍ x in s,f x ∂μ) = ∫ x in s,f x ∂μ :=
      measure_smul_setAverage (μ := μ) f hsFinite
    _ ≤ ∫ x in t,f x ∂μ :=
      setIntegral_mono_set hf (Filter.Eventually.of_forall hNN)
        (Filter.Eventually.of_forall hst)
    _ = μ.real t*(⨍ x in t,f x ∂μ) :=
      (measure_smul_setAverage (μ := μ) f ht).symm
    _ ≤ (D*μ.real s)*(⨍ x in t,f x ∂μ) :=
      mul_le_mul_of_nonneg_right hVolume htNN
    _ = μ.real s*(D*(⨍ x in t,f x ∂μ)) := by ring

theorem actual_halfball_mean_error_at_all_radii_of_dyadic
    {n : ℕ} [Fact (0 < n)] (u : DerivLp n 2 (HalfSpace.upper n))
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n)
    {R H γ c : ℝ} (hR : 0 < R) (hH : 0 ≤ H) (hγ : 0 ≤ γ)
    (hError : ∀ j : ℕ,
      (⨍ x in ball P (R*(1/2:ℝ)^j),‖u x-c‖^2
        ∂domainMeasure n (HalfSpace.upper n)) ≤ H*(R*(1/2:ℝ)^j)^γ)
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (⨍ x in ball P r,‖u x-c‖^2 ∂domainMeasure n (HalfSpace.upper n)) ≤
      ((2:ℝ)^n*(2:ℝ)^γ)*H*r^γ := by
  let μ := domainMeasure n (HalfSpace.upper n)
  obtain ⟨j,hLower,hUpper⟩ := exists_actual_near_dyadic_radius hr hrR
  let ρ := R*(1/2:ℝ)^j
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρFinite : μ (ball P ρ) ≠ ∞ :=
    (lt_of_le_of_lt (Measure.restrict_le_self (s := HalfSpace.upper n)
      (μ := volume) (ball P ρ)) measure_ball_lt_top).ne
  have h2rFinite : μ (ball P (2*r)) ≠ ∞ :=
    (lt_of_le_of_lt (Measure.restrict_le_self (s := HalfSpace.upper n)
      (μ := volume) (ball P (2*r))) measure_ball_lt_top).ne
  have hVolume : μ.real (ball P ρ) ≤ (2:ℝ)^n*μ.real (ball P r) := by
    have hh := ENNReal.toReal_mono h2rFinite
      (measure_mono (ball_subset_ball hUpper.le) :
        μ (ball P ρ) ≤ μ (ball P (2*r)))
    change μ.real (ball P ρ) ≤ μ.real (ball P (2*r)) at hh
    rw [native_boundary_halfball_real_volume_double P hP r] at hh
    exact hh
  letI : IsFiniteMeasure (μ.restrict (ball P ρ)) :=
    isFiniteMeasure_restrict.mpr hρFinite
  have hLp : MemLp (fun x => u x-c) 2 (μ.restrict (ball P ρ)) :=
    ((Lp.memLp u).mono_measure Measure.restrict_le_self).sub (memLp_const c)
  have hMono := actual_nonnegative_setAverage_le_of_volume_bound
    μ (native_boundary_halfball_real_volume_pos P hP hr) hρFinite
    (ball_subset_ball hLower) hVolume hLp.norm.integrable_sq
    (fun _ => sq_nonneg _)
  calc
    _ ≤ (2:ℝ)^n*(⨍ x in ball P ρ,‖u x-c‖^2 ∂μ) := hMono
    _ ≤ (2:ℝ)^n*(H*ρ^γ) :=
      mul_le_mul_of_nonneg_left (hError j) (by positivity)
    _ ≤ (2:ℝ)^n*(H*(2*r)^γ) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ.le hUpper.le hγ) hH)
        (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]; ring

theorem exists_uniform_actual_halfball_power_trace_error
    {n : ℕ} [Fact (0 < n)] {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ,0 < C ∧
      ∀ (u : DerivLp n 2 (HalfSpace.upper n))
        (P : EuclideanSpace ℝ (Fin n)),P ∈ HalfSpace.boundary n →
      ∀ {R M : ℝ},0 < R → 0 ≤ M →
      (∀ r,0 < r → r ≤ R →
        (⨍ x in ball P r,
          ‖u x-⨍ y in ball P r,u y ∂domainMeasure n (HalfSpace.upper n)‖^2
            ∂domainMeasure n (HalfSpace.upper n)) ≤ M*r^γ) →
      ∃ c : ℝ,
        Tendsto (fun j : ℕ => ⨍ x in ball P (R*(1/2:ℝ)^j),
          u x ∂domainMeasure n (HalfSpace.upper n)) atTop (𝓝 c) ∧
        ∀ r : ℝ,0 < r → r ≤ R →
          (⨍ x in ball P r,‖u x-c‖^2
            ∂domainMeasure n (HalfSpace.upper n)) ≤ C*M*r^γ := by
  obtain ⟨C0,hC0,hTrace⟩ :=
    exists_uniform_actual_halfball_average_trace_error (n := n) hγ
  let C := ((2:ℝ)^n*(2:ℝ)^γ)*C0
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro u P hP R M hR hM hcamp
  obtain ⟨c,hc,hError⟩ := hTrace u P hP hR hM hcamp
  refine ⟨c,hc,?_⟩
  intro r hr hrR
  have hh := actual_halfball_mean_error_at_all_radii_of_dyadic u P hP hR
    (mul_nonneg hC0.le hM) hγ.le hError hr hrR
  exact hh.trans_eq (by dsimp only [C]; ring)

end WeightedCalderon.CriticalRegularity
