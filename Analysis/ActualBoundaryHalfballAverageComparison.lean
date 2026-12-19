module
public import ActualBoundaryHalfballAverageLimit
import Mathlib.Tactic

/-! Actual physical halfball average comparison and power-form error for the
constructed boundary average limit. Translation invariance, the literal
halfball volume, geometric nesting and true L2 integrability discharge the
measure hypotheses. Adapted with attribution from pinned PDEAtlas
Campanato/Averages.lean and project actual halfball geometry. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem native_boundary_halfball_real_volume_center
    {n : ℕ} [Fact (0 < n)]
    (P Q : EuclideanSpace ℝ (Fin n))
    (hP : P ∈ HalfSpace.boundary n) (hQ : Q ∈ HalfSpace.boundary n) (r : ℝ) :
    (domainMeasure n (HalfSpace.upper n)).real (ball P r) =
      (domainMeasure n (HalfSpace.upper n)).real (ball Q r) := by
  rw [native_boundary_ball_upper_real_volume P hP r,
    native_boundary_ball_upper_real_volume Q hQ r,
    Measure.addHaar_real_ball_center volume P r,
    Measure.addHaar_real_ball_center volume Q r]

theorem actual_halfball_average_sub_le_double
    {n : ℕ} [Fact (0 < n)] (u : DerivLp n 2 (HalfSpace.upper n))
    (P Q : EuclideanSpace ℝ (Fin n))
    (hP : P ∈ HalfSpace.boundary n) (hQ : Q ∈ HalfSpace.boundary n)
    {r : ℝ} (hr : 0 < r) (hsub : ball Q r ⊆ ball P (2*r)) (c : ℝ) :
    ‖(⨍ x in ball Q r,u x ∂domainMeasure n (HalfSpace.upper n))-c‖ ≤
      (2:ℝ)^n*
        ⨍ x in ball P (2*r),‖u x-c‖ ∂domainMeasure n (HalfSpace.upper n) := by
  let μ := domainMeasure n (HalfSpace.upper n)
  have hs : 0 < μ.real (ball Q r) :=
    native_boundary_halfball_real_volume_pos Q hQ hr
  have ht : μ (ball P (2*r)) ≠ ∞ :=
    (lt_of_le_of_lt (Measure.restrict_le_self (s := HalfSpace.upper n)
      (μ := volume) (ball P (2*r))) measure_ball_lt_top).ne
  have hf : IntegrableOn (fun x => u x) (ball P (2*r)) μ :=
    integrableOn_Lp_of_measure_ne_top u (by norm_num) ht
  have hscale : μ.real (ball P (2*r)) = (2:ℝ)^n*μ.real (ball Q r) := by
    rw [native_boundary_halfball_real_volume_double P hP r,
      native_boundary_halfball_real_volume_center P Q hP hQ r]
  have hh := actual_nested_average_integral_comparison μ hs ht hsub hf c
  have hav :
      (∫ x in ball P (2*r),‖u x-c‖ ∂μ) =
        μ.real (ball P (2*r))*(⨍ x in ball P (2*r),‖u x-c‖ ∂μ) :=
    (measure_smul_setAverage (μ := μ) (fun x => ‖u x-c‖) ht).symm
  rw [hav,hscale] at hh
  exact (mul_le_mul_iff_right₀ hs).mp
    (by simpa only [mul_comm,mul_left_comm,mul_assoc] using hh)

theorem exists_actual_halfball_power_average_limit
    {n : ℕ} [Fact (0 < n)] (u : DerivLp n 2 (HalfSpace.upper n))
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n)
    {R M γ : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hγ : 0 < γ)
    (hcamp : ∀ r,0 < r → r ≤ R →
      (⨍ x in ball P r,
        ‖u x-⨍ y in ball P r,u y ∂domainMeasure n (HalfSpace.upper n)‖^2
          ∂domainMeasure n (HalfSpace.upper n)) ≤ M*r^γ) :
    ∃ c : ℝ,
      Tendsto (fun j : ℕ => ⨍ x in ball P (R*(1/2:ℝ)^j),
        u x ∂domainMeasure n (HalfSpace.upper n)) atTop (𝓝 c) ∧
      ∀ j : ℕ,
        ‖c-⨍ x in ball P (R*(1/2:ℝ)^j),
          u x ∂domainMeasure n (HalfSpace.upper n)‖ ≤
        ((2:ℝ)^n*Real.sqrt M/(1-(1/2:ℝ)^(γ/2)))*(R*(1/2:ℝ)^j)^(γ/2) := by
  obtain ⟨c,hc,hBound⟩ :=
    exists_actual_halfball_dyadic_limit_of_meanSquare u P hP hR hM hγ hcamp
  refine ⟨c,hc,?_⟩
  intro j
  apply (hBound j).trans_eq
  rw [Real.mul_rpow hR.le (by positivity),
    ← Real.rpow_pow_comm (by norm_num)]
  ring

end WeightedCalderon.CriticalRegularity
