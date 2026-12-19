module
public import ActualBoundaryHalfballAverageComparison
public import PDE.Elliptic.Regularity.Interior.Schauder.Campanato.Quadratic
import Mathlib.Tactic

/-! The boundary average limit has genuine L2 approximation by the same scalar.
The constant precedes all fields, centres, radii and mean-square amplitudes.
This is a consequence of constructed average limits and the true finite-cell
quadratic comparison, not an assumed boundary trace. Mathlib/PDEAtlas and
the project's credited geometric proofs are reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_uniform_actual_halfball_average_trace_error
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
        ∀ j : ℕ,
          (⨍ x in ball P (R*(1/2:ℝ)^j),
            ‖u x-c‖^2 ∂domainMeasure n (HalfSpace.upper n)) ≤
          C*M*(R*(1/2:ℝ)^j)^γ := by
  have hθ : (1/2:ℝ)^(γ/2) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hden : 0 < 1-(1/2:ℝ)^(γ/2) := sub_pos.mpr hθ
  let D : ℝ := (2:ℝ)^n/(1-(1/2:ℝ)^(γ/2))
  let C : ℝ := 2*(1+D^2)
  have hD : 0 ≤ D := div_nonneg (by positivity) hden.le
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro u P hP R M hR hM hcamp
  obtain ⟨c,hc,hError⟩ :=
    exists_actual_halfball_power_average_limit u P hP hR hM hγ hcamp
  refine ⟨c,hc,?_⟩
  intro j
  let μ := domainMeasure n (HalfSpace.upper n)
  let r : ℝ := R*(1/2:ℝ)^j
  let m : ℝ := ⨍ x in ball P r,u x ∂μ
  have hr : 0 < r := by dsimp only [r]; positivity
  have hrR : r ≤ R :=
    mul_le_of_le_one_right hR.le
      (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have hsFinite : μ (ball P r) ≠ ∞ :=
    (lt_of_le_of_lt (Measure.restrict_le_self (s := HalfSpace.upper n)
      (μ := volume) (ball P r)) measure_ball_lt_top).ne
  have hs0 : μ (ball P r) ≠ 0 := by
    intro hz
    have hp := native_boundary_halfball_real_volume_pos P hP hr
    change 0 < μ.real (ball P r) at hp
    simp only [measureReal_def,hz,ENNReal.toReal_zero] at hp
    exact (lt_irrefl (0:ℝ)) hp
  letI : IsFiniteMeasure (μ.restrict (ball P r)) :=
    isFiniteMeasure_restrict.mpr hsFinite
  have hu : MemLp (fun x => u x) 2 (μ.restrict (ball P r)) :=
    (Lp.memLp u).mono_measure Measure.restrict_le_self
  have hSplit := PDE.Elliptic.Regularity.Campanato.setAverage_norm_sub_sq_le
    (μ := μ) (s := ball P r) (f := fun x => u x) (g := fun _ => m)
    hu (memLp_const m) c
  have hpow : (r^(γ/2))^2=r^γ := by
    rw [pow_two,← Real.rpow_add hr]
    congr 1
    ring
  have hb : ‖m-c‖ ≤ (D*Real.sqrt M)*r^(γ/2) := by
    calc
      _ = ‖c-m‖ := norm_sub_rev _ _
      _ ≤ ((2:ℝ)^n*Real.sqrt M/(1-(1/2:ℝ)^(γ/2)))*r^(γ/2) := hError j
      _ = _ := by dsimp only [D]; ring
  have hbSq : ‖m-c‖^2 ≤ D^2*M*r^γ := by
    calc
      _ ≤ ((D*Real.sqrt M)*r^(γ/2))^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = _ := by rw [mul_pow,mul_pow,Real.sq_sqrt hM,hpow]
  have hCamp := hcamp r hr hrR
  change (⨍ x in ball P r,‖u x-c‖^2 ∂μ) ≤ C*M*r^γ
  calc
    _ ≤ 2*(⨍ x in ball P r,‖u x-m‖^2 ∂μ)+2*‖m-c‖^2 := by
      simpa only [setAverage_const hs0 hsFinite] using hSplit
    _ ≤ 2*(M*r^γ)+2*(D^2*M*r^γ) :=
      add_le_add (mul_le_mul_of_nonneg_left hCamp (by norm_num))
        (mul_le_mul_of_nonneg_left hbSq (by norm_num))
    _ = _ := by dsimp only [C]; ring

end WeightedCalderon.CriticalRegularity
