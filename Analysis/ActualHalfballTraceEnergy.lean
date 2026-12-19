module
public import ActualHalfballPowerTraceError
import Mathlib.Tactic

/-! True L2 global energy bounds control physical halfball means and the
constructed boundary trace value. Infinite halfspace L1 membership is never
used. Attributed Mathlib L2 norm/integral and finite-cell quadratic proofs,
PDEAtlas comparison and actual project halfball geometry reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_L2_average_norm_sq_le_global
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (u : Lp ℝ 2 μ) (s : Set X) :
    (⨍ x in s,‖u x‖^2 ∂μ) ≤ (μ.real s)⁻¹*‖u‖^2 := by
  rw [setAverage_eq,smul_eq_mul,Lp.norm_sq_eq_integral_norm_sq]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (Lp.memLp u).norm.integrable_sq
      (Filter.Eventually.of_forall fun _ => sq_nonneg _))
    (inv_nonneg.mpr measureReal_nonneg)

theorem actual_halfball_trace_norm_sq_le_energy
    {n : ℕ} [Fact (0 < n)] (u : DerivLp n 2 (HalfSpace.upper n))
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n)
    {R H γ c : ℝ} (hR : 0 < R)
    (hError : (⨍ x in ball P R,‖u x-c‖^2
      ∂domainMeasure n (HalfSpace.upper n)) ≤ H*R^γ) :
    ‖c‖^2 ≤ 2*(H*R^γ)+
      2*((domainMeasure n (HalfSpace.upper n)).real (ball P R))⁻¹*‖u‖^2 := by
  let μ := domainMeasure n (HalfSpace.upper n)
  have hsPos : 0 < μ.real (ball P R) :=
    native_boundary_halfball_real_volume_pos P hP hR
  have hsFinite : μ (ball P R) ≠ ∞ :=
    (lt_of_le_of_lt (Measure.restrict_le_self (s := HalfSpace.upper n)
      (μ := volume) (ball P R)) measure_ball_lt_top).ne
  have hs0 : μ (ball P R) ≠ 0 := by
    intro hz
    simp only [measureReal_def,hz,ENNReal.toReal_zero] at hsPos
    exact (lt_irrefl (0:ℝ)) hsPos
  letI : IsFiniteMeasure (μ.restrict (ball P R)) :=
    isFiniteMeasure_restrict.mpr hsFinite
  have hu : MemLp (fun x => u x) 2 (μ.restrict (ball P R)) :=
    (Lp.memLp u).mono_measure Measure.restrict_le_self
  have hSplit := PDE.Elliptic.Regularity.Campanato.setAverage_norm_sub_sq_le
    (μ := μ) (s := ball P R) (f := fun _ => c) (g := fun x => u x)
    (memLp_const c) hu (0:ℝ)
  rw [setAverage_const hs0 hsFinite] at hSplit
  simp only [sub_zero] at hSplit
  have hReverse : (fun x => ‖c-u x‖^2)=(fun x => ‖u x-c‖^2) := by
    funext x
    rw [norm_sub_rev]
  rw [hReverse] at hSplit
  have hMean := actual_L2_average_norm_sq_le_global μ u (ball P R)
  calc
    _ ≤ 2*(⨍ x in ball P R,‖u x-c‖^2 ∂μ)+
        2*(⨍ x in ball P R,‖u x‖^2 ∂μ) := hSplit
    _ ≤ 2*(H*R^γ)+2*((μ.real (ball P R))⁻¹*‖u‖^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hError (by norm_num))
        (mul_le_mul_of_nonneg_left hMean (by norm_num))
    _ = _ := by ring

end WeightedCalderon.CriticalRegularity
