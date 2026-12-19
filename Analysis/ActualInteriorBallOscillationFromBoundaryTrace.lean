module
public import ActualHalfballTraceEnergy
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! Actual original L2 energy on a physical interior ball is controlled by a
true boundary trace approximation and that trace value. All measure changes,
Haar volume comparisons and local integrability are derived; the containing
ball/upper-halfspace hypotheses are ordinary geometry, not a PDE or energy
certificate. Mathlib/PDEAtlas/project true measure calculus reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Module SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_interior_ball_oscillation_le_boundary_trace
    {n : ℕ} [Fact (0 < n)] (u : DerivLp n 2 (HalfSpace.upper n))
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n)
    (x : EuclideanSpace ℝ (Fin n)) {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hUpper : ball x r ⊆ HalfSpace.upper n)
    (hBall : ball x r ⊆ ball P (κ*r))
    {H γ c : ℝ}
    (hError : (⨍ y in ball P (κ*r),‖u y-c‖^2
      ∂domainMeasure n (HalfSpace.upper n)) ≤ H*(κ*r)^γ) :
    (⨍ y in ball x r,‖u y-⨍ z in ball x r,u z‖^2) ≤ κ^n*(H*(κ*r)^γ) := by
  let μ := domainMeasure n (HalfSpace.upper n)
  have hRestrict : μ.restrict (ball x r)=volume.restrict (ball x r) := by
    change (volume.restrict (HalfSpace.upper n)).restrict (ball x r)=
      volume.restrict (ball x r)
    rw [Measure.restrict_restrict isOpen_ball.measurableSet,inter_eq_left.mpr hUpper]
  have hSmallReal : μ.real (ball x r)=volume.real (ball x r) := by
    change (volume.restrict (HalfSpace.upper n)).real (ball x r)=
      volume.real (ball x r)
    simp only [measureReal_def,Measure.restrict_apply isOpen_ball.measurableSet,
      inter_eq_left.mpr hUpper]
  have hsPos : 0 < μ.real (ball x r) := by
    rw [hSmallReal]
    exact ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  have hsFinite : μ (ball x r) ≠ ∞ :=
    (lt_of_le_of_lt (Measure.restrict_le_self (s := HalfSpace.upper n)
      (μ := volume) (ball x r)) measure_ball_lt_top).ne
  have htFinite : μ (ball P (κ*r)) ≠ ∞ :=
    (lt_of_le_of_lt (Measure.restrict_le_self (s := HalfSpace.upper n)
      (μ := volume) (ball P (κ*r))) measure_ball_lt_top).ne
  have hs0 : μ (ball x r) ≠ 0 := by
    intro hz
    simp only [measureReal_def,hz,ENNReal.toReal_zero] at hsPos
    exact (lt_irrefl (0:ℝ)) hsPos
  have hScale : volume.real (ball P (κ*r))=κ^n*volume.real (ball x r) := by
    have hh := Measure.addHaar_ball_mul_of_pos
      (volume : Measure (EuclideanSpace ℝ (Fin n))) P hκ r
    rw [← Measure.addHaar_ball_center volume x r] at hh
    have hReal := congrArg ENNReal.toReal hh
    simpa only [measureReal_def,finrank_euclideanSpace,Fintype.card_fin,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hκ.le n)] using hReal
  have hVolume : μ.real (ball P (κ*r)) ≤ κ^n*μ.real (ball x r) := by
    rw [native_boundary_ball_upper_real_volume P hP (κ*r),hScale,hSmallReal]
    have hn : 0 ≤ κ^n*volume.real (ball x r) :=
      mul_nonneg (pow_nonneg hκ.le n) measureReal_nonneg
    linarith only [hn]
  letI : IsFiniteMeasure (μ.restrict (ball x r)) :=
    isFiniteMeasure_restrict.mpr hsFinite
  letI : IsFiniteMeasure (μ.restrict (ball P (κ*r))) :=
    isFiniteMeasure_restrict.mpr htFinite
  have huS : MemLp (fun y => u y) 2 (μ.restrict (ball x r)) :=
    (Lp.memLp u).mono_measure Measure.restrict_le_self
  have huT : MemLp (fun y => u y-c) 2 (μ.restrict (ball P (κ*r))) :=
    ((Lp.memLp u).mono_measure Measure.restrict_le_self).sub (memLp_const c)
  have hMono := actual_nonnegative_setAverage_le_of_volume_bound μ hsPos htFinite
    hBall hVolume huT.norm.integrable_sq (fun _ => sq_nonneg _)
  have hInside : (⨍ y in ball x r,‖u y-c‖^2 ∂μ) ≤ κ^n*(H*(κ*r)^γ) :=
    hMono.trans (mul_le_mul_of_nonneg_left hError (pow_nonneg hκ.le n))
  have hOsc := PDE.Elliptic.Regularity.Campanato.setAverage_norm_sub_average_sq_le huS c
  have hAvg : (⨍ y in ball x r,‖u y-c‖^2 ∂μ)=(⨍ y in ball x r,‖u y-c‖^2) := by
    simp only [setAverage_eq,hSmallReal,hRestrict]
  have hMean : (⨍ y in ball x r,u y ∂μ)=(⨍ y in ball x r,u y) := by
    simp only [setAverage_eq,hSmallReal,hRestrict]
  have hOscAvg : (⨍ y in ball x r,‖u y-⨍ z in ball x r,u z ∂μ‖^2 ∂μ)=
      (⨍ y in ball x r,‖u y-⨍ z in ball x r,u z‖^2) := by
    simp only [hMean,setAverage_eq,hSmallReal,hRestrict]
  rw [hAvg,hOscAvg] at hOsc
  exact hOsc.trans (by simpa only [hAvg] using hInside)

end WeightedCalderon.CriticalRegularity
