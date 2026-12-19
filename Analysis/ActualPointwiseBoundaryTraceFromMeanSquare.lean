module
public import NativeFlatBoundaryHeightGeometry
public import ActualInteriorBallTraceError
public import LocalHolderMeanSquarePointBound
public import HeightHolderMeanSquareInterpolation
import Mathlib.Tactic

/-! Genuine pointwise approach to an actual physical boundary trace from its
true halfball L2 error and a local height-normalized Holder estimate for the
SAME actual L2 field representative. All ball containments, measure changes,
positive volumes and the balancing radius are derived. No Lebesgue value at
the boundary or chosen good point is supplied. This intermediate theorem's
two quantitative hypotheses are provided by the actual PDE trace and interior
Schauder estimates. Mathlib/PDEAtlas/project proofs attributed. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_boundary_point_power_of_halfball_meanSquare
    {n : ℕ} [Fact (0 < n)] (a γ : ℝ≥0) (ha : 0 < a)
    (hγ : 0 < γ) (hγ1 : γ < 1)
    {κ Ci H : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hCi : 0 ≤ Ci) (hH : 0 ≤ H) :
    ∃ (b : ℝ≥0) (C : ℝ),0 < b ∧ b < 1 ∧ 0 < C ∧
      ∀ (u : DerivLp n 2 (HalfSpace.upper n))
        (G : EuclideanSpace ℝ (Fin n) → ℝ)
        (x : EuclideanSpace ℝ (Fin n)),x ∈ HalfSpace.upper n →
      x (PDE.Common.lastIndex (n := n)) ≤ 1 → ∀ c : ℝ,
      (G =ᵐ[volume.restrict (ball x (κ*x (PDE.Common.lastIndex (n := n))))]
        (fun y => u y)) →
      HolderOnWith
        (Real.toNNReal (Ci/(x (PDE.Common.lastIndex (n := n)))^(a : ℝ))) a G
        (ball x (κ*x (PDE.Common.lastIndex (n := n)))) →
      (⨍ y in ball (nativeFlatBoundaryFoot x)
        (2*x (PDE.Common.lastIndex (n := n))),‖u y-c‖^2
          ∂domainMeasure n (HalfSpace.upper n)) ≤
        H*(2*x (PDE.Common.lastIndex (n := n)))^(γ : ℝ) →
      ‖G x-c‖ ≤ C*(x (PDE.Common.lastIndex (n := n)))^(b : ℝ) := by
  let Ci2 := 2*Ci^2
  let H2 := 2*(2:ℝ)^n*(2:ℝ)^(γ : ℝ)*H
  have hCi2 : 0 ≤ Ci2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have hH2 : 0 ≤ H2 := by dsimp only [H2]; positivity
  obtain ⟨b,C,hb,hb1,hC,hBalance⟩ :=
    exists_power_of_height_holder_and_meanSquare n (Fact.out : 0 < n)
      a γ ha hγ hγ1 hκ hCi2 hH2
  refine ⟨b,C,hb,hb1,hC,?_⟩
  intro u G x hx ht1 c hAE hHolder hMean
  let t := x (PDE.Common.lastIndex (n := n))
  let P := nativeFlatBoundaryFoot x
  have ht : 0 < t := hx
  have hR : 0 < κ*t := mul_pos hκ ht
  have hRadius : κ*t ≤ t := mul_le_of_le_one_left ht.le hκ1
  have hUpper : ball x (κ*t) ⊆ HalfSpace.upper n :=
    native_ball_subset_upper_of_radius_le_height x hRadius
  have huL2 := native_L2_memLp_on_upper_ball u x (κ*t) hUpper
  have hGL2 : MemLp G 2 (volume.restrict (ball x (κ*t))) :=
    MemLp.ae_eq hAE.symm huL2
  have hCoef : 0 ≤ Ci/t^(a : ℝ) :=
    div_nonneg hCi (Real.rpow_nonneg ht.le _)
  apply hBalance t ‖G x-c‖ ht ht1 (norm_nonneg _)
  intro r hr hrLimit
  have hrHeight : r ≤ t := hrLimit.trans hRadius
  have hUpperr : ball x r ⊆ HalfSpace.upper n :=
    native_ball_subset_upper_of_radius_le_height x hrHeight
  have hOuterEq : ((2*t)/r)*r=2*t := by field_simp [hr.ne']
  have hBall : ball x r ⊆ ball P (((2*t)/r)*r) := by
    rw [hOuterEq]
    exact native_ball_subset_boundary_double_height x hx hrHeight
  have hError :=
    actual_interior_ball_mean_error_le_boundary_trace u P
      (nativeFlatBoundaryFoot_mem_boundary x) x hr (div_pos (by positivity) hr)
      hUpperr hBall (by rw [hOuterEq]; exact hMean)
  rw [hOuterEq] at hError
  have hAEsmall : G =ᵐ[volume.restrict (ball x r)] (fun y => u y) :=
    hAE.filter_mono (ae_mono (Measure.restrict_mono (ball_subset_ball hrLimit) le_rfl))
  have hAverage :
      (⨍ y in ball x r,‖G y-c‖^2)=(⨍ y in ball x r,‖u y-c‖^2) := by
    simpa only [Function.comp_def] using
      average_congr (hAEsmall.fun_comp (fun z : ℝ => ‖z-c‖^2))
  have hPoint := actual_point_error_sq_le_holder_and_meanSquare
    G x hR hGL2 hHolder hr hrLimit c
  rw [hAverage,Real.coe_toNNReal _ hCoef] at hPoint
  have hHolderBalance :
      2*((Ci/t^(a : ℝ))*r^(a : ℝ))^2=Ci2*(r/t)^(2*(a : ℝ)) := by
    have hp : (r/t)^(2*(a : ℝ))=(r^(a : ℝ)/t^(a : ℝ))^2 := by
      have hNat := Real.rpow_mul_natCast (div_nonneg hr.le ht.le) (a : ℝ) 2
      norm_num only [Nat.cast_ofNat] at hNat
      rw [show 2*(a : ℝ)=(a : ℝ)*(2:ℝ) by ring,hNat,
        Real.div_rpow hr.le ht.le]
    rw [hp]
    dsimp only [Ci2]
    ring
  have hMeanBalance :
      2*(((2*t)/r)^n*(H*(2*t)^(γ : ℝ)))=
        H2*(t/r)^n*t^(γ : ℝ) := by
    rw [show (2*t)/r=2*(t/r) by ring,mul_pow,
      Real.mul_rpow (by norm_num : (0:ℝ)≤2) ht.le]
    dsimp only [H2]
    ring
  calc
    _ ≤ 2*((Ci/t^(a : ℝ))*r^(a : ℝ))^2+
        2*(((2*t)/r)^n*(H*(2*t)^(γ : ℝ))) :=
      hPoint.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hError (by norm_num)))
    _ = _ := by rw [hHolderBalance,hMeanBalance]

end WeightedCalderon.CriticalRegularity
