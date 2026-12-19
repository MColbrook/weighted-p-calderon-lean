module
public import ActualPointwiseBoundaryTraceFromMeanSquare
/-! Sharp scalar boundary reconstruction from a uniform local Holder bound.
A fixed proportion of the actual height suffices when the interior Holder
constant does not blow up at the boundary and the true halfball mean-square
error has exponent twice the desired exponent. The SAME exponent is retained.
No PDE, pointwise boundary value of an Lp class or good-point choice is assumed.
Codex AI; attributed actual ball/halfball averaging,
positive-volume and weak-field representative lemmas are reused unchanged. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_boundary_point_same_holder_power_of_halfball_meanSquare
    {n : ℕ} [Fact (0 < n)] (a : ℝ≥0)
    {κ Ci H : ℝ} (hκ : 0<κ) (hκ1 : κ≤1) (hCi : 0≤Ci) (hH : 0≤H) :
    ∃ C : ℝ,0<C ∧
      ∀ (u : DerivLp n 2 (HalfSpace.upper n))
        (G : EuclideanSpace ℝ (Fin n)→ℝ)
        (x : EuclideanSpace ℝ (Fin n)),x∈HalfSpace.upper n → ∀ c : ℝ,
      (G =ᵐ[volume.restrict
        (ball x (κ*x (PDE.Common.lastIndex (n := n))))] (fun y => u y)) →
      HolderOnWith (Real.toNNReal Ci) a G
        (ball x (κ*x (PDE.Common.lastIndex (n := n)))) →
      (⨍ y in ball (nativeFlatBoundaryFoot x)
        (2*x (PDE.Common.lastIndex (n := n))),‖u y-c‖^2
          ∂domainMeasure n (HalfSpace.upper n)) ≤
        H*(2*x (PDE.Common.lastIndex (n := n)))^(2*(a : ℝ)) →
      ‖G x-c‖ ≤ C*(x (PDE.Common.lastIndex (n := n)))^(a : ℝ) := by
  let D : ℝ := 2*(Ci*κ^(a : ℝ))^2+
    2*(2/κ)^n*H*(2:ℝ)^(2*(a : ℝ))
  have hD : 0≤D := by dsimp only [D]; positivity
  let C : ℝ := Real.sqrt D+1
  have hC : 0<C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro u G x hx c hAE hHolder hMean
  let t := x (PDE.Common.lastIndex (n := n))
  let P := nativeFlatBoundaryFoot x
  let r := κ*t
  have ht : 0<t := hx
  have hr : 0<r := mul_pos hκ ht
  have hrHeight : r≤t := mul_le_of_le_one_left ht.le hκ1
  have hUpper : ball x r⊆HalfSpace.upper n :=
    native_ball_subset_upper_of_radius_le_height x hrHeight
  have huL2 := native_L2_memLp_on_upper_ball u x r hUpper
  have hGL2 : MemLp G 2 (volume.restrict (ball x r)) :=
    MemLp.ae_eq hAE.symm huL2
  have hOuterEq : (2/κ)*r=2*t := by dsimp only [r]; field_simp [hκ.ne'] <;> ring
  have hBall : ball x r⊆ball P ((2/κ)*r) := by
    rw [hOuterEq]
    exact native_ball_subset_boundary_double_height x hx hrHeight
  have hError := actual_interior_ball_mean_error_le_boundary_trace u P
    (nativeFlatBoundaryFoot_mem_boundary x) x hr (div_pos (by norm_num) hκ)
      hUpper hBall (by rw [hOuterEq]; exact hMean)
  rw [hOuterEq] at hError
  have hAverage :
      (⨍ y in ball x r,‖G y-c‖^2)=(⨍ y in ball x r,‖u y-c‖^2) := by
    simpa only [Function.comp_def] using
      average_congr (hAE.fun_comp (fun z : ℝ => ‖z-c‖^2))
  have hPoint := actual_point_error_sq_le_holder_and_meanSquare
    G x hr hGL2 hHolder hr le_rfl c
  rw [hAverage,Real.coe_toNNReal _ hCi] at hPoint
  have hHolderPower :
      (Ci*r^(a : ℝ))^2=(Ci*κ^(a : ℝ))^2*t^(2*(a : ℝ)) := by
    dsimp only [r]
    simp only [Real.mul_rpow hκ.le ht.le,mul_pow]
    rw [← Real.rpow_mul_natCast ht.le (a : ℝ) 2]
    norm_num only [Nat.cast_ofNat]
    ring
  have hSquare : ‖G x-c‖^2≤D*t^(2*(a : ℝ)) := by
    calc
      _ ≤ 2*(Ci*r^(a : ℝ))^2+
          2*((2/κ)^n*(H*(2*t)^(2*(a : ℝ)))) :=
        hPoint.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hError (by norm_num)))
      _ = _ := by
        rw [hHolderPower,Real.mul_rpow (by norm_num : (0:ℝ)≤2) ht.le]
        dsimp only [D]
        ring
  have hRootSquare :
      (Real.sqrt D*t^(a : ℝ))^2=D*t^(2*(a : ℝ)) := by
    rw [mul_pow,Real.sq_sqrt hD,← Real.rpow_mul_natCast ht.le (a : ℝ) 2]
    norm_num only [Nat.cast_ofNat]
    ring
  have hRootNN : 0≤Real.sqrt D*t^(a : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ht.le _)
  have hRoot : ‖G x-c‖≤Real.sqrt D*t^(a : ℝ) := by
    nlinarith only [hSquare,hRootSquare,hRootNN]
  exact hRoot.trans (mul_le_mul_of_nonneg_right
    (by dsimp only [C]; linarith) (Real.rpow_nonneg ht.le _))

end WeightedCalderon.CriticalRegularity
