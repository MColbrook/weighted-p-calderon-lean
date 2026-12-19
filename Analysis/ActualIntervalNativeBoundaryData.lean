module
public import FullPaperBallSourceDomain
public import ActualC1BoundaryDatum
public import OriginalContinuousBoundaryTrace
/-! A true interval in Euclidean one-space and the entire native boundary data.
Every fractional datum has an affine lift because the actual frontier is the
two endpoints. No regularity or trace certificate is imposed on a datum.
Codex AI; native trace foundations attributed in imports. -/
@[expose] public noncomputable section
namespace WeightedCalderon.OneDimensional
open Set MeasureTheory
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def point (t : ℝ) : Space 1 := WithLp.toLp 2 (fun _ : Fin 1 => t)

theorem point_coord (x : Space 1) : point (x 0)=x := by
  apply PiLp.ext
  intro i
  have hi : i=(0 : Fin 1) := Subsingleton.elim _ _
  subst i
  rfl

theorem norm_eq_abs_coord (x : Space 1) : ‖x‖=|x 0| := by
  have he : x=EuclideanSpace.single (0 : Fin 1) (x 0) := by
    apply PiLp.ext
    intro i
    have hi : i=(0 : Fin 1) := Subsingleton.elim _ _
    subst i
    simp
  rw [he]
  exact PiLp.norm_single 2 (fun _ : Fin 1 => ℝ) 0 (x 0)

theorem norm_sub_point (x : Space 1) (t : ℝ) : ‖x-point t‖=|x 0-t| := by
  rw [norm_eq_abs_coord]
  rfl

def intervalDomain (a b : ℝ) (hab : a<b) : SmoothBoundedDomain 1 :=
  PalomarPaper.toSourceDomain
    (PalomarPaper.ballSmoothBoundedDomain (point ((a+b)/2)) ((b-a)/2) (by linarith))

theorem mem_intervalDomain (a b : ℝ) (hab : a<b) (x : Space 1) :
    x∈((intervalDomain a b hab).carrier : Set (Space 1)) ↔ a<x 0 ∧ x 0<b := by
  change x∈Metric.ball (point ((a+b)/2)) ((b-a)/2) ↔ _
  rw [Metric.mem_ball,dist_eq_norm,norm_sub_point,abs_lt]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem frontier_intervalDomain (a b : ℝ) (hab : a<b) (x : Space 1) :
    x∈frontier ((intervalDomain a b hab).carrier : Set (Space 1)) ↔
      x=point a ∨ x=point b := by
  have hr : 0<(b-a)/2 := by linarith
  change x∈frontier (Metric.ball (point ((a+b)/2)) ((b-a)/2)) ↔ _
  rw [frontier_ball _ hr.ne',Metric.mem_sphere,dist_eq_norm,norm_sub_point]
  constructor
  · intro hx
    have hs := congrArg (fun t : ℝ => t^2) hx
    rw [sq_abs] at hs
    have hz : (x 0-a)*(x 0-b)=0 := by nlinarith
    rcases mul_eq_zero.mp hz with ha | hb
    · left
      have hx0 : x 0=a := by linarith
      rw [← point_coord x,hx0]
    · right
      have hx0 : x 0=b := by linarith
      rw [← point_coord x,hx0]
  · rintro (rfl | rfl)
    · change |a-(a+b)/2|=(b-a)/2
      rw [show a-(a+b)/2 = -((b-a)/2) by ring,abs_neg,abs_of_pos hr]
    · change |b-(a+b)/2|=(b-a)/2
      rw [show b-(a+b)/2 = (b-a)/2 by ring,abs_of_pos hr]

def affineLift (a b A B : ℝ) (x : Space 1) : ℝ :=
  A+((B-A)/(b-a))*(x 0-a)

theorem affineLift_contDiff (a b A B : ℝ) :
    ContDiff ℝ ∞ (affineLift a b A B) := by
  have hx : ContDiff ℝ ∞ (fun x : Space 1 => x 0) :=
    (PiLp.proj 2 (fun _ : Fin 1 => ℝ) (𝕜 := ℝ) (0 : Fin 1)).contDiff
  exact contDiff_const.add (contDiff_const.mul (hx.sub contDiff_const))

theorem affineLift_endpoints (a b : ℝ) (hab : a<b) (A B : ℝ) :
    affineLift a b A B (point a)=A ∧ affineLift a b A B (point b)=B := by
  have hn : b-a≠0 := by linarith
  constructor
  · simp [affineLift,point]
  · change A+((B-A)/(b-a))*(b-a)=B
    rw [div_mul_cancel₀ _ hn]
    ring

theorem geometricTrace_eq_of_frontier_eq {p : ℝ} [Fact (1≤ENNReal.ofReal p)]
    (D : SmoothBoundedDomain 1) (u v : Space 1 → ℝ)
    (hu : MemW1p D.carrier p u (gradient u))
    (hv : MemW1p D.carrier p v (gradient v))
    (huc : Continuous u) (hvc : Continuous v)
    (heq : EqOn u v (frontier (D.carrier : Set (Space 1)))) :
    geometricTrace D hu=geometricTrace D hv := by
  apply Lp.ext
  have hutr := geometricTrace_ae_eq_of_continuousOn D hu huc.continuousOn
  have hvtr := geometricTrace_ae_eq_of_continuousOn D hv hvc.continuousOn
  filter_upwards [hutr,hvtr,
    ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure 0)
      (isClosed_frontier : IsClosed (frontier (D.carrier : Set (Space 1)))).measurableSet]
    with x hx hy hfront
  exact hx.trans ((heq hfront).trans hy.symm)

theorem exists_affine_lift_of_every_native_datum {p : ℝ}
    [Fact (1≤ENNReal.ofReal p)] (a b : ℝ) (hab : a<b)
    (F : BoundaryData (intervalDomain a b hab) p) :
    ∃ A B : ℝ,
      geometricTrace (intervalDomain a b hab)
        (actual_global_C1_memW1p (intervalDomain a b hab) p
          (affineLift a b A B) ((affineLift_contDiff a b A B).of_le (by norm_num))) =
        boundaryValue (intervalDomain a b hab) F := by
  let D := intervalDomain a b hab
  let A := (boundaryValue D F : Space 1 → ℝ) (point a)
  let B := (boundaryValue D F : Space 1 → ℝ) (point b)
  refine ⟨A,B,?_⟩
  apply Lp.ext
  have ht := geometricTrace_ae_eq_of_continuousOn D
    (actual_global_C1_memW1p D p (affineLift a b A B)
      ((affineLift_contDiff a b A B).of_le (by norm_num)))
    (affineLift_contDiff a b A B).continuous.continuousOn
  filter_upwards [ht,
    ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure 0)
      (isClosed_frontier : IsClosed (frontier (D.carrier : Set (Space 1)))).measurableSet]
    with x hx hfront
  rw [hx]
  rcases (frontier_intervalDomain a b hab x).mp hfront with rfl | rfl
  · exact (affineLift_endpoints a b hab A B).1
  · exact (affineLift_endpoints a b hab A B).2

end WeightedCalderon.OneDimensional
end
