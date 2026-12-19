module
public import DenseFamilyJetSmoothness

/-! A weak scalar derivative with a genuinely OPERATOR-NORM continuous
candidate derivative is the true Frechet derivative of an operator-valued
map. The mean-value remainder is uniform in every source vector, so this
works for infinite-dimensional source spaces. This lemma does not infer
strong regularity from separate differentiability alone. The real
mean-value argument follows the attributed dense Taylor strategy in the
import; no PDE or boundary estimate is supplied here. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter Asymptotics
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Topology
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


local instance operatorWeakDualNormedAddCommGroup : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance operatorWeakDualNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance operatorWeakDerivativeNormedAddCommGroup :
    NormedAddCommGroup (Space n →L[ℝ] (E →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance operatorWeakDerivativeNormedSpace :
    NormedSpace ℝ (Space n →L[ℝ] (E →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedSpace
 theorem hasFDerivAt_operator_of_scalar_derivatives
    (U : Set (Space n)) (hU : IsOpen U)
    (K : Space n → E →L[ℝ] ℝ)
    (D : Space n → Space n →L[ℝ] (E →L[ℝ] ℝ))
    (hweak : ∀ y ∈ U,∀ v : E,HasFDerivAt (fun t => K t v) ((D y).flip v) y)
    {x : Space n} (hx : x ∈ U) (hD : ContinuousAt D x) :
    HasFDerivAt K (D x) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hevent : ∀ᶠ y in 𝓝 x,y ∈ U ∧ ‖D y-D x‖ < ε :=
    (show ∀ᶠ y in 𝓝 x,y ∈ U from hU.mem_nhds hx).and (by
      have ht : ContinuousAt (fun y => ‖D y-D x‖) x :=
        (hD.sub continuousAt_const).norm
      have hv : ‖D x-D x‖ < ε := by simpa using hε
      exact ht.eventually (gt_mem_nhds hv))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hevent
  filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < r/2)] with y hy
  have hsmall : Metric.closedBall x ‖y-x‖ ⊆ Metric.ball x r := by
    apply Metric.closedBall_subset_ball
    have ht : ‖y-x‖ < r/2 := by simpa only [Metric.mem_ball,dist_eq_norm] using hy
    linarith
  have himage (v : E) :
      ‖K y v-K x v-(D x (y-x)) v‖ ≤ ε*‖y-x‖*‖v‖ := by
    let f : Space n → ℝ := fun t => K t v
    have hdiff (t : Space n) (ht : t ∈ Metric.closedBall x ‖y-x‖) :
        DifferentiableAt ℝ f t := (hweak t (hball (hsmall ht)).1 v).differentiableAt
    have hderiv (t : Space n) (ht : t ∈ Metric.closedBall x ‖y-x‖) :
        ‖fderiv ℝ f t-fderiv ℝ f x‖ ≤ ε*‖v‖ := by
      rw [(hweak t (hball (hsmall ht)).1 v).fderiv,(hweak x hx v).fderiv]
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro w
      change ‖(D t w) v-(D x w) v‖ ≤ ε*‖v‖*‖w‖
      calc
        _ = ‖((D t-D x) w) v‖ := rfl
        _ ≤ ‖(D t-D x) w‖*‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖D t-D x‖*‖w‖)*‖v‖ := by gcongr;exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ (ε*‖w‖)*‖v‖ := by gcongr;exact (hball (hsmall ht)).2.le
        _ = _ := by ring
    have hxball : x ∈ Metric.closedBall x ‖y-x‖ := Metric.mem_closedBall_self (norm_nonneg _)
    have hyball : y ∈ Metric.closedBall x ‖y-x‖ := by exact le_of_eq (dist_eq_norm _ _)
    have hb := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
      hdiff hderiv hxball hyball
    rw [(hweak x hx v).fderiv] at hb
    exact hb.trans_eq (by ring)
  change ‖K y-K x-D x (y-x)‖ ≤ ε*‖y-x‖
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  exact himage

end WeightedCalderon.GreenSource
