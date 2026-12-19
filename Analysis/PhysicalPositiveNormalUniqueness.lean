module
public import Proof.CalderonPatch.BoundaryNormalField
public import Proof.CalderonN.MetricConnection
public import Proof.CalderonN.MetricPair
public import Proof.CalderonN.ChartBilinear
import Mathlib.Tactic

/-! Positive unit normals to the same genuine tangent kernel are unique.
The first lemma uses only a positive bilinear form and actual linear covector;
the metric specialization derives positivity from the literal SPD matrix.
This is an algebraic prerequisite for shared geodesic initial data, not an
assertion of physical chart overlap or a geodesic/source certificate.
New Codex AI; pinned metric-pair attribution retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem positive_bilinear_unit_normal_unique
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E →L[ℝ] E →L[ℝ] ℝ) (N : E →L[ℝ] ℝ) (v w : E)
    (hPos : ∀ z : E,z≠0 → 0<Q z z)
    (hv : Q v v=1) (hw : Q w w=1)
    (hvN : 0<N v) (hwN : 0<N w)
    (hvT : ∀ z : E,N z=0 → Q v z=0)
    (hwT : ∀ z : E,N z=0 → Q w z=0) : v=w := by
  let h : E := (N w) • v-(N v) • w
  have hN : N h=0 := by
    dsimp only [h]
    rw [map_sub,map_smul,map_smul]
    simp only [smul_eq_mul]
    ring
  have hvh : Q v h=0 := hvT h hN
  have hwh : Q w h=0 := hwT h hN
  have hDecomp : Q h=(N w) • Q v-(N v) • Q w := by
    dsimp only [h]
    rw [map_sub,map_smul,map_smul]
  have hQ : Q h h=0 := by
    rw [hDecomp]
    change (N w)*(Q v h)-(N v)*(Q w h)=0
    rw [hvh,hwh]
    ring
  have hh : h=0 := by
    by_contra hne
    have hp := hPos h hne
    linarith
  have hlin : (N w) • v=(N v) • w := sub_eq_zero.mp hh
  have hnorm : (N w)^2=(N v)^2 := by
    have he := congrArg (fun z : E => Q z z) hlin
    simp only [map_smul,smul_apply,smul_eq_mul,hv,hw,mul_one] at he
    nlinarith only [he]
  have hEq : N w=N v := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hnorm with he|he
    · exact he
    · linarith
  rw [hEq] at hlin
  have he := congrArg (fun z : E => (N v)⁻¹ • z) hlin
  simpa only [smul_smul,inv_mul_cancel₀ hvN.ne',one_smul] using he

theorem physical_metric_positive_unit_normal_unique {n : ℕ}
    (g : MetricField n) (x : X n) (hg : (g x).PosDef)
    (N : X n →L[ℝ] ℝ) (v w : X n)
    (hv : metricPair g x v v=1) (hw : metricPair g x w w=1)
    (hvN : 0<N v) (hwN : 0<N w)
    (hvT : ∀ z : X n,N z=0 → metricPair g x v z=0)
    (hwT : ∀ z : X n,N z=0 → metricPair g x w z=0) : v=w := by
  apply positive_bilinear_unit_normal_unique (metricBilinear g x) N v w
  · intro z hz
    simpa only [metricBilinear_apply] using metricPair_pos_of_posDef hg hz
  · simpa only [metricBilinear_apply] using hv
  · simpa only [metricBilinear_apply] using hw
  · exact hvN
  · exact hwN
  · intro z hz
    simpa only [metricBilinear_apply] using hvT z hz
  · intro z hz
    simpa only [metricBilinear_apply] using hwT z hz

end WeightedCalderon.GreenSource
