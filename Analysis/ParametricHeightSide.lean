module
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-! Genuine local height sign from a positive transverse derivative and the
actual zero face. The proof integrates along the real vertical segment inside
a derivative-positive neighborhood. This geometric lemma constructs the side
relation; it does not supply boundary smoothness of an unknown PDE state.
New Codex AI, adapting the attributed pinned
BoundaryNormalSide mean-value argument to an arbitrary parameter space. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter Metric
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem parametric_height_same_sign_near_zero_face
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E × ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (O : Set E) (hO : IsOpen O) (p : E) (hp : p∈O)
    (hzero : ∀ y∈O,h (y,0)=0)
    (hpositive : 0 < fderiv ℝ h (p,0) (0,1)) :
    ∀ᶠ q in 𝓝 (p,0),
      (0 < h q ↔ 0 < q.2) ∧ (0 ≤ h q ↔ 0 ≤ q.2) := by
  let D := fun q : E × ℝ => fderiv ℝ h q (0,1)
  have hD : Continuous D := (hh.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const hD).mem_nhds hpositive)
  have hNear : ∀ᶠ q : E × ℝ in 𝓝 (p,0),q∈ball (p,0) (ε/2) :=
    isOpen_ball.mem_nhds (mem_ball_self (by positivity))
  have hNearO : ∀ᶠ q : E × ℝ in 𝓝 (p,0),q.1∈O :=
    (hO.preimage continuous_fst).mem_nhds hp
  filter_upwards [hNear,hNearO] with q hq hqO
  have hcoords : dist q.1 p < ε/2 ∧ |q.2| < ε/2 := by
    exact max_lt_iff.mp (by simpa only [mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero] using hq)
  let φ : ℝ → ℝ := fun t => h (q.1,t)
  have hφ (t : ℝ) : HasDerivAt φ (D (q.1,t)) t := by
    have hprod : HasDerivAt (fun s : ℝ => (q.1,s)) ((0 : E),(1 : ℝ)) t :=
      (hasDerivAt_const t q.1).prodMk (hasDerivAt_id t)
    exact (hh.differentiable (by simp) (q.1,t)).hasFDerivAt.comp_hasDerivAt t hprod
  have hDeriv (t : ℝ) (ht : |t| ≤ |q.2|) : 0 < deriv φ t := by
    rw [(hφ t).deriv]
    apply hB
    rw [mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero]
    exact max_lt_iff.mpr ⟨hcoords.1.trans (half_lt_self hε),
      (ht.trans_lt hcoords.2).trans (half_lt_self hε)⟩
  have hMono : StrictMonoOn φ (Icc (-|q.2|) |q.2|) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (hφ t).continuousAt.continuousWithinAt) ?_
    intro t ht
    have ht' : t∈Icc (-|q.2|) |q.2| := interior_subset ht
    exact hDeriv t (abs_le.mpr ht')
  have h0 : (0 : ℝ)∈Icc (-|q.2|) |q.2| := ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
  have ht : q.2∈Icc (-|q.2|) |q.2| := ⟨neg_abs_le _,le_abs_self _⟩
  have hφ0 : φ 0=0 := hzero q.1 hqO
  exact ⟨by simpa only [hφ0,φ] using hMono.lt_iff_lt h0 ht,
    by simpa only [hφ0,φ] using hMono.le_iff_le h0 ht⟩

end WeightedCalderon.GreenSource
