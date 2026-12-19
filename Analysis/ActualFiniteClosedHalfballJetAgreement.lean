module
public import ActualClosedTangentScalarReading
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
/-! Actual ambient finite jets agree at EVERY true closed-face point when
two genuine Ck scalar/vector functions agree on a larger closed halfball.
Actual open-interior germ locality and continuity of the true derivatives
give the boundary equality. This transfers top Holder bounds with the
EXACT SAME constant/exponent; no tensor equality certificate is supplied.
Codex AI; attributed Mathlib germ/closure derivative calculus and
the reviewed true halfball closure geometry. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric SobolevSpace
open scoped ContDiff Topology NNReal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin (m+1))

theorem actual_all_finite_jets_eq_on_smaller_closed_halfball
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (P : X) {R r : ℝ} (hR : 0 < R) (hr : r < R)
    (f g : X → F) (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g)
    (hEq : EqOn f g (closedBall P R∩{x | 0 ≤ x (Fin.last m)})) :
    ∀ j ≤ k,EqOn (iteratedFDeriv ℝ j f) (iteratedFDeriv ℝ j g)
      (closedBall P r∩{x | 0 ≤ x (Fin.last m)}) := by
  let O := HalfSpace.upper (m+1)∩ball P R
  have hO : IsOpen O := (HalfSpace.isOpen_upper (m+1)).inter isOpen_ball
  have hEqO : EqOn f g O := by
    intro x hx
    apply hEq
    refine ⟨ball_subset_closedBall hx.2,?_⟩
    have hu := hx.1
    change 0 < x (PDE.Common.lastIndex (n := m+1)) at hu
    simpa [PDE.Common.lastIndex,Fin.last] using hu.le
  intro j hj
  have hJetO : EqOn (iteratedFDeriv ℝ j f) (iteratedFDeriv ℝ j g) O := by
    intro x hx
    have hGerm : f =ᶠ[𝓝 x] g := by
      filter_upwards [hO.mem_nhds hx] with y hy
      exact hEqO hy
    exact (hGerm.iteratedFDeriv ℝ j).eq_of_nhds
  have hClosed := hJetO.closure
    (hf.continuous_iteratedFDeriv (by exact_mod_cast hj))
    (hg.continuous_iteratedFDeriv (by exact_mod_cast hj))
  intro x hx
  apply hClosed
  have hxBall : x ∈ ball P R := lt_of_le_of_lt hx.1 hr
  simpa only [O,inter_comm] using
    actual_open_ball_closed_upper_subset_halfball_closure P R ⟨hxBall,hx.2⟩

theorem actual_finite_closed_halfball_top_holder_transfer
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (P : X) {R r : ℝ} (hR : 0 < R) (hr : r < R)
    (f g : X → F) (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g)
    (hEq : EqOn f g (closedBall P R∩{x | 0 ≤ x (Fin.last m)}))
    (C a : ℝ≥0)
    (hTop : HolderOnWith C a (iteratedFDeriv ℝ k f)
      (closedBall P R∩{x | 0 ≤ x (Fin.last m)})) :
    HolderOnWith C a (iteratedFDeriv ℝ k g)
      (closedBall P r∩{x | 0 ≤ x (Fin.last m)}) := by
  have hJet := actual_all_finite_jets_eq_on_smaller_closed_halfball
    k P hR hr f g hf hg hEq k le_rfl
  have hSub : closedBall P r∩{x : X | 0 ≤ x (Fin.last m)} ⊆
      closedBall P R∩{x : X | 0 ≤ x (Fin.last m)} :=
    fun x hx => ⟨closedBall_subset_closedBall hr.le hx.1,hx.2⟩
  intro x hx y hy
  rw [←hJet hx,←hJet hy]
  exact hTop x (hSub hx) y (hSub hy)

end WeightedCalderon.CriticalRegularity
