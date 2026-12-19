module
public import OriginalNoncriticalChartBootstrapState
public import ActualFiniteChartPhysicalScalarTransfer
public import ActualRelativeScalarSuccessor
public import ActualClosedDomainScalarGradientAgreement

/-! Retained ORIGINAL source state: actual finite ambient gradient reading
on a true shrinking closed chart halfcore gives an actual compact physical
SCALAR of the successor order, agreeing in VALUE and ACTUAL GRADIENT with
the SAME original F on the true closure near P. Only the true scalar's
literal gradient is used; no arbitrary vector integration or side/atlas
certificate. All-finite readings give all-finite physical scalar germs at
P ONLY. This does NOT infer a fixed smooth room from one point's all-finite
germs. Codex AI; attributed reviewed real scalar
successor, actual atlas closure transport and finite scalar reflection/
physical cutoff construction reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff Topology Sobolev
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => Space (m+1)

theorem exists_actual_bootstrap_state_physical_finite_successor_scalar
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (F f0 b : X → ℝ)
    (hF : ContDiff ℝ 1 F) (hf0 : ContDiff ℝ ∞ f0)
    (U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X)) (P : X)
    (s : OriginalNoncriticalChartBootstrapState D p F f0 b U G P)
    (w : X → ℝ) (hwEq : w=(fun y => s.η.toFun y*
      (F ((s.atlas.chart s.index).symm y)-f0 ((s.atlas.chart s.index).symm y))))
    (k : ℕ) (r : ℝ) (hr : 0<r) (Gh : X → X) (hGh : ContDiff ℝ k Gh)
    (hGEq : EqOn Gh (gradient w)
      (closedBall ((s.atlas.chart s.index) P) r∩{x | 0≤x (Fin.last m)})) :
    ∃ (V : Set X) (Ψ : X → ℝ),
      IsOpen V ∧ P∈V ∧ V⊆(s.atlas.chart s.index).source ∧
      ContDiff ℝ (k+1) Ψ ∧ HasCompactSupport Ψ ∧
      tsupport Ψ⊆(s.atlas.chart s.index).source ∧
      EqOn Ψ F (closure (D.carrier : Set X)∩V) ∧
      EqOn (gradient Ψ) (gradient F) (closure (D.carrier : Set X)∩V) := by
  let E := s.atlas.chart s.index
  let P0 := E P
  let H : Set X := {x | 0≤x (Fin.last m)}
  have hEi : ContDiff ℝ 1 (fun y => E.symm y) := s.inverse_smooth.of_le (by simp)
  have hw : ContDiff ℝ 1 w := by
    rw [hwEq]
    exact (s.η.contDiff.of_le (by simp)).mul
      ((hF.comp hEi).sub ((hf0.of_le (by simp)).comp hEi))
  have hReg : ∀ y∈closedBall P0 (r/2)∩H,ContDiffWithinAt ℝ (k+1) w H y := by
    intro y hy
    have hyBall : y∈ball P0 r := by
      have hd : dist y P0≤r/2 := hy.1
      change dist y P0<r
      linarith only [hd,hr]
    have hGerm : Gh=ᶠ[𝓝[H] y] gradient w := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hyBall),
        self_mem_nhdsWithin] with z hzB hzH
      exact hGEq ⟨ball_subset_closedBall hzB,hzH⟩
    simpa only [Nat.cast_add,Nat.cast_one] using
      actual_relative_scalar_successor_of_actual_gradient H y hy.2 k w hw Gh
        hGh.contDiffAt.contDiffWithinAt hGerm
  have hη : EqOn s.η.toFun (fun _ : X => (1 : ℝ)) s.S := by
    intro y hy
    have hySupp : y∈tsupport s.χ.toFun := by
      apply subset_tsupport s.χ.toFun
      change s.χ.toFun y≠0
      rw [s.inner_one y hy]
      exact one_ne_zero
    have hyOne := (s.actual_core y hySupp).self_of_nhds
    change s.η.toFun y=(1 : X → ℝ) y at hyOne
    simpa only [Pi.one_apply] using hyOne
  obtain ⟨V,Ψ,hV,hPV,hVS,hΨ,hΨc,hΨS,hEq⟩ :=
    exists_actual_finite_chart_physical_scalar_extension
      (D.carrier : Set X) s.atlas s.index (k+1) P s.point_source
      (s.chart_smooth.of_le (by simp)) F f0 s.η.toFun w (hf0.of_le (by simp))
      hwEq s.S s.S_open (s.K_subset s.chart_point_in_K) hη (r/2) (by positivity) hReg
  have hGrad := actual_closed_domain_gradient_eq_of_local_C1_scalar_eq
    (D.carrier : Set X) V D.carrier.isOpen hV Ψ F (hΨ.of_le (by simp)) hF hEq
  exact ⟨V,Ψ,hV,hPV,hVS,hΨ,hΨc,hΨS,hEq,hGrad⟩

theorem actual_bootstrap_state_all_finite_physical_scalar_germs
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (F f0 b : X → ℝ)
    (hF : ContDiff ℝ 1 F) (hf0 : ContDiff ℝ ∞ f0)
    (U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X)) (P : X)
    (s : OriginalNoncriticalChartBootstrapState D p F f0 b U G P)
    (w : X → ℝ) (hwEq : w=(fun y => s.η.toFun y*
      (F ((s.atlas.chart s.index).symm y)-f0 ((s.atlas.chart s.index).symm y))))
    (hFinite : ∀ k : ℕ,∃ (r : ℝ) (Gh : X → X),0<r ∧ ContDiff ℝ k Gh ∧
      EqOn Gh (gradient w)
        (closedBall ((s.atlas.chart s.index) P) r∩{x | 0≤x (Fin.last m)})) :
    ∀ k : ℕ,∃ (Ψ : X → ℝ) (V : Set X),
      IsOpen V ∧ P∈V ∧ ContDiff ℝ k Ψ ∧ HasCompactSupport Ψ ∧
      EqOn Ψ F (closure (D.carrier : Set X)∩V) ∧
      EqOn (gradient Ψ) (gradient F) (closure (D.carrier : Set X)∩V) := by
  intro k
  obtain ⟨r,Gh,hr,hGh,hRead⟩ := hFinite k
  obtain ⟨V,Ψ,hV,hPV,hVS,hΨ,hΨc,hΨS,hEq,hGrad⟩ :=
    exists_actual_bootstrap_state_physical_finite_successor_scalar
      D p F f0 b hF hf0 U G P s w hwEq k r hr Gh hGh hRead
  exact ⟨Ψ,V,hV,hPV,hΨ.of_le (by simp),hΨc,hEq,hGrad⟩

end WeightedCalderon.CriticalRegularity
