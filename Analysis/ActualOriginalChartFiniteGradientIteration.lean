module
public import ActualBootstrapChartFiniteGradientSeed

/-! Strong natural-number iteration of ACTUAL source gradient readings.
This logical helper keeps the source-specific successor hStep EXPLICIT;
the final unconditional wrapper must supply it from the genuine Native
higher-linear/nonlinear step. Only Gh is carried: actual C(j+1), actual
top-Holder jets and literal closed-core gradient reading. Radii and
exponents may depend on order. No arbitrary scalar/vector jet integration.
Codex AI; ordinary Nat induction and the actual
source first-jet seed are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped NNReal ContDiff Sobolev
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => Space (m+1)

theorem actual_original_chart_all_finite_gradient_readings_of_step
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1<p)
    (F f0 b : X → ℝ) (hF : ContDiff ℝ 1 F)
    (hf0 : ContDiff ℝ ∞ f0) (hb : ContDiff ℝ ∞ b)
    (Cu β : ℝ≥0) (hβ : 0<β) (hβ1 : β<1)
    (hDF : HolderWith Cu β (fderiv ℝ F))
    (U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X)) (P : X)
    (s : OriginalNoncriticalChartBootstrapState D p F f0 b U G P)
    (hStep : ∀ (w : X → ℝ),
      w=(fun y => s.η.toFun y*(F ((s.atlas.chart s.index).symm y)-
        f0 ((s.atlas.chart s.index).symm y))) →
      ∀ (k : ℕ),0<k → ∀ (r : ℝ),0<r → r ≤ s.R/64 →
      ∀ (Gh : X → X),ContDiff ℝ k Gh →
      ∀ (CG a : ℝ≥0),0<a → a<1 →
      HolderOnWith CG a (iteratedFDeriv ℝ k Gh)
        (closedBall ((s.atlas.chart s.index) P) r∩{x | 0≤x (Fin.last m)}) →
      EqOn Gh (gradient w)
        (closedBall ((s.atlas.chart s.index) P) r∩{x | 0≤x (Fin.last m)}) →
      ∃ (ρ : ℝ) (Gnext : X → X) (Cnext anext : ℝ≥0),
        0<ρ ∧ ρ≤r/64 ∧ 0<anext ∧ anext<1 ∧ ContDiff ℝ (k+1) Gnext ∧
        HolderOnWith Cnext anext (iteratedFDeriv ℝ (k+1) Gnext)
          (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0≤x (Fin.last m)}) ∧
        EqOn Gnext (gradient w)
          (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0≤x (Fin.last m)})) :
    ∀ k : ℕ,∃ (r : ℝ) (Gh : X → X),0<r ∧ ContDiff ℝ k Gh ∧
      EqOn Gh (gradient (fun y => s.η.toFun y*
        (F ((s.atlas.chart s.index).symm y)-f0 ((s.atlas.chart s.index).symm y))))
        (closedBall ((s.atlas.chart s.index) P) r∩{x | 0≤x (Fin.last m)}) := by
  obtain ⟨w,r0,a0,C0,G0,hwEq,hw,hr0,hr0R,ha0,ha01,hG0,hTop0,hRead0⟩ :=
    exists_actual_bootstrap_chart_finite_gradient_seed D p hp F f0 b hF hf0 hb
      Cu β hβ hβ1 hDF U G P s
  have hStrong : ∀ j : ℕ,∃ (r : ℝ) (Gh : X → X) (CG a : ℝ≥0),
      0<r ∧ r ≤ s.R/64 ∧ 0<a ∧ a<1 ∧ ContDiff ℝ (j+1) Gh ∧
      HolderOnWith CG a (iteratedFDeriv ℝ (j+1) Gh)
        (closedBall ((s.atlas.chart s.index) P) r∩{x | 0≤x (Fin.last m)}) ∧
      EqOn Gh (gradient w)
        (closedBall ((s.atlas.chart s.index) P) r∩{x | 0≤x (Fin.last m)}) := by
    intro j
    induction j with
    | zero =>
      exact ⟨r0,G0,C0,a0,hr0,hr0R,ha0,ha01,hG0,hTop0,hRead0⟩
    | succ j ih =>
      obtain ⟨r,Gh,CG,a,hr,hrR,ha,ha1,hGh,hTop,hRead⟩ := ih
      obtain ⟨ρ,Gnext,Cnext,anext,hρ,hρr,hanext,hanext1,hNext,hNextTop,hNextRead⟩ :=
        hStep w hwEq (j+1) (by omega) r hr hrR Gh hGh CG a ha ha1 hTop hRead
      have hρR : ρ ≤ s.R/64 := by
        have hρOld : ρ≤r := by linarith only [hρr,hr]
        exact hρOld.trans hrR
      exact ⟨ρ,Gnext,Cnext,anext,hρ,hρR,hanext,hanext1,hNext,hNextTop,hNextRead⟩
  intro k
  cases k with
  | zero =>
    obtain ⟨r,Gh,CG,a,hr,hrR,ha,ha1,hGh,hTop,hRead⟩ := hStrong 0
    have hGh0 : ContDiff ℝ 0 Gh := hGh.of_le (by simp)
    exact ⟨r,Gh,hr,hGh0,by simpa only [hwEq] using hRead⟩
  | succ j =>
    obtain ⟨r,Gh,CG,a,hr,hrR,ha,ha1,hGh,hTop,hRead⟩ := hStrong j
    exact ⟨r,Gh,hr,hGh,by simpa only [hwEq] using hRead⟩

end WeightedCalderon.CriticalRegularity
