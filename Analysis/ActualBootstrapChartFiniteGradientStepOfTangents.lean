module
public import ActualBootstrapChartFiniteGradientSuccessor
public import ActualFiniteOrderTangentialScalarFamily

/-! Finite original gradient successor AFTER genuine individual tangent
scalar gains. The per-tangent positive radii/exponents are combined on a
TRUE closed core, and the old actual gradient top jets are lowered to the
new common exponent using the constructed diameter<=1 budget. The
original normal-flux/IFT successor then constructs the next gradient.
The analytic tangent gains remain EXPLICIT in this compositional helper;
the actual source/native STEP must construct them. Codex AI
Codex AI; attributed reviewed common tangent family and
genuine original nonlinear successor reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory Metric SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff NNReal ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => Space (m+1)

theorem exists_actual_bootstrap_chart_finite_gradient_step_of_tangent_gains
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1<p)
    (F f0 b : X → ℝ) (hF : ContDiff ℝ 1 F)
    (hf0 : ContDiff ℝ ∞ f0) (hb : ContDiff ℝ ∞ b)
    (U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X)) (P : X)
    (s : OriginalNoncriticalChartBootstrapState D p F f0 b U G P)
    (w : X → ℝ) (hwEq : w=(fun y => s.η.toFun y*
      (F ((s.atlas.chart s.index).symm y)-f0 ((s.atlas.chart s.index).symm y))))
    (k : ℕ) (r : ℝ) (hr : 0<r) (hrR : r ≤ s.R/64)
    (Gh : X → X) (hGh : ContDiff ℝ k Gh)
    (CG a : ℝ≥0) (ha : 0<a) (ha1 : a<1)
    (hTop : HolderOnWith CG a (iteratedFDeriv ℝ k Gh)
      (closedBall ((s.atlas.chart s.index) P) r∩{x | 0≤x (Fin.last m)}))
    (hRead : EqOn Gh (gradient w)
      (closedBall ((s.atlas.chart s.index) P) r∩{x | 0≤x (Fin.last m)}))
    (hTangential : ∀ t : Fin (m+1),t≠Fin.last m →
      ∃ (rt : ℝ) (atop Ct : ℝ≥0) (θ : X → ℝ),
        0<rt ∧ 0<atop ∧ atop<1 ∧ ContDiff ℝ (k+1) θ ∧
        HolderWith Ct atop (iteratedFDeriv ℝ (k+1) θ) ∧
        θ=ᵐ[SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball ((s.atlas.chart s.index) P) rt)]
          PDE.partialDeriv t w) :
    ∃ (ρ : ℝ) (Gnext : X → X) (Cnext anext : ℝ≥0),
      0<ρ ∧ ρ≤r/64 ∧ 0<anext ∧ anext<1 ∧ ContDiff ℝ (k+1) Gnext ∧
      HolderOnWith Cnext anext (iteratedFDeriv ℝ (k+1) Gnext)
        (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0≤x (Fin.last m)}) ∧
      EqOn Gnext (gradient w)
        (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0≤x (Fin.last m)}) := by
  let E := s.atlas.chart s.index
  let P0 := E P
  let H : Set X := {x | 0≤x (Fin.last m)}
  have hEi : ContDiff ℝ 1 (fun y => E.symm y) := s.inverse_smooth.of_le (by simp)
  have hw : ContDiff ℝ 1 w := by
    rw [hwEq]
    exact (s.η.contDiff.of_le (by simp)).mul
      ((hF.comp hEi).sub ((hf0.of_le (by simp)).comp hEi))
  obtain ⟨rc,ac,Cθ,θ,hrc,hrcr,hrc1,hac,hac1,haca,hθ,hθTop,hθEq⟩ :=
    exists_actual_common_tangential_scalar_finite_holder_family
      (k+1) P0 r hr a ha w hw hTangential
  let Ks : Set X := closedBall P0 rc∩H
  have hRcOld : rc≤r := by linarith only [hrcr,hr]
  have hRcState : rc ≤ s.R := by linarith only [hRcOld,hrR,s.R_pos]
  have hSmallOld : Ks⊆closedBall P0 r∩H := by
    intro x hx
    exact ⟨closedBall_subset_closedBall hRcOld hx.1,hx.2⟩
  have hSmallDouble : Ks⊆closedBall P0 (2*rc)∩H := by
    intro x hx
    exact ⟨closedBall_subset_closedBall (by linarith only [hrc]) hx.1,hx.2⟩
  have hDiameter : ∀ x∈Ks,∀ y∈Ks,dist x y≤1 := by
    intro x hx y hy
    have hxD : dist x P0≤rc := hx.1
    have hyD : dist y P0≤rc := hy.1
    have ht := dist_triangle_right x y P0
    linarith only [hxD,hyD,ht,hrc1]
  have hLower : HolderOnWith CG ac (iteratedFDeriv ℝ k Gh) Ks :=
    actual_holderOn_decrease_exponent_of_diameter_le_one Ks
      (iteratedFDeriv ℝ k Gh) CG ac a haca hDiameter (hTop.mono hSmallOld)
  obtain ⟨ρ,Gnext,Cnext,hρ,hρc,hNext,hNextTop,hNextRead⟩ :=
    exists_actual_bootstrap_chart_finite_gradient_successor D p hp F f0 b hF hf0 hb
      U G P s k rc hrc hRcState w hwEq Gh hGh
      (fun x hx => hRead (hSmallOld hx)) θ hθ
      (fun t ht x hx => hθEq t ht (hSmallDouble hx))
      CG Cθ ac hac hac1 hLower (fun t ht => (hθTop t ht).mono hSmallDouble)
  have hρOld : ρ≤r/64 := by linarith only [hρc,hRcOld]
  exact ⟨ρ,Gnext,Cnext,ac,hρ,hρOld,hac,hac1,hNext,hNextTop,hNextRead⟩

end WeightedCalderon.CriticalRegularity
