module
public import ActualOriginalChartNativeFiniteTangentialModel
public import ActualNativeTangentCoordinateScalarReading
public import ActualBootstrapChartFiniteGradientStepOfTangents
public import ActualLocalScalarGainOfGradientHolder
public import ActualLocalFiniteLinearBoundaryGain

/-! SOURCE-derived ORIGINAL nonlinear finite gradient step. Actual old
gradient Gh Ck/top-Holder alone constructs genuine native tangential
linear states/coefficient/load models. Native's real H10 higher-linear
gain constructs new REAL scalar tangents; true common closed-core
assembly and the original normal-flux/IFT successor produce the next
gradient. No linear PDE, native higher graph, tangent/Hessian or source
certificate is a caller input. Codex AI;
attributed original source/native models, Native finite gain and reviewed
actual scalar/finite normal recovery reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory Metric SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open PDE.Elliptic.Regularity.Quasilinear
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ContDiff NNReal ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => Space (m+1)
local notation "Ω" => HalfSpace.upper (m+1)

theorem exists_actual_original_chart_finite_gradient_step
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (p : ℝ) (hp : 1<p)
    (F f0 b : X → ℝ) (hF : ContDiff ℝ 1 F)
    (hf0 : ContDiff ℝ ∞ f0) (hb : ContDiff ℝ ∞ b)
    (U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X)) (P : X)
    (s : OriginalNoncriticalChartBootstrapState D p F f0 b U G P)
    (w : X → ℝ) (hwEq : w=(fun y => s.η.toFun y*
      (F ((s.atlas.chart s.index).symm y)-f0 ((s.atlas.chart s.index).symm y))))
    (k : ℕ) (hk : 0<k) (r : ℝ) (hr : 0<r) (hrR : r ≤ s.R/64)
    (Gh : X → X) (hGh : ContDiff ℝ k Gh)
    (CG a : ℝ≥0) (ha : 0<a) (ha1 : a<1)
    (hTop : HolderOnWith CG a (iteratedFDeriv ℝ k Gh)
      (closedBall ((s.atlas.chart s.index) P) r∩{x | 0≤x (Fin.last m)}))
    (hRead : EqOn Gh (gradient w)
      (closedBall ((s.atlas.chart s.index) P) r∩{x | 0≤x (Fin.last m)})) :
    ∃ (ρ : ℝ) (Gnext : X → X) (Cnext anext : ℝ≥0),
      0<ρ ∧ ρ≤r/64 ∧ 0<anext ∧ anext<1 ∧ ContDiff ℝ (k+1) Gnext ∧
      HolderOnWith Cnext anext (iteratedFDeriv ℝ (k+1) Gnext)
        (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0≤x (Fin.last m)}) ∧
      EqOn Gnext (gradient w)
        (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0≤x (Fin.last m)}) := by
  classical
  cases k with
  | zero => omega
  | succ j =>
    let k : ℕ := j+1
    let E := s.atlas.chart s.index
    let P0 := E P
    let H : Set X := {x | 0≤x (Fin.last m)}
    have hP0 : P0 (Fin.last m)=0 := by
      have hp0 := s.chart_point_boundary
      change P0 (PDE.Common.lastIndex (n := m+1))=0 at hp0
      simpa [PDE.Common.lastIndex,Fin.last] using hp0
    have hHalfClosed : IsClosed H :=
      isClosed_le continuous_const (EuclideanSpace.proj (Fin.last m)).continuous
    have hHalfConv : Convex ℝ H := by
      change Convex ℝ ((EuclideanSpace.proj (Fin.last m) : X →L[ℝ] ℝ).toLinearMap ⁻¹' Ici 0)
      exact (convex_Ici (0 : ℝ)).linear_preimage _
    have hLocal : ∀ t : Fin (m+1),t≠Fin.last m →
        ∃ (rt : ℝ) (atop Ct : ℝ≥0) (θ : X → ℝ),
          0<rt ∧ 0<atop ∧ atop<1 ∧ ContDiff ℝ (k+1) θ ∧
          HolderWith Ct atop (iteratedFDeriv ℝ (k+1) θ) ∧
          θ=ᵐ[SobolevSpace.domainMeasure (m+1) (Ω∩ball P0 rt)] PDE.partialDeriv t w := by
      intro t ht
      obtain ⟨T,τ,A,L,CM,hτeq,hτ,hT,hTBase,hAL,
        c,g,q,B,Fn,CLip,O,hc,hg,hgc,hq,hqc,hLip,hBJets,hForceJets,
        hBBase,hForceBase,hUE,hO,hP0O,hKO,hOsmall,hgEq,hqEq,hgPos,hgTop,hqTop,hWeak⟩ :=
        exists_actual_original_chart_native_finite_tangential_model
          k hk D p hp F f0 b hF hf0 hb U G P s w hwEq
            r hr hrR a CG ha ha1 Gh hGh hTop hRead t ht
      let K : Set X := closedBall P0 (τ/4)∩H
      have hK : IsCompact K := (isCompact_closedBall P0 (τ/4)).of_isClosed_subset
        (isClosed_closedBall.inter hHalfClosed) inter_subset_left
      have hConv : Convex ℝ K := (convex_closedBall P0 (τ/4)).inter hHalfConv
      have hKOld : K⊆closedBall P0 r∩H := by
        intro x hx
        refine ⟨?_,hx.2⟩
        have hd : dist x P0≤τ/4 := hx.1
        change dist x P0≤r
        rw [hτeq] at hd
        linarith only [hd,hr]
      have hReadO : EqOn Gh (gradient w) (Ω∩O) := by
        intro x hx
        apply hRead
        refine ⟨?_,(show 0≤x (Fin.last m) from le_of_lt hx.1)⟩
        have hd : dist x P0<τ/2 := hOsmall hx.2
        change dist x P0≤r
        rw [hτeq] at hd
        linarith only [hd,hr]
      obtain ⟨Cθ,hTheta,hThetaTop,hTTheta⟩ :=
        exists_actual_native_tangent_coordinate_scalar_reading
          (HalfSpace.isOpen_upper (m+1)) hO k t K hK hConv
          w Gh hGh CG a ha1.le (hTop.mono hKOld) hReadO (T : H¹(Ω)) hTBase
      let θold : X → ℝ := fun x => Gh x t
      have hTheta1 : ContDiff ℝ 1 θold :=
        hTheta.of_le (by exact_mod_cast (show 1≤k from by omega))
      let Rlin : ℝ := τ/16
      have hRlin : 0<Rlin := by dsimp only [Rlin];positivity
      have hFour : closedBall P0 (4*Rlin)∩H⊆K := by
        intro x hx
        refine ⟨?_,hx.2⟩
        have hd : dist x P0≤4*Rlin := hx.1
        change dist x P0≤τ/4
        dsimp only [Rlin] at hd
        linarith only [hd]
      have hNormalCompact : HasCompactSupport
          (fun x => g (Fin.last m) (Fin.last m) x-c) := by
        simpa using hgc (Fin.last m) (Fin.last m)
      have hFBaseLocal : ∀ i,(wkpBaseCoordinateCLM (Fn i) : X → ℝ)
          =ᵐ[SobolevSpace.domainMeasure (m+1) (Ω∩O)] q i := by
        intro i
        exact (hForceBase i).filter_mono (ae_mono (domainMeasure_le inter_subset_left))
      have hBallNative : nativeClosedUpperBall P0 (4*Rlin)⊆K := by
        intro x hx
        apply hFour
        refine ⟨ball_subset_closedBall hx.2,?_⟩
        simpa [H,PDE.Common.lastIndex,Fin.last] using hx.1
      obtain ⟨sGain,bGain,Cgain,Ggain,hsGain,hsGainR,hbGain,hbGain1,hbGainA,
          hGgain,hGgainTop,hGgainRead⟩ :=
        exists_actual_local_finite_linear_boundary_gain j B g CLip hLip hBBase
          c hc hUE c hNormalCompact Fn q T O K hO hK hConv hKO
          θold hg hq hTheta hFBaseLocal hTTheta hWeak
          CM CM Cθ a ha ha1 hgTop hqTop hThetaTop P0 hP0
          (R := Rlin) hRlin hBallNative hgPos
      obtain ⟨δ,Cnew,θnew,hδ,hNew,hNewc,hNewTop,hNewEq⟩ :=
        exists_actual_local_scalar_gain_of_gradient_holder
          (Fin.last m) k P0 hP0 sGain hsGain θold hTheta1 Ggain hGgain
            Cgain bGain hbGain1.le hGgainTop hGgainRead
      let rt : ℝ := min δ (r/2)
      have hrt : 0<rt := lt_min hδ (by positivity)
      have hAE : θnew=ᵐ[SobolevSpace.domainMeasure (m+1) (Ω∩ball P0 rt)]
          PDE.partialDeriv t w := by
        have hD : IsOpen (Ω∩ball P0 rt) :=
          (HalfSpace.isOpen_upper (m+1)).inter isOpen_ball
        filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
        have hxδ : x∈ball P0 δ :=
          (ball_subset_ball (min_le_left δ (r/2))) hx.2
        have hxOld : x∈closedBall P0 r∩H := by
          refine ⟨?_,(show 0≤x (Fin.last m) from le_of_lt hx.1)⟩
          have hd : dist x P0<rt := hx.2
          have hb : rt≤r/2 := min_le_right _ _
          change dist x P0≤r
          linarith only [hd,hb,hr]
        calc
          θnew x=θold x := hNewEq ⟨hxδ,(show 0≤x (Fin.last m) from le_of_lt hx.1)⟩
          _=gradient w x t := congrArg (fun v : X => v t) (hRead hxOld)
          _=PDE.partialDeriv t w x := PDE.gradient_apply_eq_partialDeriv w x t
      exact ⟨rt,bGain,Cnew,θnew,hrt,hbGain,hbGain1,hNew,hNewTop,hAE⟩
    exact exists_actual_bootstrap_chart_finite_gradient_step_of_tangent_gains
      D p hp F f0 b hF hf0 hb U G P s w hwEq k r hr hrR
        Gh hGh CG a ha ha1 hTop hRead hLocal
  
end WeightedCalderon.CriticalRegularity
