module
public import ActualBootstrapChartFiniteNormalFlux
public import ActualImplicitGradientFiniteHolderReading
public import ActualSmallClosedBallReading
public import ActualBootstrapChartFluxGeometry

/-! ORIGINAL retained-state nonlinear finite-gradient successor. Actual
old G Ck/top-Holder plus REAL tangential scalars C(k+1)/top-Holder, reading
the SAME literal cutoff gradient on the true closed core, construct an
actual global C(k+1) vector gradient reading on a smaller actual CLOSED
core with the SAME exponent. Native flux/source/normalZ and actual normal
nondegeneracy are DERIVED from the original state; no PDE, Q, source, IFT
or Hessian certificate is supplied. No vector integration outside the core.
Codex AI; attributed actual original normal-flux
successor and Root genuine finite implicit-gradient/core extraction reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory Metric Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem
open scoped NNReal ENNReal InnerProductSpace ContDiff Sobolev Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 18000000
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => Space (m+1)

theorem exists_actual_bootstrap_chart_finite_gradient_successor
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1<p)
    (F f0 b : X → ℝ) (hF : ContDiff ℝ 1 F)
    (hf0 : ContDiff ℝ ∞ f0) (hb : ContDiff ℝ ∞ b)
    (U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X)) (P : X)
    (s : OriginalNoncriticalChartBootstrapState D p F f0 b U G P)
    (k : ℕ) (r : ℝ) (hr : 0<r) (hrR : r ≤ s.R)
    (w : X → ℝ) (hwEq : w=(fun y => s.η.toFun y*
      (F ((s.atlas.chart s.index).symm y)-f0 ((s.atlas.chart s.index).symm y))))
    (Gh : X → X) (hGh : ContDiff ℝ k Gh)
    (hGEq : EqOn Gh (gradient w)
      (closedBall ((s.atlas.chart s.index) P) r∩{x | 0≤x (Fin.last m)}))
    (θ : Fin (m+1) → X → ℝ)
    (hθ : ∀ j,j≠Fin.last m → ContDiff ℝ (k+1) (θ j))
    (hθEq : ∀ j,j≠Fin.last m → EqOn (θ j) (fun y => gradient w y j)
      (closedBall ((s.atlas.chart s.index) P) r∩{x | 0≤x (Fin.last m)}))
    (CG Cθ a : ℝ≥0) (ha : 0<a) (ha1 : a<1)
    (hGhTop : HolderOnWith CG a (iteratedFDeriv ℝ k Gh)
      (closedBall ((s.atlas.chart s.index) P) r∩{x | 0≤x (Fin.last m)}))
    (hθTop : ∀ j,j≠Fin.last m → HolderOnWith Cθ a
      (iteratedFDeriv ℝ (k+1) (θ j))
        (closedBall ((s.atlas.chart s.index) P) r∩{x | 0≤x (Fin.last m)})) :
    ∃ (ρ : ℝ) (Gnext : X → X) (Cnext : ℝ≥0),
      0<ρ ∧ ρ≤r/64 ∧ ContDiff ℝ (k+1) Gnext ∧
      HolderOnWith Cnext a (iteratedFDeriv ℝ (k+1) Gnext)
        (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0≤x (Fin.last m)}) ∧
      EqOn Gnext (gradient w)
        (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0≤x (Fin.last m)}) := by
  let E := s.atlas.chart s.index
  let P0 := E P
  let H : Set X := {x | 0≤x (Fin.last m)}
  let K : Set X := closedBall P0 r∩H
  have hEi : ContDiff ℝ 1 (fun y => E.symm y) := s.inverse_smooth.of_le (by simp)
  have hw : ContDiff ℝ 1 w := by
    rw [hwEq]
    exact (s.η.contDiff.of_le (by simp)).mul
      ((hF.comp hEi).sub ((hf0.of_le (by simp)).comp hEi))
  have hP0 : P0 (Fin.last m)=0 := by
    have hh := s.chart_point_boundary
    change P0 (PDE.Common.lastIndex (n := m+1))=0 at hh
    simpa [PDE.Common.lastIndex,Fin.last] using hh
  have hP0H : P0∈H := by change 0≤P0 (Fin.last m);rw [hP0]
  have hP0K : P0∈K := ⟨mem_closedBall_self hr.le,hP0H⟩
  have hHalfClosed : IsClosed H :=
    isClosed_le continuous_const (EuclideanSpace.proj (Fin.last m)).continuous
  have hK : IsCompact K := (isCompact_closedBall P0 r).of_isClosed_subset
    (isClosed_closedBall.inter hHalfClosed) inter_subset_left
  have hHalfConv : Convex ℝ H := by
    change Convex ℝ ((EuclideanSpace.proj (Fin.last m) : X →L[ℝ] ℝ).toLinearMap ⁻¹' Ici 0)
    exact (convex_Ici (0 : ℝ)).linear_preimage _
  have hConv : Convex ℝ K := (convex_closedBall P0 r).inter hHalfConv
  have hKOld : K⊆s.K := by
    intro y hy
    apply s.halfwindow
    refine ⟨?_,?_⟩
    · simpa [H,PDE.Common.lastIndex,Fin.last] using hy.2
    · have hd : dist y P0≤r := hy.1
      change dist y P0<4*s.R
      linarith only [hd,hrR,s.R_pos]
  obtain ⟨Z,CZ,MZ,hZ,hZc,hZSupport,hZTop,hZEq,hMZ,hZBounds⟩ :=
    exists_actual_bootstrap_chart_finite_normal_flux D p hp F f0 b hF hf0 hb
      U G P s k r hr hrR w hwEq Gh hGh hGEq θ hθ hθEq CG Cθ a ha ha1 hGhTop hθTop
  let scalarFlux : X × X → ℝ := fun q => actualCenteredChartFlux E s.J (gradient f0) q (Fin.last m)
  obtain ⟨hFluxSmooth,hPos,hNormal⟩ :=
    actual_bootstrap_chart_normal_flux_geometry_on_core D p hp F f0 b hF hf0
      U G P s w hwEq P0 (hKOld hP0K)
  have hTangent : ∀ j,j≠Fin.last m →
      (θ j)=ᶠ[𝓝[H] P0] fun y => gradient w y j := by
    intro j hj
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr)),
      self_mem_nhdsWithin] with y hyBall hyH
    exact hθEq j hj ⟨ball_subset_closedBall hyBall,hyH⟩
  have hFlux : Z=ᶠ[𝓝[H] P0] fun y => scalarFlux (y,gradient w y) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0<r/32))),self_mem_nhdsWithin]
      with y hyBall hyH
    exact hZEq ⟨ball_subset_closedBall hyBall,hyH⟩
  obtain ⟨Gnext,Cnext,hNext,hNextTop,hNextRead⟩ :=
    exists_actual_ambient_finite_holder_gradient_reading_of_normal_flux
      (k+1) (Fin.last m) H P0 hP0H K hK hConv w hw scalarFlux hFluxSmooth hNormal
        θ Z hθ hZ Cθ CZ a ha ha1.le hθTop (hZTop.holderOnWith K) hTangent hFlux
  obtain ⟨ρ,hρ,hρr,hRead⟩ :=
    exists_actual_small_closed_ball_reading_of_within_germ H P0 r hr Gnext (gradient w) hNextRead
  have hSub : closedBall P0 ρ∩H⊆K := by
    intro y hy
    refine ⟨?_,hy.2⟩
    have hd : dist y P0≤ρ := hy.1
    change dist y P0≤r
    linarith only [hd,hρr,hr]
  exact ⟨ρ,Gnext,Cnext,hρ,hρr,hNext,hNextTop.mono hSub,hRead⟩

end WeightedCalderon.CriticalRegularity
