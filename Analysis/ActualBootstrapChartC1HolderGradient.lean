module
public import ActualBootstrapChartNormalFlux
public import ActualBootstrapChartFluxGeometry
public import ActualImplicitGradientC1HolderReading
public import ActualGradientHolderDual
/-! Actual source-derived closed-core gradient regularity for the SAME original
noncritical chart. The original native PDE constructs tangent scalars and normal
flux; genuine IFT and finite C2 cutoff give ONE ambient C1 VECTOR reading with
actual Holder derivative, equal to the literal gradient on a constructed closed
halfball. It is not asserted to be a gradient below the face or integrated there.
Attributed project actual chart/PDE/IFT/compact estimates reused; Codex AI. -/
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

theorem exists_actual_bootstrap_chart_C1_holder_gradient_extension
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (F f0 b : X → ℝ) (hF : ContDiff ℝ 1 F)
    (hf0 : ContDiff ℝ ∞ f0) (hb : ContDiff ℝ ∞ b)
    (Cu β : ℝ≥0) (hβ : 0 < β) (hβ1 : β < 1)
    (hDF : HolderWith Cu β (fderiv ℝ F))
    (U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X)) (P : X)
    (s : OriginalNoncriticalChartBootstrapState D p F f0 b U G P) :
    ∃ (w : X → ℝ) (ρ : ℝ) (a C : ℝ≥0) (Gh : X → X),
      w=(fun y => s.η.toFun y*(F ((s.atlas.chart s.index).symm y)-
        f0 ((s.atlas.chart s.index).symm y))) ∧ ContDiff ℝ 1 w ∧
      0 < ρ ∧ ρ ≤ s.R/64 ∧ 0 < a ∧ a < 1 ∧ a ≤ β ∧ ContDiff ℝ 1 Gh ∧
      HolderOnWith C a (fderiv ℝ Gh)
        (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0 ≤ x (Fin.last m)}) ∧
      EqOn Gh (gradient w)
        (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0 ≤ x (Fin.last m)}) := by
  classical
  let E := s.atlas.chart s.index
  let P0 := E P
  let H := {x : X | 0 ≤ x (Fin.last m)}
  obtain ⟨w,r,a,Cθ,θ,Z,CZ,hwEq,hw,hr,hrR,hr1,ha,ha1,haβ,hθ,hθH,hθEq,hZ,hZH,hZEq⟩ :=
    exists_actual_bootstrap_chart_C1_normal_flux D p hp F f0 b hF hf0 hb
      Cu β hβ hβ1 hDF U G P s
  let K := closedBall P0 (2*r)∩H
  have hHalfClosed : IsClosed H :=
    isClosed_le continuous_const
      (PiLp.continuous_apply (p := 2) (β := fun _ : Fin (m+1) => ℝ) (Fin.last m))
  have hKC : IsClosed K := isClosed_closedBall.inter hHalfClosed
  have hK : IsCompact K := (isCompact_closedBall P0 (2*r)).of_isClosed_subset hKC inter_subset_left
  have hHalfConv : Convex ℝ H := by
    intro x hx y hy c d hc hd hcd
    change 0 ≤ (c • x+d • y) (Fin.last m)
    simpa only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using
      add_nonneg (mul_nonneg hc hx) (mul_nonneg hd hy)
  have hConv : Convex ℝ K := (convex_closedBall P0 (2*r)).inter hHalfConv
  have hP0 : P0 (Fin.last m)=0 := by
    have hp0 := s.chart_point_boundary
    change P0 (PDE.Common.lastIndex (n := m+1))=0 at hp0
    simpa [PDE.Common.lastIndex,Fin.last] using hp0
  have hP0H : P0 ∈ H := hP0.ge
  have hRoom : ball P0 (r/4) ∈ 𝓝[H] P0 :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds P0 (by positivity))
  have hTangGerm : ∀ k,k ≠ Fin.last m →
      θ k =ᶠ[𝓝[H] P0] fun y => gradient w y k := by
    intro k hk
    filter_upwards [hRoom,self_mem_nhdsWithin] with y hy hyH
    apply hθEq k hk
    refine ⟨?_,hyH⟩
    have hd : dist y P0 < r/4 := hy
    change dist y P0 ≤ 2*r
    linarith only [hd,hr]
  have hFluxGerm : Z =ᶠ[𝓝[H] P0] fun y =>
      actualCenteredChartFlux E s.J (gradient f0) (y,gradient w y) (Fin.last m) := by
    filter_upwards [hRoom,self_mem_nhdsWithin] with y hy hyH
    exact hZEq ⟨ball_subset_closedBall hy,hyH⟩
  have hThetaD : ∀ k,k ≠ Fin.last m → HolderOnWith Cθ a (fderiv ℝ (θ k)) K := by
    intro k hk
    exact actual_holderOn_fderiv_of_holder_gradient (θ k) K Cθ a (hθH k hk)
  obtain ⟨hScalar,hA,hNormal⟩ :=
    actual_bootstrap_chart_normal_flux_geometry_on_core D p hp F f0 b hF hf0 U G P s
      w hwEq P0 s.chart_point_in_K
  obtain ⟨Gh,C,hGC,hGH,hAgree⟩ :=
    exists_actual_ambient_C1_holder_gradient_reading_of_normal_flux (Fin.last m)
      H P0 hP0H K hK hConv w hw
      (fun q => actualCenteredChartFlux E s.J (gradient f0) q (Fin.last m))
      hScalar hNormal θ Z hθ hZ Cθ CZ a ha ha1.le hThetaD (hZH.holderOnWith K)
      hTangGerm hFluxGerm
  obtain ⟨V,hV,hVH⟩ :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hAgree
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hV
  let ρ := min (r/8) (ε/2)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρr : ρ ≤ r/8 := min_le_left _ _
  have hρε : ρ ≤ ε/2 := min_le_right _ _
  have hSmallK : closedBall P0 ρ∩H ⊆ K := by
    intro y hy
    refine ⟨?_,hy.2⟩
    have hd : dist y P0 ≤ ρ := hy.1
    change dist y P0 ≤ 2*r
    linarith only [hd,hρr,hr]
  have hEq : EqOn Gh (gradient w) (closedBall P0 ρ∩H) := by
    intro y hy
    apply hVH
    refine ⟨?_,hy.2⟩
    apply hBall
    have hd : dist y P0 ≤ ρ := hy.1
    change dist y P0 < ε
    linarith only [hd,hρε,hε]
  refine ⟨w,ρ,a,C,Gh,hwEq,hw,hρ,?_,ha,ha1,haβ,hGC,hGH.mono hSmallK,hEq⟩
  linarith only [hρr,hrR]

end WeightedCalderon.CriticalRegularity
