module
public import ActualOriginalGlobalH1HolderWeakState
public import ActualSmoothBoundaryChartInsideRoom
public import ActualLocalExactFluxEquation
public import ActualLocalNativeLipschitzFluxUnweighting
public import ActualLocalShiftedChartH2
public import ActualRetainedShiftedFluxBootstrapState
public import ActualNestedChartBootstrapWindow
public import ChartPatchPhysicalGeometry

/-! Source-only ORIGINAL noncritical chart bootstrap state, retaining the SAME
ambient C1/Holder scalar, native global H1 affine graph and original logarithm.
At every genuine noncritical frontier point the actual gradient annulus,
restricted smooth chart, exact smooth strongly monotone flux, literal scalar
source/physical flux rows, true local weak law, nested cutoffs and compact
convex chart halfwindow, and actual chart H2 zero-trace graph are CONSTRUCTED.
The record is an ordinary expanded CONCLUSION, never a supplied certificate.
No boundary C2/infinity or family-uniform bootstrap is claimed here.
Codex AI; attributed original Root H1/H2/local-source,
PDEAtlas native chart H2 and actual smooth monotone flux proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16000000
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => Space (m+1)

structure OriginalNoncriticalChartBootstrapState
    (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (F f0 b : X → ℝ)
    (U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X)) (P : X) where
  atlas : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set X)
  index : Fin atlas.N
  point_source : P∈(atlas.chart index).source
  chart_smooth : ContDiff ℝ ∞ (fun x => atlas.chart index x)
  inverse_smooth : ContDiff ℝ ∞ (fun y => (atlas.chart index).symm y)
  δ : ℝ
  N : ℝ
  δ_pos : 0< δ
  δ_le_N : δ≤ N
  source_annulus : ∀ x∈(atlas.chart index).source,δ<‖gradient F x‖ ∧ ‖gradient F x‖< N
  J : X → X
  C : ℝ≥0
  L : ℝ≥0
  μ : ℝ
  μ_pos : 0< μ
  flux_smooth : ContDiff ℝ ∞ J
  flux_zero : J 0=0
  flux_lipschitz : LipschitzWith C J
  derivative_lipschitz : LipschitzWith L (fderiv ℝ J)
  flux_monotone : ∀ z w,μ*‖z-w‖^2≤⟪J z-J w,z-w⟫_ℝ
  exact_annular_flux : ∀ z,δ≤‖z‖ → ‖z‖≤ N →
    J z=flux p 1 z ∧ fderiv ℝ J z=fluxDerivative p 1 z
  original_noncritical_range : ∀ x∈(atlas.chart index).source,
    gradient F x≠0 ∧ fderiv ℝ J (gradient F x)=fluxDerivative p 1 (gradient F x)
  V : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set X)
  σ : DerivLp (m+1) 2 (D.carrier : Set X)
  q : Fin (m+1) → DerivLp (m+1) 2 (D.carrier : Set X)
  affine_state : (V : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X))=U-G
  base_original : (baseCoordCLM V : X → ℝ)=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]
    fun x => F x-f0 x
  source_original : (σ : X → ℝ)=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]
    fun x => actualClassicalShiftedSource J b f0 (x,gradient F x)
  rows_original : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) D.carrier,
    J (WithLp.toLp 2 (fun i => derivCoordCLM i V x)+gradient f0 x)-J (gradient f0 x)=
      WithLp.toLp 2 (fun i => q i x)
  local_weak : ∀ v : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set X),
    (∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) D.carrier,
      x∉(atlas.chart index).source → baseCoordCLM v x=0) →
    (∑ i,⟪q i,derivCoordCLM i v⟫_ℝ)=⟪σ,baseCoordCLM v⟫_ℝ
  η : _root_.TestFunction (⊤ : Opens X) ℝ ⊤
  χ : _root_.TestFunction (⊤ : Opens X) ℝ ⊤
  outer_support : tsupport η.toFun⊆(atlas.chart index).target
  inner_support : tsupport χ.toFun⊆(atlas.chart index).target
  outer_bound : ∀ y∈HalfSpace.upper (m+1),|η.toFun y|≤ 1
  actual_core : ∀ y∈tsupport χ.toFun,η.toFun=ᶠ[𝓝 y]1
  S : Set X
  K : Set X
  S_open : IsOpen S
  inner_one : ∀ y∈S,χ.toFun y=1
  K_compact : IsCompact K
  K_convex : Convex ℝ K
  K_subset : K⊆S
  chart_point_in_K : (atlas.chart index) P∈K
  chart_point_boundary : (atlas.chart index) P∈HalfSpace.boundary (m+1)
  R : ℝ
  R_pos : 0< R
  halfwindow : nativeClosedUpperBall ((atlas.chart index) P) (4*R)⊆K
  W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1))
  chart_base : (W.val (baseIndex (m+1) 2) : X → ℝ)
    =ᵐ[SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1))]
      fun y => η.toFun y*baseCoordCLM V ((atlas.chart index).symm y)
  chart_zero_trace : lowerOrderCLM (by omega : 1≤ 2) W∈
    wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := HalfSpace.upper (m+1))

theorem exists_original_noncritical_chart_bootstrap_state
    (D : SmoothBoundedDomain (m+1)) (hn : 2≤ m+1)
    (p : ℝ) (hp : 1< p) (γ : X → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (u : X → ℝ) (g : X → X)
    (hu : IsWeakSolution D.carrier p γ u g)
    (ht : SameTrace D.carrier p u f0 g (gradient f0)) :
    ∃ (F : X → ℝ) (β Cu : ℝ≥0)
      (U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X))
      (b : X → ℝ) (O : Opens X),
      0< β ∧ β< 1 ∧ ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
      HolderWith Cu β (fderiv ℝ F) ∧
      EqOn F f0 (frontier (D.carrier : Set X)) ∧
      (F=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]u) ∧
      (gradient F=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]g) ∧
      ((wkpBaseCoordinateCLM U : X → ℝ)=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]F) ∧
      ((wkpGradientCLM U : X → X)=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]gradient F) ∧
      ((wkpBaseCoordinateCLM G : X → ℝ)=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]f0) ∧
      ((wkpGradientCLM G : X → X)=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]gradient f0) ∧
      U-G∈wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := (D.carrier : Set X)) ∧
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      closure (D.carrier : Set X)⊆(O : Set X) ∧
      (∀ x∈O,Real.exp (b x)=γ x) ∧
      (∀ V : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set X),
        Integrable (fun x => ⟪flux p (Real.exp (b x)) (wkpGradientCLM U x),
          wkpGradientCLM (V : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X)) x⟫_ℝ)
          (SobolevSpace.domainMeasure (m+1) D.carrier) ∧
        (∫ x,⟪flux p (Real.exp (b x)) (wkpGradientCLM U x),
          wkpGradientCLM (V : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X)) x⟫_ℝ
          ∂SobolevSpace.domainMeasure (m+1) D.carrier)=0) ∧
      ∀ P∈frontier (D.carrier : Set X),gradient F P≠0 →
        Nonempty (OriginalNoncriticalChartBootstrapState D p F f0 b U G P) := by
  obtain ⟨F,β,Cu,U,G,hβ,hβ1,hF,hFc,hHolder,hBoundary,hFu,hFg,hUF,hUG,hG,hGG,hTrace,hWeak⟩ :=
    exists_original_actual_global_H1_affine_holder_weak_state D hn p hp γ hγ f0 hf0 u g hu ht
  have hGC : Continuous (gradient F) := by
    change Continuous (fun x => (InnerProductSpace.toDual ℝ X).symm (fderiv ℝ F x))
    exact (InnerProductSpace.toDual ℝ X).symm.continuous.comp
      (hF.continuous_fderiv (by simp))
  obtain ⟨b,O,_,_,_,hb,hbc,hKO,hWeight,_,_,_,_⟩ :=
    exists_original_weight_global_log_bounds D γ hγ
  have hWeightAE : (fun x => Real.exp (b x))=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]γ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hWeight x (hKO (subset_closure hx))
  have hWeakb : ∀ V : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set X),
      Integrable (fun x => ⟪flux p (Real.exp (b x)) (wkpGradientCLM U x),
        wkpGradientCLM (V : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X)) x⟫_ℝ)
        (SobolevSpace.domainMeasure (m+1) D.carrier) ∧
      (∫ x,⟪flux p (Real.exp (b x)) (wkpGradientCLM U x),
        wkpGradientCLM (V : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X)) x⟫_ℝ
        ∂SobolevSpace.domainMeasure (m+1) D.carrier)=0 := by
    intro V
    obtain ⟨hi,hz⟩ := hWeak V
    have heq : (fun x => ⟪flux p (Real.exp (b x)) (wkpGradientCLM U x),
        wkpGradientCLM (V : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X)) x⟫_ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] fun x =>
        ⟪flux p (γ x) (wkpGradientCLM U x),
          wkpGradientCLM (V : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X)) x⟫_ℝ := by
      filter_upwards [hWeightAE] with x hx
      rw [hx]
    exact ⟨hi.congr heq.symm,(integral_congr_ae heq).trans hz⟩
  refine ⟨F,β,Cu,U,G,b,O,hβ,hβ1,hF,hFc,hHolder,hBoundary,hFu,hFg,hUF,hUG,hG,hGG,
    hTrace,hb,hbc,hKO,hWeight,hWeakb,?_⟩
  intro P hP hNonzero
  let δ : ℝ := ‖gradient F P‖/2
  let N : ℝ := ‖gradient F P‖+1
  have hNorm : 0<‖gradient F P‖ := norm_pos_iff.mpr hNonzero
  have hδ : 0< δ := half_pos hNorm
  have hδN : δ≤ N := by dsimp [δ,N]; linarith
  let B : Set X := {x | δ<‖gradient F x‖}∩{x | ‖gradient F x‖< N}
  have hB : IsOpen B := (isOpen_lt continuous_const hGC.norm).inter
    (isOpen_lt hGC.norm continuous_const)
  have hPB : P∈B := by
    change δ<‖gradient F P‖ ∧ ‖gradient F P‖< N
    constructor <;> dsimp [δ,N] <;> linarith
  obtain ⟨A,j,hPChart,hSource,hE,hEi⟩ :=
    exists_actual_smooth_boundary_chart_inside_open_room D P hP B hB hPB
  obtain ⟨J,C,L,μ,hμ,hJ,hJ0,hC,hL,hEll,hMono,hMatch⟩ :=
    Extension.exists_exact_smooth_C11_strongly_monotone_flux (E := X) p hp δ N hδ hδN
  have hAnn : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) D.carrier,
      x∈(A.chart j).source → δ≤‖wkpGradientCLM U x‖ ∧ ‖wkpGradientCLM U x‖≤ N := by
    filter_upwards [hUG] with x hx
    intro hs
    rw [hx]
    exact ⟨(hSource hs).1.le,(hSource hs).2.le⟩
  have hWeighted := actual_local_exact_flux_weighted_equation D.carrier.isOpen
    (A.chart j).source p δ N b J (fun z hzδ hzN => (hMatch z hzδ hzN).1) U hAnn hWeakb
  obtain ⟨f,hf,hUnweighted⟩ := exists_actual_local_L2_unweighted_lipschitz_flux_equation
    D.carrier.isOpen D.bounded (A.chart j).source J C hC hJ0 b hb hbc U hWeighted
  obtain ⟨V,σ,q,hV,hVBase,hσ,hq,hEquation⟩ :=
    exists_actual_retained_shifted_flux_bootstrap_state
      D.carrier.isOpen D.bounded (A.chart j).source J hJ C hC b f0 F hf0 U G
      hUF hUG hG hTrace f hf hUnweighted
  obtain ⟨η,χ,S,K,R,hη,hχ,hηbound,hCore,hS,hχone,hK,hConv,hKS,hP0K,hR,hBall⟩ :=
    exists_actual_nested_chart_bootstrap_window (A.chart j).target
      (A.chart j).open_target ((A.chart j) P) ((A.chart j).map_source hPChart)
  have hP0 : (A.chart j) P∈HalfSpace.boundary (m+1) := by
    have hz := actual_chart_normal_coordinate_zero_on_frontier
      (D.carrier : Set X) D.carrier.isOpen (A.chart j) hE.continuous
      (fun x hx => A.chart_mem_iff_upper j x hx) P ⟨hP,hPChart⟩
    exact hz
  obtain ⟨M,hM,hChart⟩ := Extension.exists_actual_local_shifted_H2_chartCutoff_of_weakEquation
    A j (hE.of_le (by simp)) (hEi.of_le (by simp))
    J (gradient f0) (hJ.differentiable (by simp))
    ((Profile.gradient_contDiff f0 hf0).of_le (by simp))
    C L hC hL μ hμ hMono η hη hηbound
  obtain ⟨W,hWTrace,hW,hWNorm⟩ := hChart V q σ hq hEquation
  refine ⟨{
    atlas := A
    index := j
    point_source := hPChart
    chart_smooth := hE
    inverse_smooth := hEi
    δ := δ
    N := N
    δ_pos := hδ
    δ_le_N := hδN
    source_annulus := hSource
    J := J
    C := C
    L := L
    μ := μ
    μ_pos := hμ
    flux_smooth := hJ
    flux_zero := hJ0
    flux_lipschitz := hC
    derivative_lipschitz := hL
    flux_monotone := hMono
    exact_annular_flux := hMatch
    original_noncritical_range := ?_
    V := V
    σ := σ
    q := q
    affine_state := hV
    base_original := hVBase
    source_original := hσ
    rows_original := hq
    local_weak := hEquation
    η := η
    χ := χ
    outer_support := hη
    inner_support := hχ
    outer_bound := hηbound
    actual_core := hCore
    S := S
    K := K
    S_open := hS
    inner_one := hχone
    K_compact := hK
    K_convex := hConv
    K_subset := hKS
    chart_point_in_K := hP0K
    chart_point_boundary := hP0
    R := R
    R_pos := hR
    halfwindow := hBall
    W := W
    chart_base := hW
    chart_zero_trace := hWTrace }⟩
  intro x hx
  have hbnd := hSource hx
  exact ⟨norm_pos_iff.mp (hδ.trans hbnd.1),
    (hMatch (gradient F x) hbnd.1.le hbnd.2.le).2⟩

end WeightedCalderon.CriticalRegularity
