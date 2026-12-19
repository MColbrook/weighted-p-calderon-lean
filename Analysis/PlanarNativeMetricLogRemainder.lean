module
public import PlanarNativeParametrixComparison
public import NativeMetricPointFamilyRestriction
public import PlanarNormalLogPhysicalLpParametrix
public import PlanarLogNormDiscrepancy
public import GlobalMetricNativeCoefficients
public import SmoothMetricExtension
public import OpenBallLocalization
import Mathlib.Tactic

/-! The actual bounded planar logarithmic remainder for the ORIGINAL native
metric Green distribution. Local coefficient extension, normal charts, rough
residual sources, the fixed inverse, harmonic correction and every uniform
constant are constructed internally. Only the original native full Green law,
symmetry and smooth off-diagonal density reading are inputs.
No column L1, source-inverse, remainder, joint diagonal continuity or desired
estimate certificate is assumed. New AI assembly: Codex AI;
all reused attributed normal-coordinate, variational and native-distribution
foundations retain their provenance. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace Metric CalderonN PotentialTheory
open SobolevSpace.GraphSpace
open scoped ContDiff Topology ENNReal Distributions Sobolev
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem exists_native_metric_green_planar_log_bound
    (S : Opens E) (g : MetricField 2) (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (by norm_num) S S g hg psi) =
        ∫ x,psi (x,x) * chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T psi = T (nativeProductTestSwap S S psi))
    (G : E × E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun p : E × E => chartVolume g p.1 * G p * chartVolume g p.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤)
    (q0 : E) (hq0 : q0 ∈ (S : Set E)) :
    ∃ r > 0,Metric.closedBall q0 r ⊆ (S : Set E) ∧
      ∃ C : ℝ,0 ≤ C ∧ ∀ x ∈ Metric.closedBall q0 r,
        ∀ q ∈ Metric.closedBall q0 r,x ≠ q →
          |G (x,q) + (2*Real.pi)⁻¹ * Real.log (dist x q)| ≤ C := by
  classical
  obtain ⟨V,gE,hV,hqV,hVS,hgE,hEq⟩ :=
    WeightedCalderon.ConductivityMetric.exists_global_smoothMetric_of_local
      (S : Set E) S.isOpen g hg q0 hq0
  let Vo : Opens E := ⟨V,hV⟩
  obtain ⟨r0,Ω0,hr0,hΩ0ball,hqΩ0,hΩ0b,hΩ0c,hΩ0V⟩ :=
    exists_bounded_open_ball_localization Vo q0 hqV
  let Y : Set E := Metric.ball q0 (r0/2)
  let K : Set E := Metric.closedBall q0 (r0/2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hYK : Y ⊆ K := Metric.ball_subset_closedBall
  have hKΩ0 : K ⊆ (Ω0 : Set E) := by
    rw [hΩ0ball]
    exact Metric.closedBall_subset_ball (half_lt_self hr0)
  have hqY : q0 ∈ Y := Metric.mem_ball_self (half_pos hr0)
  obtain ⟨R,expMap,t,s,M,N,D,Z,hR,hExp,hNK,ht,htR,hs,hM,hN,hD,hZ,
    hRoom,hPhysical,hRight,hDiag,hResidual,hSources⟩ :=
    exists_planar_normalLog_physical_L2_parametrix
      gE hgE K Y (Ω0 : Set E) hK Metric.isOpen_ball hYK
      Ω0.isOpen hKΩ0 hΩ0c q0 hqY
  have hq0s : q0 ∈ Metric.closedBall q0 s := Metric.mem_closedBall_self hs.le
  have hClosedΩ0 : Metric.closedBall q0 s ⊆ (Ω0 : Set E) := by
    intro x hx
    have hh : (x,q0) ∈ (Ω0 : Set E) ×ˢ Y :=
      hPhysical (show (x,q0) ∈ Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s
        from ⟨hx,hq0s⟩)
    exact hh.1
  have hClosedY : Metric.closedBall q0 s ⊆ Y := by
    intro q hq
    have hh : (q0,q) ∈ (Ω0 : Set E) ×ˢ Y :=
      hPhysical (show (q0,q) ∈ Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s
        from ⟨hq0s,hq⟩)
    exact hh.2
  let Ω : Opens E := ⟨Metric.ball q0 s,Metric.isOpen_ball⟩
  have hΩClosed : (Ω : Set E) ⊆ Metric.closedBall q0 s := Metric.ball_subset_closedBall
  have hΩΩ0 : (Ω : Set E) ⊆ (Ω0 : Set E) := hΩClosed.trans hClosedΩ0
  have hΩV : (Ω : Set E) ⊆ V := hΩΩ0.trans (subset_closure.trans hΩ0V)
  have hΩS : Ω ≤ S := hΩV.trans hVS
  have hΩb : Bornology.IsBounded (Ω : Set E) := Metric.isBounded_ball
  have hΩc : IsCompact (closure (Ω : Set E)) := hΩb.isCompact_closure
  let b : Fin 2 → Fin 2 → E → ℝ := fun i j x => divergenceCoeff gE x i j
  have hb (i j : Fin 2) : ContDiff ℝ ∞ (b i j) :=
    contDiffOn_univ.mp (contDiffOn_divergenceCoeff hgE i j)
  have hbs (i j : Fin 2) (x : E) : b i j x = b j i x :=
    divergenceCoeff_symm hgE (mem_univ x) i j
  have hbpos (x : E) (_hx : x ∈ (Ω : Set E)) :
      Matrix.PosDef (fun i j => b i j x) :=
    divergenceMatrix_posDef gE x (hgE.2 x (mem_univ x))
  have hbGerm (x : E) (hx : x ∈ (Ω : Set E)) (i j : Fin 2) :
      b i j =ᶠ[nhds x] fun y => divergenceCoeff g y i j := by
    filter_upwards [hV.mem_nhds (hΩV hx)] with y hy
    change divergenceCoeff gE y i j = divergenceCoeff g y i j
    simp only [divergenceCoeff,chartVolume,hEq hy]
  obtain ⟨alpha,A,hA,hArep⟩ :=
    exists_globalMetric_native_coefficient_data Ω hΩc gE hgE
  obtain ⟨U,hUCanonical,hULaw,hURead⟩ :=
    exists_native_metric_point_family_on_subdomain
      (by norm_num) S Ω hΩS g hg T hT hSym G hG hToff b hb hbGerm
  let P : E × E → ℝ := fun p => fundamentalSolution 2 (Z p)
  let F : E → DerivLp 2 2 (Ω : Set E) := fun q =>
    if hq : q ∈ (Ω : Set E) then
      Classical.choose ((hSources q (hΩClosed hq)).2) else 0
  have hFChoice (q : E) (hq : q ∈ (Ω : Set E)) :
      F q = Classical.choose ((hSources q (hΩClosed hq)).2) := by
    dsimp only [F]
    rw [dif_pos hq]
  have hFBound (q : E) (hq : q ∈ (Ω : Set E)) : ‖F q‖ ≤ N := by
    rw [hFChoice q hq]
    exact (Classical.choose_spec ((hSources q (hΩClosed hq)).2)).2.1
  have hPoint (q : E) (hq : q ∈ (Ω : Set E)) (psi : E → ℝ)
      (hpsi : ContDiff ℝ ∞ psi) (hc : HasCompactSupport psi)
      (hsupp : tsupport psi ⊆ (Ω : Set E)) :
      (∫ x,P (x,q) * scalarMatrixNegativeDivergence b psi x) =
        psi q + ∫ x,F q x * psi x ∂volume.restrict (Ω : Set E) := by
    rw [hFChoice q hq]
    exact ((Classical.choose_spec ((hSources q (hΩClosed hq)).2)).2.2
      psi hpsi hc hsupp).2.2
  have hPli (q : E) (hq : q ∈ (Ω : Set E)) :
      LocallyIntegrableOn (fun x => P (x,q)) (Ω : Set E) :=
    (hSources q (hΩClosed hq)).1
  have hNY : NormalCoordinates Y (Ω0 : Set E) gE expMap (fun _ => R) := by
    rcases hNK.1 with ⟨U0,hU0,hTube,hSmooth⟩
    exact ⟨⟨U0,hU0,fun p hp => hTube ⟨hYK hp.1,hp.2⟩,hSmooth⟩,
      fun q hq => hNK.2 q (hYK hq)⟩
  let e : Frame 2 := fun q => smoothMetricFrame (gE q)
  have he (i : I 2) : ContDiff ℝ ∞ (fun q => e q i) :=
    normalLogCanonicalFrame_smooth gE hgE i
  have hPOff : ContDiffOn ℝ ∞ P (OffDiagonal (Ω : Set E)) :=
    contDiffOn_normalLogParametrix_offDiagonal hNY (hΩClosed.trans hClosedY)
      e D hD Z hZ
      (fun p hp => hRoom ⟨hΩClosed hp.1,hΩClosed hp.2.1⟩)
      (fun p hp => (hRight p ⟨hΩClosed hp.1,hΩClosed hp.2.1⟩).2)
  have hGOff : ContDiffOn ℝ ∞ G (OffDiagonal (Ω : Set E)) :=
    hG.mono (fun p hp => ⟨hΩS hp.1,hΩS hp.2.1,hp.2.2⟩)
  obtain ⟨r,hr,hBallΩ,C0,hC0,hCompare⟩ :=
    exists_planar_native_point_parametrix_comparison Ω hΩb A hA b hb hbs hbpos
      hArep U hULaw G P hGOff hPOff hPli hURead F N hN hFBound hPoint
      q0 (Metric.mem_ball_self hs)
  obtain ⟨A0,hA0,B0,hB0,hNorm⟩ := normalLog_inverse_distance_comparison
    e he expMap hExp hNY q0 s t ht.le D hD Z hZ hRoom hClosedY
      (fun p hp => (hRight p hp).1.le.trans (by linarith))
      (fun p hp => (hRight p hp).2) hDiag
  let CLog : ℝ := (2*Real.pi)⁻¹ * (|Real.log A0| + |Real.log B0|)
  have hCLog : 0 ≤ CLog := by positivity
  refine ⟨r,hr,hBallΩ.trans hΩS,C0+CLog,add_nonneg hC0 hCLog,?_⟩
  intro x hx q hq hxq
  have hxs : x ∈ Metric.closedBall q0 s := hΩClosed (hBallΩ hx)
  have hqs : q ∈ Metric.closedBall q0 s := hΩClosed (hBallΩ hq)
  have hz : Z (x,q) ≠ 0 := normalLogInverse_ne_zero_of_forward hNY e
    (hClosedY hqs) ((hRight (x,q) ⟨hxs,hqs⟩).2) hxq
  have hLogs := planar_model_log_discrepancy_of_norm_comparison
    x q (Z (x,q)) hxq hz A0 B0 hA0 hB0
      (hNorm x hxs q hqs).1 (hNorm x hxs q hqs).2
  have hCmp := hCompare x hx q hq hxq
  have hSum := (abs_add_le (G (x,q)-P (x,q))
    (P (x,q)+(2*Real.pi)⁻¹*Real.log (dist x q))).trans
      (add_le_add hCmp hLogs)
  convert hSum using 1 <;> dsimp only [P,CLog] <;> congr 1 <;> ring

end WeightedCalderon.DistributionRegularity
