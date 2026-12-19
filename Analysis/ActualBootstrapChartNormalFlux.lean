module
public import ActualBootstrapChartCommonTangents
public import ActualCompactClassicalNormalFluxC1
public import ActualNativeChartInverseAETransport
/-! Actual C1/Holder normal flux on a genuine original bootstrap chart.
The SAME H2 graph constructs native H1 flux, true chain rows and the original
local weak equation. All scalar readings, compact-window Holder bounds and the
finite common tangent family are derived. This is an auxiliary conclusion
from the source-derived chart state, not an assumed boundary C2/Cinfinity result.
Attributed PDEAtlas/project actual native Piola/chain/H1/classical scalar and
finite tangent proofs reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory Metric Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open PDE.Elliptic.Regularity.Quasilinear
open WeightedCalderon.WeakProblem
open scoped NNReal ENNReal InnerProductSpace ContDiff Sobolev Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 24000000
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => Space (m+1)

theorem exists_actual_bootstrap_chart_C1_normal_flux
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (F f0 b : X → ℝ) (hF : ContDiff ℝ 1 F)
    (hf0 : ContDiff ℝ ∞ f0) (hb : ContDiff ℝ ∞ b)
    (Cu β : ℝ≥0) (hβ : 0 < β) (hβ1 : β < 1)
    (hDF : HolderWith Cu β (fderiv ℝ F))
    (U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X)) (P : X)
    (s : OriginalNoncriticalChartBootstrapState D p F f0 b U G P) :
    ∃ (w : X → ℝ) (r : ℝ) (a C : ℝ≥0) (θ : Fin (m+1) → X → ℝ)
      (Z : X → ℝ) (CZ : ℝ≥0),
      w=(fun y => s.η.toFun y*(F ((s.atlas.chart s.index).symm y)-
        f0 ((s.atlas.chart s.index).symm y))) ∧ ContDiff ℝ 1 w ∧
      0 < r ∧ r ≤ s.R/8 ∧ r ≤ 1/8 ∧ 0 < a ∧ a < 1 ∧ a ≤ β ∧
      (∀ k,k ≠ Fin.last m → ContDiff ℝ 1 (θ k)) ∧
      (∀ k,k ≠ Fin.last m → HolderOnWith C a (gradient (θ k))
        (closedBall ((s.atlas.chart s.index) P) (2*r)∩{x | 0 ≤ x (Fin.last m)})) ∧
      (∀ k,k ≠ Fin.last m → EqOn (θ k) (fun x => gradient w x k)
        (closedBall ((s.atlas.chart s.index) P) (2*r)∩{x | 0 ≤ x (Fin.last m)})) ∧
      ContDiff ℝ 1 Z ∧ HolderWith CZ a (fderiv ℝ Z) ∧
      EqOn Z (fun y => actualCenteredChartFlux (s.atlas.chart s.index) s.J (gradient f0)
        (y,gradient w y) (Fin.last m))
        (closedBall ((s.atlas.chart s.index) P) (r/4)∩{x | 0 ≤ x (Fin.last m)}) := by
  classical
  let E := s.atlas.chart s.index
  let P0 := E P
  obtain ⟨w,r,a,C,θ,hwEq,hw,hr,hrR,hr1,ha,ha1,haβ,hθ,hθH,hθEq⟩ :=
    exists_actual_bootstrap_chart_common_tangential_family D p hp F f0 b hF hf0 hb
      Cu β hβ hβ1 hDF U G P s
  let K := closedBall P0 (2*r)∩{x : X | 0 ≤ x (Fin.last m)}
  let B := actualCenteredChartFlux E s.J (gradient f0)
  let O := E.target ×ˢ (univ : Set X)
  let fClass : X → ℝ := fun y => inverseChartJacobianWeight E y*
    actualClassicalShiftedSource s.J b f0 (E.symm y,gradient F (E.symm y))
  have hHalfClosed : IsClosed {x : X | 0 ≤ x (Fin.last m)} :=
    isClosed_le continuous_const
      (PiLp.continuous_apply (p := 2) (β := fun _ : Fin (m+1) => ℝ) (Fin.last m))
  have hKC : IsClosed K := isClosed_closedBall.inter hHalfClosed
  have hK : IsCompact K := (isCompact_closedBall P0 (2*r)).of_isClosed_subset hKC inter_subset_left
  have hHalfConv : Convex ℝ {x : X | 0 ≤ x (Fin.last m)} := by
    intro x hx y hy c d hc hd hcd
    change 0 ≤ (c • x+d • y) (Fin.last m)
    simpa only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using
      add_nonneg (mul_nonneg hc hx) (mul_nonneg hd hy)
  have hConv : Convex ℝ K := (convex_closedBall P0 (2*r)).inter hHalfConv
  have hKOld : K ⊆ s.K := by
    intro y hy
    apply s.halfwindow
    refine ⟨?_,?_⟩
    · simpa [PDE.Common.lastIndex,Fin.last] using hy.2
    · have hd : dist y P0 ≤ 2*r := hy.1
      change dist y P0 < 4*s.R
      linarith only [hd,hrR,s.R_pos]
  have hKT : K ⊆ E.target := by
    intro y hy
    apply s.inner_support
    apply subset_tsupport s.χ.toFun
    change s.χ.toFun y ≠ 0
    rw [s.inner_one y (s.K_subset (hKOld hy))]
    exact one_ne_zero
  have hClosureK : closure (HalfSpace.upper (m+1)∩ball P0 (2*r)) ⊆ K := by
    apply closure_minimal _ hKC
    intro y hy
    refine ⟨ball_subset_closedBall hy.2,?_⟩
    have hy0 : 0 < y (PDE.Common.lastIndex (n := m+1)) := hy.1
    simpa [PDE.Common.lastIndex,Fin.last] using hy0.le
  have hDiameter : ∀ x ∈ K,∀ y ∈ K,dist x y ≤ 1 := by
    intro x hx y hy
    have hxD : dist x P0 ≤ 2*r := hx.1
    have hyD : dist y P0 ≤ 2*r := hy.1
    have ht := dist_triangle_right x y P0
    linarith only [ht,hxD,hyD,hr1]
  have hdGrad : ContDiff ℝ ∞ (gradient f0) :=
    (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.contDiff.comp
      (hf0.fderiv_right (m := ∞) (by simp))
  have hO : IsOpen O := E.open_target.prod isOpen_univ
  have hB : ContDiffOn ℝ ∞ B O :=
    actual_centered_chart_flux_joint_smooth_on_target E s.chart_smooth s.inverse_smooth
      s.J (gradient f0) s.flux_smooth hdGrad
  have hB0 : B 0=0 := actual_centered_chart_flux_zero E s.J (gradient f0) 0
  obtain ⟨Cw,hGw⟩ := exists_actual_compact_shifted_pullback_gradient_holder F hF
    Cu β hβ hβ1.le hDF (fun y => E.symm y) s.inverse_smooth s.η.toFun f0
    s.η.contDiff hf0 s.K_compact s.K_convex
  have hGwOld : HolderOnWith Cw β (gradient w) s.K := by
    simpa only [hwEq] using hGw
  have hGwK := actual_holderOn_decrease_exponent_of_diameter_le_one K
    (gradient w) Cw a β haβ hDiameter (hGwOld.mono hKOld)
  obtain ⟨Cf,hCf⟩ := exists_actual_classical_shifted_chart_source_holder E
    s.chart_smooth s.inverse_smooth s.J b f0 s.flux_smooth hb hf0 F hF
    Cu β hβ hβ1.le hDF hK hConv hKT
  have hFClass : HolderOnWith Cf a fClass K :=
    actual_holderOn_decrease_exponent_of_diameter_le_one K fClass Cf a β haβ hDiameter hCf
  obtain ⟨v,Kjet,hvEq,hv,hvc,hBaseW,hGradW,hKjet,hKjetO,hRangeJet⟩ :=
    exists_actual_classical_chart_H2_value_gradient_and_compact_range s.atlas s.index
      s.η s.χ s.outer_support s.inner_support s.V s.W s.chart_base
      (fun x => F x-f0 x) (hF.sub (hf0.of_le (by simp))) s.base_original
  have hvw : v=w := hvEq.trans hwEq.symm
  have hBaseW' : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) s.W) : X → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1))] w := by
    simpa only [hvw] using hBaseW
  have hGradW' : (wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) s.W) : X → X)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1))] gradient w := by
    simpa only [hvw] using hGradW
  obtain ⟨Q,fNative,hQ,hDQ,hfNative,hWeak⟩ :=
    exists_actual_native_chart_H1_flux_local_equation s.atlas s.index
      s.chart_smooth s.inverse_smooth s.η s.χ s.outer_support s.inner_support s.actual_core
      s.V s.W s.chart_base s.J (gradient f0) s.flux_smooth hdGrad s.q s.σ
      s.rows_original s.local_weak Kjet hKjet hKjetO hRangeJet s.S s.inner_one
  let Dsmall := HalfSpace.upper (m+1)∩ball P0 (2*r)
  have hDs : IsOpen Dsmall := (HalfSpace.isOpen_upper (m+1)).inter isOpen_ball
  have hDu : Dsmall ⊆ HalfSpace.upper (m+1) := inter_subset_left
  have hSub : SobolevSpace.domainMeasure (m+1) Dsmall ≤
      SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)) := domainMeasure_le hDu
  have hDK : Dsmall ⊆ K := subset_closure.trans hClosureK
  have hDχ : ∀ y ∈ Dsmall,y ∈ tsupport s.χ.toFun := by
    intro y hy
    apply subset_tsupport s.χ.toFun
    change s.χ.toFun y ≠ 0
    rw [s.inner_one y (s.K_subset (hKOld (hDK hy)))]
    exact one_ne_zero
  have hBaseQ : (wkpBaseCoordinateCLM (Q (Fin.last m)) : X → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Dsmall] fun y => B (y,gradient w y) (Fin.last m) := by
    filter_upwards [hQ.filter_mono (ae_mono hSub),hGradW'.filter_mono (ae_mono hSub),
      ae_restrict_mem hDs.measurableSet] with y hq hg hy
    simpa only [hg] using hq (hDχ y hy) (Fin.last m)
  have hσInv := actual_native_chart_inverse_target_ae_transport s.atlas s.index
    (s.σ : X → ℝ) (fun x => actualClassicalShiftedSource s.J b f0 (x,gradient F x)) s.source_original
  have hFN : (fNative : X → ℝ)=ᵐ[SobolevSpace.domainMeasure (m+1) Dsmall] fClass := by
    filter_upwards [hfNative.filter_mono (ae_mono hSub),hσInv.filter_mono (ae_mono hSub),
      ae_restrict_mem hDs.measurableSet] with y hf hs hy
    have ht := hKT (hDK hy)
    simpa only [fClass,inverseChartJacobianWeight,hs ht] using hf ht
  have hTBase (k : Fin (m+1)) (hk : k ≠ Fin.last m) :
      (wkpBaseCoordinateCLM (partialDerivCLM k s.W) : X → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) Dsmall] θ k := by
    have hBT : wkpBaseCoordinateCLM (partialDerivCLM k s.W)=
        wkpCoordinateCLM (singleDerivIndex (m+1) k) (lowerOrderCLM (by omega : 1≤2) s.W) := by
      rw [wkpBaseCoordinateCLM_partialDerivCLM]
      rfl
    rw [hBT]
    have hPartial := wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn
      (HalfSpace.isOpen_upper (m+1)) (lowerOrderCLM (by omega : 1≤2) s.W) hw.contDiffOn hBaseW' k
    filter_upwards [hPartial.filter_mono (ae_mono hSub),ae_restrict_mem hDs.measurableSet]
      with y hpart hy
    exact hpart.trans ((PDE.gradient_apply_eq_partialDeriv w y k).symm.trans
      (hθEq k hk (hDK hy)).symm)
  have hRows : ∀ k,k ≠ Fin.last m → ∀ i,
      (wkpCoordinateCLM (singleDerivIndex (m+1) k) (Q i) : X → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) Dsmall] fun y =>
          fderiv ℝ B (y,gradient w y) (EuclideanSpace.single k 1,gradient (θ k) y) i := by
    intro k hk
    apply actual_native_tangential_flux_rows_of_classical_tangent hDs hDu s.W Q B w (θ k)
      (hθ k hk).contDiffOn k (hGradW'.filter_mono (ae_mono hSub)) (hTBase k hk)
    intro i
    filter_upwards [hDQ.filter_mono (ae_mono hSub),ae_restrict_mem hDs.measurableSet] with y hd hy
    exact hd (hDχ y hy) i k
  have hWeakSmall : ∀ V : Wkp0SpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
      (∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)),
        y ∉ ball P0 (2*r) → baseCoordCLM V y=0) →
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i V⟫_ℝ)=⟪fNative,baseCoordCLM V⟫_ℝ := by
    intro V hV
    apply hWeak
    filter_upwards [hV,ae_restrict_mem (HalfSpace.isOpen_upper (m+1)).measurableSet] with y hy hu
    intro hs
    apply hy
    intro hb
    exact hs (s.K_subset (hKOld (hDK ⟨hu,hb⟩)))
  have hP0 : P0 (Fin.last m)=0 := by
    have hb0 := s.chart_point_boundary
    change P0 (PDE.Common.lastIndex (n := m+1))=0 at hb0
    simpa [PDE.Common.lastIndex,Fin.last] using hb0
  obtain ⟨Z,CZ,hZ,hZH,hZEq⟩ := exists_actual_compact_joint_normal_flux_C1_scalar P0 hP0
    (by positivity : 0 < 2*r) B O hO hB hB0 K hK hConv hClosureK
    w fClass θ Cw C Cf a ha ha1 hGwK hθH hFClass
    (fun y hy => ⟨hKT hy,mem_univ _⟩) Q fNative hWeakSmall hBaseQ hFN hRows
  have hRadius : (2*r)/8=r/4 := by ring
  refine ⟨w,r,a,C,θ,Z,CZ,hwEq,hw,hr,hrR,hr1,ha,ha1,haβ,hθ,hθH,hθEq,hZ,hZH,?_⟩
  simpa only [hRadius] using hZEq

end WeightedCalderon.CriticalRegularity
