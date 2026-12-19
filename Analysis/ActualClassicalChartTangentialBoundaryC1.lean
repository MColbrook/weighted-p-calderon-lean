module
public import ActualClassicalChartTangentialEquation
public import ActualClassicalChartGradientIdentity
public import ActualC1HolderJetComposition
public import ActualClassicalShiftedSourceSmooth
public import ActualCenteredChartHolderData
public import ActualCenteredChartStatePositivity
public import ActualNativeChartInverseAETransport
public import ActualLocalLinearBoundaryCompactData
/-! Actual tangential boundary C1 Holder regularity of the SAME native H2 chart.
The original physical flux equation constructs the tangential H10 equation;
the actual original C1 Holder scalar constructs its coefficient and source
Holder budgets; its physical noncritical p-flux range gives pointwise positive
definiteness even on the closed face. Compactness derives ellipticity, and the
actual flat linear boundary theorem constructs the regular tangential scalar.
No linearized PDE, coefficient/load regularity, ellipticity constants, or
tangential regularity conclusion is supplied. The true physical scalar source,
actual chart/H2 and noncritical range remain explicit intermediate inputs,
constructed by the original source factories. Fixed-background auxiliary only;
no original boundary C2/infinity or coefficient-family assertion is made.
Attributed PDEAtlas/Mathlib and independently reviewed project proofs reused;
new assembly Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GraphSpace.BoundaryRegularity
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev Topology ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16000000
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_actual_classical_chart_tangential_boundary_C1
    {Ω : Set X} (hΩ : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω) (a : Fin hΩ.N)
    (hE : ContDiff ℝ ∞ (fun x => hΩ.chart a x))
    (hEi : ContDiff ℝ ∞ (fun y => (hΩ.chart a).symm y))
    (η χ : _root_.TestFunction (⊤ : Opens X) ℝ ⊤)
    (hη : tsupport η.toFun ⊆ (hΩ.chart a).target)
    (hχ : tsupport χ.toFun ⊆ (hΩ.chart a).target)
    (hCore : ∀ y ∈ tsupport χ.toFun,η.toFun =ᶠ[𝓝 y] 1)
    (V : Wkp0SpaceOn (m+1) 1 2 Ω)
    (W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (hW : (W.val (baseIndex (m+1) 2) : X → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun y => η.toFun y*baseCoordCLM V ((hΩ.chart a).symm y))
    (hTrace : lowerOrderCLM (by omega : 1 ≤ 2) W ∈
      wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := HalfSpace.upper (m+1)))
    (J : X → X) (b d : X → ℝ)
    (hJ : ContDiff ℝ ∞ J) (hb : ContDiff ℝ ∞ b) (hd : ContDiff ℝ ∞ d)
    (q : Fin (m+1) → DerivLp (m+1) 2 Ω) (σ : DerivLp (m+1) 2 Ω)
    (hq : ∀ᵐ x ∂domainMeasure (m+1) Ω,
      J (WithLp.toLp 2 (fun i => derivCoordCLM i V x)+gradient d x)-J (gradient d x)=
        WithLp.toLp 2 (fun i => q i x))
    (hWeak : ∀ v : Wkp0SpaceOn (m+1) 1 2 Ω,
      (∀ᵐ x ∂domainMeasure (m+1) Ω,x ∉ (hΩ.chart a).source → baseCoordCLM v x=0) →
      (∑ i,⟪q i,derivCoordCLM i v⟫_ℝ)=⟪σ,baseCoordCLM v⟫_ℝ)
    (F0 : X → ℝ) (hF0 : ContDiff ℝ 1 F0)
    (hV : (baseCoordCLM V : X → ℝ)=ᵐ[domainMeasure (m+1) Ω] fun x => F0 x-d x)
    (Cu β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hDF : HolderWith Cu β (fderiv ℝ F0))
    (hσ : (σ : X → ℝ)=ᵐ[domainMeasure (m+1) Ω]
      fun x => actualClassicalShiftedSource J b d (x,gradient F0 x))
    (p : ℝ) (hp : 1 < p)
    (hRange : ∀ x ∈ (hΩ.chart a).source,
      gradient F0 x ≠ 0 ∧ fderiv ℝ J (gradient F0 x)=fluxDerivative p 1 (gradient F0 x))
    (S : Set X) (hS : IsOpen S) (hχone : ∀ y ∈ S,χ.toFun y=1)
    (K : Set X) (hK : IsCompact K) (hConv : Convex ℝ K) (hKS : K ⊆ S)
    (P0 : X) (hP0 : P0 ∈ HalfSpace.boundary (m+1))
    {R : ℝ} (hR : 0 < R) (hBall : nativeClosedUpperBall P0 (4*R) ⊆ K)
    (k : Fin (m+1)) (hk : k ≠ PDE.Common.lastIndex (n := m+1)) :
    ∃ (w : X → ℝ) (T : Wkp0SpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
      (r : ℝ) (α C : ℝ≥0) (θ : X → ℝ),
      w=(fun y => η.toFun y*(F0 ((hΩ.chart a).symm y)-d ((hΩ.chart a).symm y))) ∧
      ContDiff ℝ 1 w ∧
      (T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))=partialDerivCLM k W ∧
      0 < r ∧ r ≤ R/4096 ∧ 0 < α ∧ α < 1 ∧
      ContDiff ℝ 1 θ ∧ HolderWith C α (fderiv ℝ θ) ∧
      (∀ x ∈ HalfSpace.boundary (m+1)∩closedBall P0 r,θ x=0) ∧
      θ =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P0 r)] PDE.partialDeriv k w := by
  have hdGrad : ContDiff ℝ ∞ (gradient d) := by
    have hRiesz : ContDiff ℝ ∞ (fun L : X →L[ℝ] ℝ =>
        (InnerProductSpace.toDual ℝ X).symm L) :=
      (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.contDiff
    exact hRiesz.comp (hd.fderiv_right (m := ∞) (by simp))
  obtain ⟨w,Ca,a0,T,L,hwEq,hw,_,_,_,hT,hTbase,_,hA,hEquation,hForcing⟩ :=
    exists_actual_classical_chart_tangential_linearized_equation hΩ a hE hEi
      η χ hη hχ hCore V W hW hTrace k hk J (gradient d) hJ hdGrad q σ hq hWeak
      (fun x => F0 x-d x) (hF0.sub (hd.of_le (by simp))) hV S hS hχone
  have hwFormula : w=(fun y => η.toFun y*
      (F0 ((hΩ.chart a).symm y)-d ((hΩ.chart a).symm y))) := hwEq
  have hChiK : ∀ y ∈ K,y ∈ tsupport χ.toFun := by
    intro y hy
    apply subset_tsupport χ.toFun
    change χ.toFun y ≠ 0
    rw [hχone y (hKS hy)]
    exact one_ne_zero
  have hKT : K ⊆ (hΩ.chart a).target := fun y hy => hχ (hChiK y hy)
  have hEtaK : ∀ y ∈ K,η.toFun =ᶠ[𝓝 y] 1 :=
    fun y hy => hCore y (hChiK y hy)
  obtain ⟨CW,hGradw⟩ := exists_actual_compact_shifted_pullback_gradient_holder F0 hF0
    Cu β hβ0 hβ1.le hDF (fun y => (hΩ.chart a).symm y) hEi η.toFun d
    η.contDiff hd hK hConv
  have hGradw' : HolderOnWith CW β (gradient w) K := by
    simpa only [hwFormula] using hGradw
  let fFlat (y : X) := inverseChartJacobianWeight (hΩ.chart a) y*
    actualClassicalShiftedSource J b d ((hΩ.chart a).symm y,gradient F0 ((hΩ.chart a).symm y))
  obtain ⟨MF,hFlat⟩ := exists_actual_classical_shifted_chart_source_holder
    (hΩ.chart a) hE hEi J b d hJ hb hd F0 hF0 Cu β hβ0 hβ1.le hDF hK hConv hKT
  obtain ⟨KA,KF,hAH,hFH⟩ := exists_actual_centered_chart_holder_linear_data
    (hΩ.chart a) hE hEi J (gradient d) hJ hdGrad K hK hConv hKT w fFlat
      CW MF β hβ0 hβ1.le hGradw' hFlat k
  let B := actualCenteredChartFlux (hΩ.chart a) J (gradient d)
  let A (i j : Fin (m+1)) (y : X) :=
    fderiv ℝ B (y,gradient w y) (0,EuclideanSpace.single j 1) i
  let load (i : Fin (m+1)) (y : X) :=
    -fderiv ℝ B (y,gradient w y) (EuclideanSpace.single k 1,0) i-
      (if i=k then fFlat y else 0)
  have hPos : ∀ y ∈ K,Matrix.PosDef (fun i j => A i j y) := by
    intro y hy
    have hState : chartGradientMap (hΩ.chart a) y (gradient w y)+
        gradient d ((hΩ.chart a).symm y)=gradient F0 ((hΩ.chart a).symm y) := by
      simpa only [hwFormula] using
        actual_classical_shifted_chart_gradient_on_cutoff_core (hΩ.chart a)
          (hE.of_le (by simp)) (hEi.of_le (by simp)) F0 d hF0 (hd.of_le (by simp))
          η.toFun y (hKT hy) (hEtaK y hy)
    obtain ⟨hNonzero,hDJ⟩ := hRange ((hΩ.chart a).symm y) ((hΩ.chart a).map_target (hKT hy))
    apply actual_centered_chart_state_matrix_posDef_on_pflux_range
      (hΩ.chart a) hE hEi J (gradient d) hJ hdGrad p hp y (gradient w y) (hKT hy)
    · rw [hState]
      exact hNonzero
    · rw [hState]
      exact hDJ
  have hUpper := (HalfSpace.isOpen_upper (m+1)).measurableSet
  have hUK : MeasurableSet (HalfSpace.upper (m+1)∩K) := hUpper.inter hK.measurableSet
  have hμK : domainMeasure (m+1) (HalfSpace.upper (m+1)∩K) ≤
      domainMeasure (m+1) (HalfSpace.upper (m+1)) := domainMeasure_le inter_subset_left
  have hArep : ∀ i j,(a0 i j : X → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩K)] A i j := by
    intro i j
    filter_upwards [(hA i j).filter_mono (ae_mono hμK),ae_restrict_mem hUK] with y hy hym
    exact hy (hKS hym.2)
  have hTransport := actual_native_chart_inverse_target_ae_transport hΩ a
    (σ : X → ℝ) (fun x => actualClassicalShiftedSource J b d (x,gradient F0 x)) hσ
  have hμKS : domainMeasure (m+1) (HalfSpace.upper (m+1)∩K) ≤
      domainMeasure (m+1) (HalfSpace.upper (m+1)∩S) :=
    domainMeasure_le (fun x hx => ⟨hx.1,hKS hx.2⟩)
  have hLoadrep : ∀ i,(L i : X → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩K)] load i := by
    intro i
    filter_upwards [(hForcing i).filter_mono (ae_mono hμKS),
      hTransport.filter_mono (ae_mono hμK),ae_restrict_mem hUK] with y hy ht hym
    have hσy := ht (hKT hym.2)
    rw [hσy] at hy
    simpa only [load,B,fFlat,inverseChartJacobianWeight] using hy
  obtain ⟨r,α,C,θ,G,hr,hrR,hα0,hα1,hθ,hθH,hFace,hθAE,_,_⟩ :=
    exists_actual_local_linear_boundary_C1_of_compact_posDef P0 hP0 hR K hK hBall
      hβ0 hβ1 A hAH hPos a0 hArep T L load hLoadrep hFH (fun v _ => hEquation v)
  refine ⟨w,T,r,α,C,θ,hwFormula,hw,hT,hr,hrR,hα0,hα1,hθ,hθH,hFace,?_⟩
  exact hθAE.trans (hTbase.filter_mono (ae_mono (domainMeasure_le inter_subset_left)))

end WeightedCalderon.CriticalRegularity
