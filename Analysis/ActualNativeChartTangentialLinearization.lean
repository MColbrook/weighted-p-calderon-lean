module
public import ActualNativeChartH1FluxEquation
public import ActualNativeProductDerivativeCoefficients
public import ActualLocalPositionLinearizedEquation
/-! Actual tangential zero-trace H1 graph, bounded native state-derivative coefficients and true divergence-load equation constructed from the ORIGINAL local physical centered equation and its genuine H2 chart graph. Position derivative, BOTH actual chart gradient maps and determinant-weighted ORIGINAL source are retained. All flux rows, derivative coefficients, scalar-source locality and differentiated weak equation are constructed. No derivative-trace, linearized PDE, coefficient graph or forcing certificate is supplied. The compact attained range remains an explicit local hypothesis for subsequent source C1 identification. PDEAtlas/Mathlib/project proofs reused with attribution. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

theorem exists_actual_native_chart_tangential_linearized_equation {n : ℕ} [Fact (0<n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin hΩ.N)
    (hE : ContDiff ℝ ∞ (fun x => hΩ.chart a x))
    (hEi : ContDiff ℝ ∞ (fun y => (hΩ.chart a).symm y))
    (η χ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hη : tsupport η.toFun ⊆ (hΩ.chart a).target)
    (hχ : tsupport χ.toFun ⊆ (hΩ.chart a).target)
    (hCore : ∀ y ∈ tsupport χ.toFun,η.toFun =ᶠ[𝓝 y] 1)
    (u : Wkp0SpaceOn n 1 2 Ω) (W : WkpSpaceOn n 2 2 (HalfSpace.upper n))
    (hW : (W.val (baseIndex n 2) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)]
        fun y => η.toFun y*baseCoordCLM u ((hΩ.chart a).symm y))
    (hTrace : lowerOrderCLM (by omega : 1≤2) W ∈
      wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := HalfSpace.upper n))
    (k : Fin n) (hk : k ≠ PDE.Common.lastIndex (n := n))
    (J g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hJ : ContDiff ℝ ∞ J) (hg : ContDiff ℝ ∞ g)
    (q : Fin n → DerivLp n 2 Ω) (f : DerivLp n 2 Ω)
    (hq : ∀ᵐ x ∂domainMeasure n Ω,
      J (WithLp.toLp 2 (fun i => derivCoordCLM i u x)+g x)-J (g x)=
        WithLp.toLp 2 (fun i => q i x))
    (hWeak : ∀ v : Wkp0SpaceOn n 1 2 Ω,
      (∀ᵐ x ∂domainMeasure n Ω,x ∉ (hΩ.chart a).source → baseCoordCLM v x=0) →
      (∑ i,⟪q i,derivCoordCLM i v⟫_ℝ)=⟪f,baseCoordCLM v⟫_ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hK : IsCompact K) (hKO : K ⊆ (hΩ.chart a).target ×ˢ Set.univ)
    (hRange : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ tsupport χ.toFun →
      (y,wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) W) y) ∈ K)
    (S : Set (EuclideanSpace ℝ (Fin n))) (hS : IsOpen S) (hχone : ∀ y ∈ S,χ.toFun y=1) :
    ∃ (C : ℝ≥0) (a0 : Fin n → Fin n → DerivLp n ∞ (HalfSpace.upper n))
      (T : Wkp0SpaceOn n 1 2 (HalfSpace.upper n))
      (F : Fin n → DerivLp n 2 (HalfSpace.upper n)),
      (T : WkpSpaceOn n 1 2 (HalfSpace.upper n))=partialDerivCLM k W ∧
      (∀ i j,‖a0 i j‖ ≤ C) ∧
      (∀ i j,∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ S →
        a0 i j y=fderiv ℝ (actualCenteredChartFlux (hΩ.chart a) J g)
          (y,wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) W) y)
          (0,EuclideanSpace.single j 1) i) ∧
      (∀ v : Wkp0SpaceOn n 1 2 (HalfSpace.upper n),
        variableCoeffForm (multiplicationCoefficientOperator a0) T v=
          ∑ i,⟪F i,derivCoordCLM i v⟫_ℝ) ∧
      ∀ i,(F i : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n (HalfSpace.upper n ∩ S)] fun y =>
          -fderiv ℝ (actualCenteredChartFlux (hΩ.chart a) J g)
            (y,wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) W) y)
            (EuclideanSpace.single k 1,0) i -
          (if i=k then |(fderiv ℝ (fun z => (hΩ.chart a).symm z) y).det| *
            f ((hΩ.chart a).symm y) else 0) := by
  obtain ⟨Q,F0,hQ,hDQ,hF0,hLocal⟩ := exists_actual_native_chart_H1_flux_local_equation
    hΩ a hE hEi η χ hη hχ hCore u W hW J g hJ hg q f hq hWeak K hK hKO hRange S hχone
  obtain ⟨T,hT⟩ := exists_actual_native_tangential_H2_derivative_H10 W hTrace k hk
  let B := actualCenteredChartFlux (hΩ.chart a) J g
  let Z (y : EuclideanSpace ℝ (Fin n)) :=
    (y,wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) W) y)
  have hSχ : S ⊆ tsupport χ.toFun := by
    intro y hy
    exact subset_tsupport χ.toFun (by change χ.toFun y ≠ 0; rw [hχone y hy]; norm_num)
  have hRangeS : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ S → Z y ∈ K :=
    hRange.mono fun y hy hs => hy (hSχ hs)
  have hZ : AEStronglyMeasurable Z (domainMeasure n (HalfSpace.upper n)) := by
    have hId : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) => y)
        (domainMeasure n (HalfSpace.upper n)) := continuous_id.aestronglyMeasurable
    exact hId.prodMk (Lp.memLp (wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) W))).aestronglyMeasurable
  obtain ⟨C,a0,hNorm,hA⟩ := exists_actual_local_native_product_derivative_coefficients
    B ((hΩ.chart a).target ×ˢ Set.univ) K
    ((hΩ.chart a).open_target.prod isOpen_univ) hK hKO
    (actual_centered_chart_flux_joint_smooth_on_target (hΩ.chart a) hE hEi J g hJ hg)
    (actual_centered_chart_flux_zero (hΩ.chart a) J g 0) Z hZ S hRangeS
  have hAgree (i : Fin n) : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ S →
      wkpBaseCoordinateCLM (Q i) y=wkpBaseCoordinateCLM (Q i) y :=
    Filter.Eventually.of_forall fun _ _ => rfl
  have hChain : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ S → ∀ i,
      wkpCoordinateCLM (singleDerivIndex n k) (Q i) y =
        fderiv ℝ B (Z y) (EuclideanSpace.single k 1,wkpGradientCLM (partialDerivCLM k W) y) i :=
    hDQ.mono fun y hy hs i => hy (hSχ hs) i k
  obtain ⟨F,hEquation,hForcing⟩ := exists_actual_local_native_position_dependent_linearized_equation
    (HalfSpace.isOpen_upper n) hS B W k T hT Q
    (fun i => wkpBaseCoordinateCLM (Q i)) F0 hAgree hLocal hChain a0 hA
  refine ⟨C,a0,T,F,hT,hNorm,hA,hEquation,?_⟩
  intro i
  have hSub : domainMeasure n (HalfSpace.upper n ∩ S) ≤
      domainMeasure n (HalfSpace.upper n) := domainMeasure_le inter_subset_left
  filter_upwards [hForcing i,hF0.filter_mono (ae_mono hSub),
    ae_restrict_mem ((HalfSpace.isOpen_upper n).inter hS).measurableSet]
    with y hy hFy hyS
  rw [hy,hFy (hχ (hSχ hyS.2))]

end WeightedCalderon.CriticalRegularity
