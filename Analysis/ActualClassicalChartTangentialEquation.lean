module
public import ActualNativeChartTangentialLinearization
public import ActualClassicalChartH2GradientRange
public import PDE.Spaces.Sobolev.GraphSpace.Operators.PartialDerivativeCoordinates
/-! The actual original C1 physical reading CONSTRUCTS the compact chart gradient range and identifies the genuine native zero-trace tangential derivative with its literal classical derivative. Thus original local physical flux and source construct the actual tangential linear equation and load on the actual classical gradient, with no supplied range, derivative trace or linearized-equation certificate. This is an auxiliary true-H2 chart statement; original noncritical source H2/C1 constructions are retained separately for final assembly. Attributed PDEAtlas/Mathlib/project proofs reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

theorem exists_actual_classical_chart_tangential_linearized_equation {n : ℕ} [Fact (0<n)]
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
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv : ContDiff ℝ 1 v)
    (hu : (baseCoordCLM u : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] v)
    (S : Set (EuclideanSpace ℝ (Fin n))) (hS : IsOpen S) (hχone : ∀ y ∈ S,χ.toFun y=1) :
    ∃ (w : EuclideanSpace ℝ (Fin n) → ℝ)
      (C : ℝ≥0) (a0 : Fin n → Fin n → DerivLp n ∞ (HalfSpace.upper n))
      (T : Wkp0SpaceOn n 1 2 (HalfSpace.upper n))
      (F : Fin n → DerivLp n 2 (HalfSpace.upper n)),
      w=(fun y => η.toFun y*v ((hΩ.chart a).symm y)) ∧
      ContDiff ℝ 1 w ∧ HasCompactSupport w ∧
      ((wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) W) :
        EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n (HalfSpace.upper n)] w) ∧
      ((wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) W) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        =ᵐ[domainMeasure n (HalfSpace.upper n)] gradient w) ∧
      (T : WkpSpaceOn n 1 2 (HalfSpace.upper n))=partialDerivCLM k W ∧
      ((baseCoordCLM T : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n (HalfSpace.upper n)] PDE.partialDeriv k w) ∧
      (∀ i j,‖a0 i j‖ ≤ C) ∧
      (∀ i j,∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ S →
        a0 i j y=fderiv ℝ (actualCenteredChartFlux (hΩ.chart a) J g)
          (y,gradient w y) (0,EuclideanSpace.single j 1) i) ∧
      (∀ t : Wkp0SpaceOn n 1 2 (HalfSpace.upper n),
        variableCoeffForm (multiplicationCoefficientOperator a0) T t=
          ∑ i,⟪F i,derivCoordCLM i t⟫_ℝ) ∧
      ∀ i,(F i : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n (HalfSpace.upper n ∩ S)] fun y =>
          -fderiv ℝ (actualCenteredChartFlux (hΩ.chart a) J g)
            (y,gradient w y) (EuclideanSpace.single k 1,0) i -
          (if i=k then |(fderiv ℝ (fun z => (hΩ.chart a).symm z) y).det| *
            f ((hΩ.chart a).symm y) else 0) := by
  obtain ⟨w,K,hwEq,hw,hwc,hBase,hGrad,hK,hKO,hRange⟩ :=
    exists_actual_classical_chart_H2_value_gradient_and_compact_range
      hΩ a η χ hη hχ u W hW v hv hu
  obtain ⟨C,a0,T,F,hT,hNorm,hA,hEquation,hForcing⟩ :=
    exists_actual_native_chart_tangential_linearized_equation
      hΩ a hE hEi η χ hη hχ hCore u W hW hTrace k hk J g hJ hg q f hq hWeak
      K hK hKO hRange S hS hχone
  refine ⟨w,C,a0,T,F,hwEq,hw,hwc,hBase,hGrad,hT,?_,hNorm,?_,hEquation,?_⟩
  · have hBT : baseCoordCLM T =
        wkpCoordinateCLM (singleDerivIndex n k) (lowerOrderCLM (by omega : 1≤2) W) := by
      change wkpBaseCoordinateCLM (T : WkpSpaceOn n 1 2 (HalfSpace.upper n))=_
      rw [hT,wkpBaseCoordinateCLM_partialDerivCLM]
      rfl
    rw [hBT]
    exact wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn (HalfSpace.isOpen_upper n)
      (lowerOrderCLM (by omega : 1≤2) W) hw.contDiffOn hBase k
  · intro i j
    filter_upwards [hA i j,hGrad] with y hy hg
    intro hs
    simpa only [hg] using hy hs
  · intro i
    have hSub : domainMeasure n (HalfSpace.upper n ∩ S) ≤
        domainMeasure n (HalfSpace.upper n) := domainMeasure_le inter_subset_left
    filter_upwards [hForcing i,hGrad.filter_mono (ae_mono hSub)] with y hy hg
    simpa only [hg] using hy

end WeightedCalderon.CriticalRegularity
