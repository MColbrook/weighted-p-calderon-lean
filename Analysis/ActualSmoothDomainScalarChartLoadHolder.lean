module
public import ActualSmoothDomainPrescribedGradientHolderTransport
public import ActualSmoothDomainPrescribedGradientChartGeometry
public import ChartSourceAEBounds
public import PDE.Elliptic.Regularity.Boundary.ChartCoefficientRegularity
import Mathlib.Tactic
/-! The literal scalar Piola load preserves the SAME Holder exponent.
Compact C1 chart/Jacobian and source value budgets are derived. Actual
inverse-chart QMP identifies the SAME native scalar load; no Df, primitive,
transported Holder certificate or boundary value of an Lp class is used. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables SobolevSpace.GraphSpace.BoundaryRegularity
open scoped NNReal ENNReal ContDiff Sobolev
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_scalar_piola_load_holder_on_compact
    {n : ℕ} (E : OpenPartialHomeomorph
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ ∞ (fun x => E x))
    (hInv : ContDiff ℝ ∞ (fun y => E.symm y))
    (K S : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (hConv : Convex ℝ K) (hKt : K⊆E.target) (hS : IsCompact S)
    (hMap : MapsTo (fun y => E.symm y) K S)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {M γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ≤1)
    (hf : HolderOnWith M γ f S) :
    ∃ C : ℝ≥0,HolderOnWith C γ (fun y =>
      |(fderiv ℝ (fun z => E.symm z) y).det| * f (E.symm y)) K := by
  have hInv1 : ContDiff ℝ 1 (fun y => E.symm y) := hInv.of_le (by simp)
  obtain ⟨L,hL⟩ := hInv1.contDiffOn.exists_lipschitzOnWith (by norm_num) hConv hK
  let CF : ℝ≥0 := M*L^(γ : ℝ)
  have hComp : HolderOnWith CF γ (fun y => f (E.symm y)) K := by
    simpa only [CF,mul_one,Function.comp_def] using
      hf.comp hL.holderOnWith hMap
  have hJac : ContDiffOn ℝ 1 (inverseChartJacobianWeight E) K :=
    (contDiffOn_inverseChartJacobianWeight E
      (hE.of_le (by simp)) (hInv.of_le (by simp))).mono hKt
  obtain ⟨CJ,BJ,hJHolder,hJBound⟩ :=
    exists_actual_holder_bound_of_compact_convex_C1 K hK hConv
      (inverseChartJacobianWeight E) hJac γ hγ1
  obtain ⟨b,hb⟩ := hS.exists_bound_of_continuousOn (hf.continuousOn hγ0)
  let BF : ℝ≥0 := ⟨max b 0,le_max_right _ _⟩
  have hFBound : ∀ y∈K,‖f (E.symm y)‖≤(BF : ℝ) :=
    fun y hy => (hb (E.symm y) (hMap hy)).trans (le_max_left _ _)
  let mulMap : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hProduct := holderOnWith_bilinear_of_bounds mulMap K
    (inverseChartJacobianWeight E) (fun y => f (E.symm y))
    CJ CF BJ BF γ hJHolder hComp hJBound hFBound
  refine ⟨‖mulMap‖₊*(BJ*CF+BF*CJ),?_⟩
  simpa only [mulMap,ContinuousLinearMap.mul_apply',inverseChartJacobianWeight]
    using hProduct

theorem exists_actual_native_scalar_chart_load_holder
    {n : ℕ} [Fact (0<n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (he : ContDiff ℝ ∞ (A.chart a)) (hei : ContDiff ℝ ∞ (A.chart a).symm)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (hConv : Convex ℝ K) (hKt : K⊆(A.chart a).target)
    (hUpper : K⊆closure (HalfSpace.upper n))
    (f0 : DerivLp n 2 Ω) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf0 : (f0 : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω] f)
    (F : DerivLp n 2 (HalfSpace.upper n))
    (hF : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y∈(A.chart a).target →
      F y=|(fderiv ℝ (fun z => (A.chart a).symm z) y).det| *
        f0 ((A.chart a).symm y))
    {M γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ≤1)
    (hf : HolderOnWith M γ f (closure Ω)) :
    ∃ C : ℝ≥0,
      HolderOnWith C γ (fun y =>
        |(fderiv ℝ (fun z => (A.chart a).symm z) y).det| *
          f ((A.chart a).symm y)) K ∧
      ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y∈K →
        F y=|(fderiv ℝ (fun z => (A.chart a).symm z) y).det| *
          f ((A.chart a).symm y) := by
  have hMap : MapsTo (fun y => (A.chart a).symm y) K (closure Ω) :=
    fun y hy => actual_boundary_chart_inverse_maps_closed_upper_to_closure
      A a (hKt hy) (hUpper hy)
  obtain ⟨C,hHolder⟩ := exists_actual_scalar_piola_load_holder_on_compact
    (A.chart a) he hei K (closure Ω) hK hConv hKt A.bounded.isCompact_closure
    hMap f hγ0 hγ1 hf
  have hInvRead := actual_inverse_chart_source_predicate_ae A a
    (fun x => f0 x=f x) hf0
  refine ⟨C,hHolder,?_⟩
  filter_upwards [hInvRead,hF] with y hRead hFy hy
  rw [hFy (hKt hy),hRead (hKt hy)]

end WeightedCalderon.CriticalRegularity
