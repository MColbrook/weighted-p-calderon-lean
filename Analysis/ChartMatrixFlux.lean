module

public import ChartMatrixAlgebra
public import NativeMatrixFlux

/-! True linear Piola flux represented by the constructed measurable matrix.
The actual physical matrix-gradient L2 rows are transported through the
restricted inverse chart by genuine quasi-measure preservation. The actual
H1 component chain rule reconstructs the physical gradient on the locally-
one core; exact finite-coordinate matrix algebra then identifies the target
L2 flux with C times the true native weak chart gradient. No C0 gradient,
derivative of B, supplied chain-rule equality or autonomous nonlinear
curved equation is assumed. The actual representative premises are provided
by the proved matrix/flux extension constructors in the later weak-equation
assembly. Attributed proof reuse through imports; Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

 theorem actual_matrixFlux_inverse_chart_ae {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (U : WkpSpaceOn n 1 2 Ω) :
    ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ (A.chart a).target →∀ i : Fin n,
      actualMatrixFlux B U i ((A.chart a).symm y)=
        ∑ j : Fin n,B i j ((A.chart a).symm y)*
          wkpCoordinateCLM (singleDerivIndex n j) U ((A.chart a).symm y) := by
  let E := SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a
  have hs : E.source ⊆ Ω := fun _ hx => hx.2
  have hlocal : ∀ᵐ y ∂domainMeasure n E.target,∀ i : Fin n,
      actualMatrixFlux B U i ((A.chart a).symm y)=
        ∑ j : Fin n,B i j ((A.chart a).symm y)*
          wkpCoordinateCLM (singleDerivIndex n j) U ((A.chart a).symm y) :=
    (quasiMeasurePreserving_partialHomeomorph (E := E.symm)
      (A.chart_symm_contDiff a) (A.chart_contDiff a)).ae
        (ae_restrict_of_ae_restrict_of_subset hs (actualMatrixFlux_ae B U))
  have himp := (ae_restrict_iff' E.open_target.measurableSet).mp hlocal
  filter_upwards [ae_restrict_of_ae himp,
    ae_restrict_mem (μ := volume) (HalfSpace.measurableSet_upper n)] with y hy hyupper hyt i
  have hyE : y ∈ E.target := by
    rw [SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ_target_eq_target_inter_upper]
    exact ⟨hyt,hyupper⟩
  exact hy hyE i

 theorem actual_chart_matrixFlux_representation_on_core {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (U : WkpSpaceOn n 1 2 Ω)
    (ξ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (Z : WkpSpaceOn n 1 2 (HalfSpace.upper n))
    (hZ : (wkpBaseCoordinateCLM Z : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)]
        fun y => ξ.toFun y*wkpBaseCoordinateCLM U ((A.chart a).symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hKt : K ⊆ (A.chart a).target)
    (hcore : ∀ y ∈ K,ξ.toFun =ᶠ[nhds y] 1)
    (C : Fin n → Fin n → DerivLp n ∞ (HalfSpace.upper n))
    (Q : Fin n → DerivLp n 2 (HalfSpace.upper n))
    (hC : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ (A.chart a).target →∀ i j,
      C i j y=physicalPiolaMatrix (A.chart a) B y i j)
    (hQ : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ K →∀ i,
      Q i y=(piolaTransform (A.chart a) (fun x => WithLp.toLp 2
        (fun j : Fin n => actualMatrixFlux B U j x)) y) i) :
    ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ K →∀ i : Fin n,
      Q i y=∑ j : Fin n,C i j y*wkpCoordinateCLM (singleDerivIndex n j) Z y := by
  have hgrad := actual_chartGradientMap_H1_component_ae_on_core A a ξ U Z hZ hcore
  filter_upwards [hC,hQ,hgrad,actual_matrixFlux_inverse_chart_ae A a B U,
    wkpGradientCLM_apply_ae Z] with y hc hq hg hflux hz hyK i
  have hyt : y ∈ (A.chart a).target := hKt hyK
  have htuple : WithLp.toLp 2 (fun r : Fin n => actualMatrixFlux B U r ((A.chart a).symm y))=
      WithLp.toLp 2 (fun r : Fin n => ∑ s : Fin n,B r s ((A.chart a).symm y)*
        (chartGradientMap (A.chart a) y (wkpGradientCLM Z y)) s) := by
    rw [hg hyt hyK]
    ext r
    exact hflux hyt r
  calc
    Q i y=(piolaTransform (A.chart a) (fun x => WithLp.toLp 2
        (fun j : Fin n => actualMatrixFlux B U j x)) y) i := hq hyK i
    _ = |(fderiv ℝ (fun z => (A.chart a).symm z) y).det| *
        (fderiv ℝ (fun x => A.chart a x) ((A.chart a).symm y)
          (WithLp.toLp 2 (fun r : Fin n => ∑ s : Fin n,B r s ((A.chart a).symm y)*
            (chartGradientMap (A.chart a) y (wkpGradientCLM Z y)) s))) i := by
      change |(fderiv ℝ (fun z => (A.chart a).symm z) y).det| *
        (fderiv ℝ (fun x => A.chart a x) ((A.chart a).symm y)
          (WithLp.toLp 2 (fun r : Fin n => actualMatrixFlux B U r ((A.chart a).symm y)))) i=_
      rw [htuple]
    _ = ∑ j : Fin n,physicalPiolaMatrix (A.chart a) B y i j*(wkpGradientCLM Z y) j :=
      (physicalPiolaMatrix_mul_vector (A.chart a) B y (wkpGradientCLM Z y) i).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hc hyt i j,hz j]
      rfl

end WeightedCalderon.CriticalRegularity
