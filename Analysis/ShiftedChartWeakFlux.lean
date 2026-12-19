module

public import ShiftedChartFlux
public import PDE.Elliptic.Regularity.Quasilinear.Boundary.Chart.FluxIdentity
public import PDE.Elliptic.Regularity.Quasilinear.Boundary.Chart.Integrability

/-! True shifted chart flux equals the actual physical Piola flux.
A common AE weak-gradient chain rule is first proved independently of any
nonlinear flux. Only then is the genuinely point-dependent translated
flux applied. Thus no uncountable intersection of AE exceptional sets is
used. Continuous actual coefficients and zero growth construct the actual
Lp chart flux even on an infinite-measure halfspace.
Adapted from PDEAtlas Team Apache-2.0 Chart.Gradient/FluxIdentity/Integrability,
immutable commit 5667695a5658fd715b2b0066e961f33fe056b258. New proof: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.Extension

open MeasureTheory Set TopologicalSpace Filter
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GraphSpace.BoundaryRegularity
open SobolevSpace.WeakChangeOfVariables
open PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

theorem continuous_extendedShiftedChartFlux
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hSymm : ContDiff ℝ 2 (fun y => E.symm y))
    (J g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hJ : Continuous J) (hg : ContDiff ℝ 1 g)
    (κ σ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤) (β : ℝ) :
    Continuous (Function.uncurry (extendedShiftedChartFlux E J g κ σ β)) := by
  have hT := (contDiff_cutoffChartGradientMap E hE (hSymm.of_le (by norm_num)) σ).continuous
  have hD : Continuous (cutoffChartJacobian E σ) := by
    have hd : ContDiff ℝ 1 (fun y => (fderiv ℝ (fun z => E.symm z) y).det) := contDiff_det_fderiv _ hSymm
    exact (σ.contDiff.continuous.mul hd.continuous).abs
  have hG := (cutoffChartDatum_contDiff E (hSymm.of_le (by norm_num)) σ g hg).continuous
  have hκ := κ.contDiff.continuous
  change Continuous (fun yz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
    κ.toFun yz.1 • (cutoffChartJacobian E σ yz.1 •
      (cutoffChartGradientMap E σ yz.1).adjoint
        (J (cutoffChartGradientMap E σ yz.1 yz.2+cutoffChartDatum E σ g yz.1)-J (cutoffChartDatum E σ g yz.1)))+
      (1-κ.toFun yz.1) • (β • yz.2))
  exact ((hκ.comp continuous_fst).smul ((hD.comp continuous_fst).smul
    ((ContinuousLinearMap.adjoint.continuous.comp (hT.comp continuous_fst)).clm_apply
      ((hJ.comp (((hT.comp continuous_fst).clm_apply continuous_snd).add (hG.comp continuous_fst))).sub
        (hJ.comp (hG.comp continuous_fst)))))).add
    ((continuous_const.sub (hκ.comp continuous_fst)).smul (continuous_snd.const_smul β))

theorem memLp_extendedShiftedChartFlux {p : ℝ≥0∞} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hSymm : ContDiff ℝ 2 (fun y => E.symm y))
    (J g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hJ : Continuous J) (hg : ContDiff ℝ 1 g)
    (κ σ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤) (β D : ℝ)
    (hstate : ∀ y z w,‖extendedShiftedChartFlux E J g κ σ β y w-extendedShiftedChartFlux E J g κ σ β y z‖≤D*‖w-z‖)
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hv : MemLp v p μ) :
    MemLp (fun y => extendedShiftedChartFlux E J g κ σ β y (v y)) p μ := by
  apply hv.comp_of_norm_le (C := D) (a := fun _ => 0)
    (continuous_extendedShiftedChartFlux E hE hSymm J g hJ hg κ σ β).measurable
      (MemLp.zero : MemLp (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) p μ)
  filter_upwards with y
  intro z
  simpa only [extendedShiftedChartFlux_zero E J g κ σ β y,sub_zero,zero_add] using hstate y 0 z

theorem chartGradientMap_localizedPullback_ae_on_core [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hSymm : ContDiff ℝ 1 (fun y => E.symm y))
    (hTarget : Bornology.IsBounded E.target)
    (hflat : ∀ x ∈ E.source,x ∈ Ω ↔ E x ∈ HalfSpace.upper n)
    (κ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hκ : tsupport κ.toFun ⊆ E.target) (u : H10SpaceOn n Ω)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hcore : ∀ y ∈ K,κ.toFun =ᶠ[nhds y] 1) :
    ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ K →
      chartGradientMap E y (Lp.euclideanTuple (fun i => derivCoordCLM i
        (localizedHalfSpacePullbackCLM hΩ hE hSymm hTarget hflat κ hκ u)) y)=
          WithLp.toLp 2 (fun j => derivCoordCLM j u (E.symm y)) := by
  let U := localizedHalfSpacePullbackCLM hΩ hE hSymm hTarget hflat κ hκ u
  have hderiv := ae_all_iff.mpr fun i => localizedHalfSpacePullbackCLM_derivative_ae_on_core
    hΩ hE hSymm hTarget hflat κ hκ u i hcore
  filter_upwards [hderiv,Lp.euclideanTuple_apply_ae (fun i => derivCoordCLM i U)] with y hy ht hyK
  have hyt : y ∈ E.target := hκ (subset_tsupport κ.toFun (by
    change κ.toFun y ≠ 0
    rw [(hcore y hyK).eq_of_nhds];norm_num))
  apply chartGradientMap_of_inverse_chainRule E hE hSymm hyt
  intro k
  rw [ht]
  exact hy k hyK

theorem extendedShiftedChartFlux_localizedPullback_ae_on_core [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin hΩ.N)
    (J g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (κ σ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hκ : tsupport κ.toFun ⊆ (hΩ.chart a).target)
    (hσ : ∀ y ∈ tsupport κ.toFun,σ.toFun y=1) (β : ℝ)
    (u : H10SpaceOn n Ω) (q : Fin n → DerivLp n 2 Ω)
    (hq : ∀ᵐ x ∂domainMeasure n Ω,
      J (WithLp.toLp 2 (fun i => derivCoordCLM i u x)+g x)-J (g x)=
        WithLp.toLp 2 (fun i => q i x))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hcore : ∀ y ∈ K,κ.toFun =ᶠ[nhds y] 1) :
    ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ K →
      extendedShiftedChartFlux (hΩ.chart a) J g κ σ β y
        (Lp.euclideanTuple (fun i => derivCoordCLM i
          (localizedHalfSpacePullbackCLM hΩ.isOpen.measurableSet
            (hΩ.chart_contDiff a) (hΩ.chart_symm_contDiff a)
            (hΩ.chart_target_bounded a) (hΩ.chart_mem_iff_upper a) κ hκ u)) y)=
              piolaTransform (hΩ.chart a) (fun x => WithLp.toLp 2 (fun i => q i x)) y := by
  let E := SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a
  have hsource : E.source ⊆ Ω := fun _ hx => hx.2
  have hlocal : ∀ᵐ y ∂domainMeasure n E.target,
      J (WithLp.toLp 2 (fun i => derivCoordCLM i u (E.symm y))+g (E.symm y))-J (g (E.symm y))=
        WithLp.toLp 2 (fun i => q i (E.symm y)) :=
    (quasiMeasurePreserving_partialHomeomorph (E := E.symm)
      (hΩ.chart_symm_contDiff a) (hΩ.chart_contDiff a)).ae_eq_comp
        (ae_restrict_of_ae_restrict_of_subset hsource hq)
  have hlocalImp := (ae_restrict_iff' E.open_target.measurableSet).mp hlocal
  have hgradient := chartGradientMap_localizedPullback_ae_on_core hΩ.isOpen.measurableSet
    (hΩ.chart a) (hΩ.chart_contDiff a) (hΩ.chart_symm_contDiff a)
      (hΩ.chart_target_bounded a) (hΩ.chart_mem_iff_upper a) κ hκ u hcore
  filter_upwards [hgradient,ae_restrict_of_ae hlocalImp,
    ae_restrict_mem (HalfSpace.isOpen_upper n).measurableSet] with y hg hq hy hyK
  have hκy : κ.toFun y=1 := (hcore y hyK).eq_of_nhds
  have hyκ : y ∈ tsupport κ.toFun := subset_tsupport κ.toFun (by change κ.toFun y ≠ 0; rw [hκy];norm_num)
  have hyE : y ∈ E.target := by
    rw [SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ_target_eq_target_inter_upper]
    exact ⟨hκ hyκ,hy⟩
  rw [extendedShiftedChartFlux_eq_on_core _ J g κ σ β hκy (hσ y hyκ)]
  simp only [chartFlux,pullbackFlux,chartGradientMap,ContinuousLinearMap.adjoint_adjoint,inverseChartJacobianWeight]
  have hgy := hg hyK
  simp only [chartGradientMap] at hgy
  rw [hgy]
  exact congrArg (fun z => |(fderiv ℝ (fun w => (hΩ.chart a).symm w) y).det| •
    fderiv ℝ (fun w => hΩ.chart a w) ((hΩ.chart a).symm y) z) (hq hyE)


end WeightedCalderon.Extension
