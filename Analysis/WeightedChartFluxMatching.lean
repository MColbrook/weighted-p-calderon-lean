module

public import ChartFullGradientMatching
public import WeightedCappedFluxL2
public import CappedUnshiftedChartFlux

/-! Genuine ORIGINAL weighted nonlinear Piola flux matching.
The actual physical weighted capped L2 flux and its native zero-source
weak equation are CONSTRUCTED from the original H1 weighted equation.
For every actual H2 affine chart piece with its true lower-graph
identity, the previously proved FULL gradient matching and real inverse-
chart QMP give literal Piola agreement on one common AE core. All caps
and real p>1 are retained; no transformed flux, coefficient, weak PDE,
unknown gradient bound or boundary representative is supplied. The H2
piece/lower identity is an explicit intermediate quantified interface;
its source existence is separately constructed by the actual chart-H2
theorem. Reuse attributed native source/pullback/gradient, actual L2
coordinate and chart adjoint/Piola proofs. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables
open PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

theorem cappedUnshiftedChartFlux_of_gradient_match {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (p ε L : ℝ) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (y v g : EuclideanSpace ℝ (Fin n)) (hmatch : chartGradientMap E y v=g) :
    cappedUnshiftedChartFlux E p ε L b (y,v)=
      |(fderiv ℝ (fun z => E.symm z) y).det| •
        fderiv ℝ (fun z => E z) (E.symm y)
          (Real.exp (b (E.symm y)) • cappedRegularizedFlux p 1 ε L g) := by
  change Real.exp (b (E.symm y)) •
    (|(fderiv ℝ (fun z => E.symm z) y).det| • (chartGradientMap E y).adjoint
      (cappedRegularizedFlux p 1 ε L (chartGradientMap E y v+0)))=_
  rw [add_zero,hmatch]
  simp only [chartGradientMap,ContinuousLinearMap.adjoint_adjoint,map_smul,smul_smul]
  congr 1
  ring

theorem exists_actual_weighted_chart_full_flux_matching {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (hΩb : Bornology.IsBounded Ω)
    (a : Fin A.N) (hEi : ContDiff ℝ ∞ (fun y => (A.chart a).symm y))
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b f0 : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (hf0 : ContDiff ℝ ∞ f0)
    (U G : WkpSpaceOn n 1 2 Ω)
    (hG : (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω] f0)
    (htrace : U-G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω))
    (hweak : ∀ v : H10SpaceOn n Ω,
      (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x ∂domainMeasure n Ω)=0)
    (ξ η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hξtarget : tsupport ξ.toFun ⊆ (A.chart a).target)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hKt : K ⊆ (A.chart a).target)
    (hξcore : ∀ y ∈ K,ξ.toFun =ᶠ[nhds y] 1)
    (hηcore : ∀ y ∈ K,η.toFun =ᶠ[nhds y] 1) :
    ∃ q : Fin n → DerivLp n 2 Ω,
      (∀ᵐ x ∂domainMeasure n Ω,∀ i,
        q i x=(Real.exp (b x) • cappedRegularizedFlux p 1 ε L (wkpGradientCLM U x)) i) ∧
      (∀ v : H10SpaceOn n Ω,(∑ i,⟪q i,derivCoordCLM i v⟫_ℝ)=⟪(0 : DerivLp n 2 Ω),baseCoordCLM v⟫_ℝ) ∧
      ∀ W : WkpSpaceOn n 2 2 (HalfSpace.upper n),
        lowerOrderCLM (by omega : 1 ≤ 2) W=
          (localizedHalfSpacePullbackCLM A.isOpen.measurableSet
            (A.chart_contDiff a) (A.chart_symm_contDiff a) (A.chart_target_bounded a)
            (A.chart_mem_iff_upper a) ξ hξtarget (⟨U-G,htrace⟩ : H10SpaceOn n Ω) :
              WkpSpaceOn n 1 2 (HalfSpace.upper n)) →
        ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ K →
          cappedUnshiftedChartFlux (A.chart a) p ε L b
            (y,wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2)
              (W+nativeChartDatumH2 (A.chart a) hEi f0 hf0 η)) y)=
                piolaTransform (A.chart a) (fun x => WithLp.toLp 2 (fun i => q i x)) y := by
  obtain ⟨q,hq,hqweak⟩ := exists_actual_weighted_capped_zero_flux_equation
    p ε L hp hε hL b hb hbc U hweak
  refine ⟨q,hq,hqweak,?_⟩
  intro W hW
  have hfull := actual_chart_affine_H2_full_gradient_ae A hΩb a hEi f0 hf0 U G hG htrace
    ξ η hξtarget K hKt hξcore hηcore W hW
  have hqinv := actual_inverse_chart_source_predicate_ae A a _ hq
  filter_upwards [hfull,hqinv] with y hg hqy hy
  rw [cappedUnshiftedChartFlux_of_gradient_match _ p ε L b y _ _ (hg hy)]
  have hvec : WithLp.toLp 2 (fun i => q i ((A.chart a).symm y))=
      Real.exp (b ((A.chart a).symm y)) •
        cappedRegularizedFlux p 1 ε L (wkpGradientCLM U ((A.chart a).symm y)) :=
    PiLp.ext (fun i => hqy (hKt hy) i)
  simp only [piolaTransform,hvec]

end WeightedCalderon.CriticalRegularity
