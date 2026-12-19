module
public import NoncriticalDirichlet
public import OriginalSmoothBoundaryDatum
/-! Original smooth positive weights and equality of the ACTUAL nonlinear DN
maps construct a common genuine smooth datum, an everywhere noncritical
FIRST original weak background and a SECOND original weak solution.
The forward noncritical construction and original weak existence/trace/uniqueness
are proved parents, not supplied certificates. Reuses attributed source
Theorem 1.2, NoncriticalDirichlet, NonlinearDN and true smooth-datum trace range.
Codex AI. This is initialization; no inverse uniqueness is asserted here. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open Set MeasureTheory
open WeightedCalderon.Nonlinear
open scoped ContDiff ENNReal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local notation "X" => Space (m+1)

theorem exists_original_common_noncritical_cauchy_datum_of_nonlinearDN_eq
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1 < p)
    (γ1 γ2 : X → ℝ)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (hDN : nonlinearDN D hn hp γ1 hγ1 = nonlinearDN D hn hp γ2 hγ2) :
    ∃ (f0 u1 u2 : X → ℝ) (g2 : X → X) (W : TopologicalSpace.Opens X)
      (hf0 : ContDiff ℝ ∞ f0)
      (hweak1 : IsWeakSolution D.carrier p γ1 u1 (gradient u1))
      (hweak2 : IsWeakSolution D.carrier p γ2 u2 g2),
      HasCompactSupport f0 ∧ MemW1p D.carrier p f0 (gradient f0) ∧
      SameTrace D.carrier p u1 f0 (gradient u1) (gradient f0) ∧
      SameTrace D.carrier p u2 f0 g2 (gradient f0) ∧
      geometricTrace D hweak1.2.1 =
        boundaryValue D (originalSmoothBoundaryDatum D hp f0 hf0) ∧
      geometricTrace D hweak2.2.1 =
        boundaryValue D (originalSmoothBoundaryDatum D hp f0 hf0) ∧
      EqOn f0 u1 (closure (D.carrier : Set X)) ∧
      closure (D.carrier : Set X)⊆(W : Set X) ∧
      ContDiffOn ℝ ∞ u1 (W : Set X) ∧
      ContinuousOn (gradient u1) (closure (D.carrier : Set X)) ∧
      (∀ x∈closure (D.carrier : Set X),gradient u1 x≠0) ∧
      (∀ x∈W,0<‖gradient u1 x‖) ∧
      (∀ x∈W,(∑ i : Fin (m+1),PDE.partialDeriv i
        (fun y => γ1 y*‖gradient u1 y‖^(p-2)*gradient u1 y i) x)=0) ∧
      nonlinearDN D hn hp γ1 hγ1 (originalSmoothBoundaryDatum D hp f0 hf0) =
        nonlinearDN D hn hp γ2 hγ2 (originalSmoothBoundaryDatum D hp f0 hf0) ∧
      ∀ (v : X → ℝ) (g : X → X),
        IsWeakSolution D.carrier p γ1 v g →
        SameTrace D.carrier p v f0 g (gradient f0) →
        u1=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]v ∧
          gradient u1=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]g := by
  obtain ⟨f0,u1,W,hf0,hf0c,hfMem,hweak1,htrace1,hEq,hClosureW,
      hu1,hNon,hStrong,hUnique⟩ :=
    exists_smooth_noncritical_Dirichlet_datum D hn p hp γ1 hγ1
  obtain ⟨u2,g2,hweak2,hNative2,_hEvaluate2⟩ :=
    nonlinearDN_spec D hn hp γ2 hγ2 (originalSmoothBoundaryDatum D hp f0 hf0)
  have hNative1 := original_sameTrace_geometricTrace_smoothDatum
    D hp f0 hf0 u1 (gradient u1) hweak1.2.1 htrace1
  have htrace2 : SameTrace D.carrier p u2 f0 g2 (gradient f0) :=
    (geometricTrace_eq_iff_sameTrace D hweak2.2.1
      (originalSmoothDatumMemW1p D f0 hf0)).mp
        (hNative2.trans (geometricTrace_originalSmoothBoundaryDatum D hp f0 hf0).symm)
  have hGradient : ContinuousOn (gradient u1) (closure (D.carrier : Set X)) :=
    (NonlinearRegularity.gradient_contDiffOn_infty
      (W : Set X) W.isOpen u1 hu1).continuousOn.mono hClosureW
  have hNonClosure : ∀ x∈closure (D.carrier : Set X),gradient u1 x≠0 :=
    fun x hx => norm_pos_iff.mp (hNon x (hClosureW hx))
  exact ⟨f0,u1,u2,g2,W,hf0,hweak1,hweak2,hf0c,hfMem,htrace1,htrace2,
    hNative1,hNative2,hEq,hClosureW,hu1,hGradient,hNonClosure,hNon,hStrong,
    congrFun hDN (originalSmoothBoundaryDatum D hp f0 hf0),hUnique⟩

end WeightedCalderon.WeakProblem
