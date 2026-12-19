module

public import NativeChartH2
public import CappedNativeBoundaryH2
public import LocalWeightApproximation

/-!
# Every actual original-weight capped state has a true shifted chart-H2 graph

For each fixed positive cap, all constitutive C1/Lipschitz/derivative-
Lipschitz/strong-monotonicity premises and the true unweighted L2 load are
derived.  The actual ANY-state chart theorem is then applied before any
physical transfer.  A genuine compact log extension transports the source
local positive weight for the already chosen state; no reselection of a
weak solution or supplied H2/trace/gradient-continuity certificate occurs.
Author: Codex AI.  Reuse: attributed actual capped
C11, unweighting, datum lifting and PDEAtlas native chart-H2 proofs.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

 theorem exists_weighted_capped_shifted_chart_H2 {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (hΩb : Bornology.IsBounded Ω)
    (a : Fin hΩ.N) (hE : ContDiff ℝ 2 (fun x => hΩ.chart a x))
    (hSymm : ContDiff ℝ 2 (fun y => (hΩ.chart a).symm y))
    (η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hη : tsupport η.toFun ⊆ (hΩ.chart a).target)
    (hηbound : ∀ y ∈ HalfSpace.upper n,|η.toFun y|≤1)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (f0 : EuclideanSpace ℝ (Fin n) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (G U : WkpSpaceOn n 1 2 Ω)
    (hG : (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[SobolevSpace.domainMeasure n Ω] f0)
    (htrace : U-G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω))
    (hweak : ∀ v : Wkp0SpaceOn n 1 2 Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v) (SobolevSpace.domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x ∂SobolevSpace.domainMeasure n Ω)=0) :
    ∃ W : WkpSpaceOn n 2 2 (HalfSpace.upper n),
      lowerOrderCLM (by omega : 1 ≤ 2) W ∈
        (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule ∧
      (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure n (HalfSpace.upper n)]
          (fun y => η.toFun y*(wkpBaseCoordinateCLM U ((hΩ.chart a).symm y)-f0 ((hΩ.chart a).symm y))) ∧
      ∀ k : Fin n,k ≠ PDE.Common.lastIndex (n := n) →
        partialDerivCLM k W ∈ (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule := by
  obtain ⟨f,_,heq⟩ := exists_unweighted_capped_equation p ε L hp hε hL b hb hbc U hweak
  obtain ⟨DJ,hDJ⟩ := exists_lipschitz_fderiv_cappedRegularizedFlux
    (E := EuclideanSpace ℝ (Fin n)) p 1 ε L hε hL
  exact WeightedCalderon.Extension.exists_native_chart_H2_of_smooth_Dirichlet_data
    hΩ hΩb a hE hSymm η hη hηbound (cappedRegularizedFlux p 1 ε L)
    ((cappedRegularizedFlux_contDiff p 1 ε L hε hL).of_le (by simp))
    (cappedUpperConstant p 1 ε L).toNNReal DJ
    (cappedRegularizedFlux_lipschitz p 1 ε L hp (by norm_num) hε hL) hDJ
    (cappedLowerConstant p 1 ε L) (cappedLowerConstant_pos p 1 ε L hp (by norm_num) hε hL)
    (cappedRegularizedFlux_strong_monotone p 1 ε L hp (by norm_num) hε hL)
    f0 hf0 G hG U htrace f heq

 theorem exists_actual_original_weight_capped_shifted_chart_H2 {n : ℕ} [Fact (0 < n)]
    (D : SmoothBoundedDomain n)
    (hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n (D.carrier : Set (Space n)))
    (a : Fin hΩ.N) (hE : ContDiff ℝ 2 (fun x => hΩ.chart a x))
    (hSymm : ContDiff ℝ 2 (fun y => (hΩ.chart a).symm y))
    (η : _root_.TestFunction (⊤ : Opens (Space n)) ℝ ⊤)
    (hη : tsupport η.toFun ⊆ (hΩ.chart a).target)
    (hηbound : ∀ y ∈ HalfSpace.upper n,|η.toFun y|≤1)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f0 : Space n → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (G U : WkpSpaceOn n 1 2 (D.carrier : Set (Space n)))
    (hG : (wkpBaseCoordinateCLM G : Space n → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (D.carrier : Set (Space n))] f0)
    (htrace : U-G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := (D.carrier : Set (Space n))))
    (hweak : ∀ v : Wkp0SpaceOn n 1 2 (D.carrier : Set (Space n)),
      Integrable (nativeCappedFluxPair p γ ε L U v) (SobolevSpace.domainMeasure n (D.carrier : Set (Space n))) ∧
        (∫ x,nativeCappedFluxPair p γ ε L U v x ∂SobolevSpace.domainMeasure n (D.carrier : Set (Space n)))=0) :
    ∃ W : WkpSpaceOn n 2 2 (HalfSpace.upper n),
      lowerOrderCLM (by omega : 1 ≤ 2) W ∈
        (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule ∧
      (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) : Space n → ℝ)
        =ᵐ[SobolevSpace.domainMeasure n (HalfSpace.upper n)]
          (fun y => η.toFun y*(wkpBaseCoordinateCLM U ((hΩ.chart a).symm y)-f0 ((hΩ.chart a).symm y))) ∧
      ∀ k : Fin n,k ≠ PDE.Common.lastIndex (n := n) →
        partialDerivCLM k W ∈ (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule := by
  obtain ⟨b,V,hb,hbc,hV,hclV,heq⟩ := Profile.exists_smoothPositiveWeight_compact_log_extension
    D.carrier γ hγ (closure (D.carrier : Set (Space n))) D.bounded.isCompact_closure (subset_refl _)
  apply exists_weighted_capped_shifted_chart_H2 hΩ D.bounded a hE hSymm η hη hηbound
    p ε L hp hε hL b hb hbc f0 hf0 G U hG htrace
  have hweight : (fun x => Real.exp (b x))
      =ᵐ[SobolevSpace.domainMeasure n (D.carrier : Set (Space n))] γ := by
    filter_upwards [ae_restrict_mem (μ := volume) D.carrier.isOpen.measurableSet] with x hx
    exact heq x (hclV (subset_closure hx))
  intro Z
  have hpairs : nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z
      =ᵐ[SobolevSpace.domainMeasure n (D.carrier : Set (Space n))] nativeCappedFluxPair p γ ε L U Z := by
    filter_upwards [hweight] with x hx
    simp only [nativeCappedFluxPair,hx]
  exact ⟨(hweak Z).1.congr hpairs.symm,(integral_congr_ae hpairs).trans (hweak Z).2⟩

end WeightedCalderon.CriticalRegularity
