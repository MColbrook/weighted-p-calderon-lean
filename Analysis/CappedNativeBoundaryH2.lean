module

public import CappedFluxC11
public import CappedWeightedH2
public import NativeBoundaryH2

/-!
# Actual physical boundary H2 for the canonical weighted capped Dirichlet problem

The actual canonical capped constitutive law supplies every global
smoothness, Lipschitz, derivative-Lipschitz and positive monotonicity
premise.  Genuine unweighting supplies the scalar L2 load.  The true
nonconstant-datum chart theorem then constructs H2 of physical cutoff
pieces of the original H1 unknown.  An actual variational constructor
chooses one weak Dirichlet state before every chart/cutoff, and genuine
smooth-to-Sobolev construction removes the need to supply a datum graph.
All statements concern fixed positive epsilon and L, with no uniform
boundary estimate or original-limit boundary continuity assertion.

Author: Codex AI.  Reuse: proved actual shifted
physical H2 application by Codex AI; PDEAtlas
Team Apache-2.0 native weak/Sobolev/chart tools; previous genuine capped
variational and unweighting proofs and Mathlib calculus.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions
open TopologicalSpace

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

theorem exists_weighted_capped_physical_boundary_H2 {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (hΩb : Bornology.IsBounded Ω)
    (a : Fin hΩ.N) (hE : ContDiff ℝ 2 (fun x => hΩ.chart a x))
    (hSymm : ContDiff ℝ 2 (fun y => (hΩ.chart a).symm y))
    (ψ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hψ : tsupport ψ.toFun ⊆ (hΩ.chart a).source)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (f0 : EuclideanSpace ℝ (Fin n) → ℝ) (hf0 : ContDiff ℝ (⊤ : ℕ∞) f0)
    (G : WkpSpaceOn n 1 2 Ω)
    (hG : (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] f0)
    (U : WkpSpaceOn n 1 2 Ω)
    (htrace : U-G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω))
    (hweak : ∀ v : Wkp0SpaceOn n 1 2 Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v) (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x ∂domainMeasure n Ω)=0) :
    ∃ W : WkpSpaceOn n 2 2 Ω,
      (baseRepresentative W : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
        fun x => ψ.toFun x*wkpBaseCoordinateCLM U x := by
  obtain ⟨f,_,heq⟩ := exists_unweighted_capped_equation p ε L hp hε hL b hb hbc U hweak
  obtain ⟨D,hD⟩ := exists_lipschitz_fderiv_cappedRegularizedFlux
    (E := EuclideanSpace ℝ (Fin n)) p 1 ε L hε hL
  exact WeightedCalderon.Extension.exists_native_physical_boundary_H2_of_smooth_Dirichlet_data
    hΩ hΩb a hE hSymm ψ hψ (cappedRegularizedFlux p 1 ε L)
    ((cappedRegularizedFlux_contDiff p 1 ε L hε hL).of_le (by simp))
    (cappedUpperConstant p 1 ε L).toNNReal D
    (cappedRegularizedFlux_lipschitz p 1 ε L hp (by norm_num) hε hL) hD
    (cappedLowerConstant p 1 ε L) (cappedLowerConstant_pos p 1 ε L hp (by norm_num) hε hL)
    (cappedRegularizedFlux_strong_monotone p 1 ε L hp (by norm_num) hε hL)
    f0 hf0 G hG U htrace f heq

theorem exists_capped_Dirichlet_state_with_actual_boundary_H2 {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (hΩb : Bornology.IsBounded Ω)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (f0 : EuclideanSpace ℝ (Fin n) → ℝ) (hf0 : ContDiff ℝ (⊤ : ℕ∞) f0)
    (G : WkpSpaceOn n 1 2 Ω)
    (hG : (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] f0) :
    ∃ U : WkpSpaceOn n 1 2 Ω,
      U-G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω) ∧
      (∀ v : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v) (domainMeasure n Ω) ∧
          (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x ∂domainMeasure n Ω)=0) ∧
      ∀ (a : Fin hΩ.N), ContDiff ℝ 2 (fun x => hΩ.chart a x) →
        ContDiff ℝ 2 (fun y => (hΩ.chart a).symm y) →
        ∀ ψ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤,
          tsupport ψ.toFun ⊆ (hΩ.chart a).source →
          ∃ W : WkpSpaceOn n 2 2 Ω,
            (baseRepresentative W : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
              fun x => ψ.toFun x*wkpBaseCoordinateCLM U x := by
  obtain ⟨U,htrace,hweak,_⟩ := exists_capped_H1_Dirichlet_solution_with_local_H2
    (Fact.out : 0 < n) hΩ.isOpen hΩb p ε L hp hε hL b hb hbc G
  refine ⟨U,htrace,hweak,?_⟩
  intro a hE hSymm ψ hψ
  exact exists_weighted_capped_physical_boundary_H2 hΩ hΩb a hE hSymm ψ hψ
    p ε L hp hε hL b hb hbc f0 hf0 G hG U htrace hweak

theorem exists_actual_smooth_datum_capped_Dirichlet_boundary_H2 {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (hΩb : Bornology.IsBounded Ω)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (f0 : EuclideanSpace ℝ (Fin n) → ℝ) (hf0 : ContDiff ℝ (⊤ : ℕ∞) f0) :
    ∃ G U : WkpSpaceOn n 1 2 Ω,
      ((wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] f0) ∧
      U-G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω) ∧
      (∀ v : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v) (domainMeasure n Ω) ∧
          (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x ∂domainMeasure n Ω)=0) ∧
      ∀ (a : Fin hΩ.N), ContDiff ℝ 2 (fun x => hΩ.chart a x) →
        ContDiff ℝ 2 (fun y => (hΩ.chart a).symm y) →
        ∀ ψ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤,
          tsupport ψ.toFun ⊆ (hΩ.chart a).source →
          ∃ W : WkpSpaceOn n 2 2 Ω,
            (baseRepresentative W : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
              fun x => ψ.toFun x*wkpBaseCoordinateCLM U x := by
  obtain ⟨G,hG⟩ := isLocallyWkpOn_of_contDiffOn isOpen_univ
    ((hf0.of_le (by simp) : ContDiff ℝ (1 : ℕ) f0).contDiffOn)
    (2 : ENNReal) Ω hΩ.isOpen hΩb.isCompact_closure (subset_univ _)
  obtain ⟨U,htrace,hweak,hH2⟩ := exists_capped_Dirichlet_state_with_actual_boundary_H2
    hΩ hΩb p ε L hp hε hL b hb hbc f0 hf0 G hG
  exact ⟨G,U,hG,htrace,hweak,hH2⟩

end WeightedCalderon.CriticalRegularity
