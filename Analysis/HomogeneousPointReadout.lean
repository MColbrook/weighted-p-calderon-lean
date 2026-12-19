module

public import HomogeneousReadoutSmooth

/-! Strongly smooth actual source-to-point readout maps and their
canonical L2 evaluation sources. Actual representatives and integrable
pairings agree without an arbitrary representative convention. These
proved identities feed the jointly smooth two-window kernel construction.
New assembly: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.LinearizedLocal

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {n : ℕ} [NeZero n]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (V : Set (Space n)) (hV : IsOpen V)
    (p c C δ N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ V) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a V)
    (hlo : ∀ x ∈ V, c ≤ γ x) (hhi : ∀ x ∈ V, γ x ≤ C)
    (halo : ∀ x ∈ V, δ ≤ ‖a x‖) (hahi : ∀ x ∈ V, ‖a x‖ ≤ N)
    (E : X →L[ℝ] H¹(V))
    (hE : ∀ z : X, ∀ φ : TestFunctionOn n V,
      (∫ y, ⟪fluxDerivative p (γ y) (a y) (wkpGradientCLM (E z) y),
        gradient φ.1.toFun y⟫_ℝ ∂SobolevSpace.domainMeasure n V) = 0)

local notation "L" => (wkpBaseCoordinateCLM.comp E : X →L[ℝ] DerivLp n 2 V)
local notation "H" => (readoutRangeClosure L).toSubmodule
local notation "f" => familyRepresentative V hV p c C δ N hp hc hC hδ hN γ a
  hγ ha hlo hhi halo hahi E hE
local notation "hs" => familyRepresentative_spec V hV p c C δ N hp hc hC hδ hN γ a
  hγ ha hlo hhi halo hahi E hE
local notation "J" => familyClosureJets V hV p c C δ N hp hc hC hδ hN γ a
  hγ ha hlo hhi halo hahi E hE
local notation "B" k => ContinuousMultilinearMap ℝ (fun _ : Fin k => Space n) ℝ

 def familyPointReadout (x : Space n) : X →L[ℝ] ℝ :=
  (familyEvaluationReadout V hV p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi E hE x).comp (readoutDenseMap L)

 theorem contDiffOn_familyPointReadout :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (familyPointReadout V hV p c C δ N hp hc hC hδ hN γ a
        hγ ha hlo hhi halo hahi E hE) V :=
  (contDiffOn_familyEvaluationReadout V hV p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi E hE).clm_comp contDiffOn_const

 theorem familyPointReadout_pair (x : Space n) (hx : x ∈ V) (z : X) :
    familyPointReadout V hV p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi E hE x z = f z x := by
  change J 0 x (readoutDenseMap L z) 0 = f z x
  rw [familyClosureJets_apply V hV p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi E hE 0 x hx z,iteratedFDeriv_zero_apply]

 theorem familyPointReadout_representative (x : Space n) (hx : x ∈ V)
    (z : X) (g : Space n → ℝ) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g V)
    (hgrep : g =ᵐ[SobolevSpace.domainMeasure n V]
      (wkpBaseCoordinateCLM (E z) : Space n → ℝ)) :
    familyPointReadout V hV p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi E hE x z = g x :=
  (familyPointReadout_pair V hV p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi E hE x hx z).trans
      (Measure.eqOn_open_of_ae_eq ((hs z).2.trans hgrep.symm) hV
        (hs z).1.continuousOn hg.continuousOn hx)

 theorem familyPointReadout_ae (z : X) :
    (fun x => familyPointReadout V hV p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi E hE x z)
      =ᵐ[SobolevSpace.domainMeasure n V] (wkpBaseCoordinateCLM (E z) : Space n → ℝ) := by
  filter_upwards [ae_restrict_mem hV.measurableSet,(hs z).2] with x hx hrep
  rw [familyPointReadout_pair V hV p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi E hE x hx z]
  exact hrep

 theorem familyPointReadout_integral (x : Space n) (hx : x ∈ V) (z : X) :
    Integrable (fun y => familyEvaluationSource V hV p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi E hE x y * wkpBaseCoordinateCLM (E z) y)
      (SobolevSpace.domainMeasure n V) ∧
    (∫ y, familyEvaluationSource V hV p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi E hE x y * wkpBaseCoordinateCLM (E z) y
      ∂SobolevSpace.domainMeasure n V) =
        familyPointReadout V hV p c C δ N hp hc hC hδ hN γ a
          hγ ha hlo hhi halo hahi E hE x z := by
  have h := familyEvaluationSource_integral V hV p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi E hE x hx z (f z) (hs z).1 (hs z).2
  exact ⟨h.1,h.2.trans (familyPointReadout_pair V hV p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi E hE x hx z).symm⟩

end WeightedCalderon.LinearizedLocal
end
