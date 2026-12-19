module

public import HomogeneousFamilyJets
public import DenseFamilyJetSmoothness

/-! Strong L2-smooth local evaluation sources for the actual homogeneous
linearized-tensor family. The actual compact elliptic jet bounds, dense
image extension and operator Taylor theorem construct the smooth dual
readout. Hilbert Riesz and the genuine L2 image inclusion produce a
source varying C-infinity in the pole, including dimension two. Every
actual smooth representative has the stated integral readout; none is
assumed for arbitrary completion vectors.
Reuse: Mathlib calculus/Riesz and the separately attributed dense Taylor
proof. New tensor-family assembly: Codex AI. -/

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

 theorem contDiffOn_familyClosureJets (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (J k) V := by
  apply contDiffOn_denseFamilyJets V hV (readoutDenseMap L) (readoutDenseMap_denseRange L)
    f (fun z => (hs z).1) J
    (fun j x hx z => familyClosureJets_apply V hV p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi E hE j x hx z) ?_ k
  intro K hK hKV j
  obtain ⟨A,hA,hbound⟩ := exists_family_jet_bound V hV p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi E hE K hK hKV j
  exact ⟨A,hA,hbound⟩

 def familyEvaluationReadout (x : Space n) : H →L[ℝ] ℝ :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Space n) ℝ 0).comp (J 0 x)

 def familyEvaluationSource (x : Space n) : DerivLp n 2 V :=
  ((InnerProductSpace.toDual ℝ H).symm
    (familyEvaluationReadout V hV p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi E hE x)).val

 theorem contDiffOn_familyEvaluationReadout :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (familyEvaluationReadout V hV p c C δ N hp hc hC hδ hN γ a
        hγ ha hlo hhi halo hahi E hE) V := by
  exact (contDiffOn_const (c := ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin 0 => Space n) ℝ 0)).clm_comp
      (contDiffOn_familyClosureJets V hV p c C δ N hp hc hC hδ hN γ a
        hγ ha hlo hhi halo hahi E hE 0)

 theorem contDiffOn_familyEvaluationSource :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (familyEvaluationSource V hV p c C δ N hp hc hC hδ hN γ a
        hγ ha hlo hhi halo hahi E hE) V := by
  let R : (H →L[ℝ] ℝ) →L[ℝ] DerivLp n 2 V :=
    (readoutRangeClosure L).toSubmodule.subtypeL.comp (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap
  change ContDiffOn ℝ (⊤ : ℕ∞)
    (fun x => R (familyEvaluationReadout V hV p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi E hE x)) V
  exact R.contDiff.comp_contDiffOn
    (contDiffOn_familyEvaluationReadout V hV p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi E hE)

 theorem familyEvaluationSource_pair (x : Space n) (hx : x ∈ V) (z : X) :
    ⟪familyEvaluationSource V hV p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi E hE x,L z⟫_ℝ = f z x := by
  change ⟪(InnerProductSpace.toDual ℝ H).symm
      (familyEvaluationReadout V hV p c C δ N hp hc hC hδ hN γ a
        hγ ha hlo hhi halo hahi E hE x),readoutDenseMap L z⟫_ℝ = f z x
  rw [InnerProductSpace.toDual_symm_apply]
  change J 0 x (readoutDenseMap L z) 0 = f z x
  rw [familyClosureJets_apply V hV p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi E hE 0 x hx z,iteratedFDeriv_zero_apply]

 theorem familyEvaluationSource_integral (x : Space n) (hx : x ∈ V)
    (z : X) (g : Space n → ℝ) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g V)
    (hgrep : g =ᵐ[SobolevSpace.domainMeasure n V]
      (wkpBaseCoordinateCLM (E z) : Space n → ℝ)) :
    Integrable (fun y => familyEvaluationSource V hV p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi E hE x y * wkpBaseCoordinateCLM (E z) y)
      (SobolevSpace.domainMeasure n V) ∧
    (∫ y, familyEvaluationSource V hV p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi E hE x y * wkpBaseCoordinateCLM (E z) y
      ∂SobolevSpace.domainMeasure n V) = g x := by
  have hpoint : f z x = g x := Measure.eqOn_open_of_ae_eq
    ((hs z).2.trans hgrep.symm) hV (hs z).1.continuousOn hg.continuousOn hx
  have hpair := (familyEvaluationSource_pair V hV p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi E hE x hx z).trans hpoint
  let G := familyEvaluationSource V hV p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi E hE x
  refine ⟨((Lp.memLp G).integrable_mul (Lp.memLp (wkpBaseCoordinateCLM (E z)))),?_⟩
  rw [L2.inner_def] at hpair
  simpa only [Real.inner_apply,ContinuousLinearMap.comp_apply] using hpair

end WeightedCalderon.LinearizedLocal

end
