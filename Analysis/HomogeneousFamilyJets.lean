module

public import LinearizedInteriorJets
public import HomogeneousEvaluationSource

/-! Actual smooth representatives and relative-L2 bounded jet readouts
for a homogeneous tensor family. Jet readouts extend canonically to the
closure of the family's actual local L2 image. No assertion that this
closure already consists of smooth functions is assumed or needed.
The literal compact-test PDE is the only equation hypothesis; genuine
elliptic regularity and all-order interior estimates supply the readings
and their bounds. This includes dimension two.
The representative/jet linearity follows the attributed OpenAICalderon
HarmonicJetEvaluation proof (Cârstea/Oksanen, BSD-3-Clause, commit
606ebcb3305a1780744151f8455e6ab81243e8fc). New tensor/dense-image bridge:
Codex AI. -/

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

include hV hp hc hC hδ hN hγ ha hlo hhi halo hahi hE

 theorem exists_homogeneous_family_representative (z : X) :
    ∃ f : Space n → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f V ∧
      f =ᵐ[SobolevSpace.domainMeasure n V] (wkpBaseCoordinateCLM (E z) : Space n → ℝ) := by
  apply exists_smooth_representative_of_tested_tensor V hV p c C δ N hp hc hC hδ hN
    γ a hγ ha hlo hhi halo hahi 0 (fun _ => 0) contDiffOn_const
    (Lp.coeFn_zero ℝ 2 (SobolevSpace.domainMeasure n V)) (E z)
  intro φ
  rw [hE z φ]
  symm
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero ℝ 2 (SobolevSpace.domainMeasure n V)] with y hy
  simp only [hy,Pi.zero_apply,zero_mul]

 def familyRepresentative (z : X) : Space n → ℝ :=
  (exists_homogeneous_family_representative V hV p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi E hE z).choose

local notation "f" => familyRepresentative V hV p c C δ N hp hc hC hδ hN γ a
  hγ ha hlo hhi halo hahi E hE

 theorem familyRepresentative_spec (z : X) :
    ContDiffOn ℝ (⊤ : ℕ∞) (f z) V ∧
      f z =ᵐ[SobolevSpace.domainMeasure n V] (wkpBaseCoordinateCLM (E z) : Space n → ℝ) :=
  (exists_homogeneous_family_representative V hV p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi E hE z).choose_spec

local notation "hs" => familyRepresentative_spec V hV p c C δ N hp hc hC hδ hN γ a
  hγ ha hlo hhi halo hahi E hE

 theorem familyRepresentative_add (u v : X) : EqOn (f (u+v)) (f u + f v) V := by
  have hadd : wkpBaseCoordinateCLM (E (u+v)) =
      wkpBaseCoordinateCLM (E u)+wkpBaseCoordinateCLM (E v) := by rw [map_add,map_add]
  have heq : f (u+v) =ᵐ[SobolevSpace.domainMeasure n V] f u+f v := by
    have hh := (hs (u+v)).2
    rw [hadd] at hh
    exact hh.trans ((Lp.coeFn_add _ _).trans ((hs u).2.symm.add (hs v).2.symm))
  exact Measure.eqOn_open_of_ae_eq heq hV (hs (u+v)).1.continuousOn
    ((hs u).1.continuousOn.add (hs v).1.continuousOn)

 theorem familyRepresentative_smul (b : ℝ) (u : X) : EqOn (f (b • u)) (b • f u) V := by
  have hsmul : wkpBaseCoordinateCLM (E (b • u)) = b • wkpBaseCoordinateCLM (E u) :=
    by rw [map_smul,map_smul]
  have heq : f (b • u) =ᵐ[SobolevSpace.domainMeasure n V] b • f u := by
    have hh := (hs (b • u)).2
    rw [hsmul] at hh
    exact hh.trans ((Lp.coeFn_smul b _).trans ((hs u).2.symm.const_smul b))
  exact Measure.eqOn_open_of_ae_eq heq hV (hs (b • u)).1.continuousOn
    ((hs u).1.continuousOn.const_smul b)

local notation "B" k => ContinuousMultilinearMap ℝ (fun _ : Fin k => Space n) ℝ
local notation "L" => (wkpBaseCoordinateCLM.comp E : X →L[ℝ] DerivLp n 2 V)
local notation "H" => (readoutRangeClosure L).toSubmodule

 theorem familyRepresentative_contDiffAt (z : X) (k : ℕ) {x : Space n} (hx : x ∈ V) :
    ContDiffAt ℝ k (f z) x := ((hs z).1.contDiffAt (hV.mem_nhds hx)).of_le (by simp)

 def familyJetLinear (k : ℕ) (x : Space n) (hx : x ∈ V) : X →ₗ[ℝ] B k :=
  { toFun := fun z => iteratedFDeriv ℝ k (f z) x
    map_add' := fun u v => by
      have he : f (u+v) =ᶠ[𝓝 x] f u+f v := eventually_of_mem (hV.mem_nhds hx)
        (familyRepresentative_add V hV p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi E hE u v)
      rw [(he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
      exact iteratedFDeriv_add_apply
        (familyRepresentative_contDiffAt V hV p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi E hE u k hx)
        (familyRepresentative_contDiffAt V hV p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi E hE v k hx)
    map_smul' := fun b u => by
      have he : f (b • u) =ᶠ[𝓝 x] b • f u := eventually_of_mem (hV.mem_nhds hx)
        (familyRepresentative_smul V hV p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi E hE b u)
      rw [(he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
      exact iteratedFDeriv_const_smul_apply
        (familyRepresentative_contDiffAt V hV p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi E hE u k hx) }

 theorem exists_family_jet_bound (K : Set (Space n)) (hK : IsCompact K) (hKV : K ⊆ V) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : X, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ k (f z) x‖ ≤ A * ‖L z‖ := by
  obtain ⟨A,hA,hbound⟩ := exists_linearized_interior_jet_bound V hV p hp γ a hγ ha
    (fun x hx => lt_of_lt_of_le hc (hlo x hx))
    (fun x hx => norm_pos_iff.mp (lt_of_lt_of_le hδ (halo x hx))) K hK hKV k
  exact ⟨A,hA,fun z x hx => hbound (E z) (f z) (hs z).1 (hs z).2.symm (hE z) x hx⟩

 def familyClosureJets (k : ℕ) (x : Space n) : H →L[ℝ] B k := by
  classical
  exact if hx : x ∈ V then
    (familyJetLinear V hV p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi E hE k x hx).extendOfNorm
      (readoutDenseMap L).toLinearMap
  else 0

 theorem familyClosureJets_apply (k : ℕ) (x : Space n) (hx : x ∈ V) (z : X) :
    familyClosureJets V hV p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi E hE k x
      (readoutDenseMap L z) = iteratedFDeriv ℝ k (f z) x := by
  rw [familyClosureJets,dite_eq_left hx]
  obtain ⟨A,_hA,hbound⟩ := exists_family_jet_bound V hV p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi E hE {x} isCompact_singleton (singleton_subset_iff.mpr hx) k
  exact LinearMap.extendOfNorm_eq (readoutDenseMap_denseRange L)
    ⟨A,fun z => hbound z x (mem_singleton x)⟩ z

 theorem exists_familyClosureJets_bound (K : Set (Space n)) (hK : IsCompact K)
    (hKV : K ⊆ V) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ K,
      ‖familyClosureJets V hV p c C δ N hp hc hC hδ hN γ a
        hγ ha hlo hhi halo hahi E hE k x‖ ≤ A := by
  obtain ⟨A,hA,hbound⟩ := exists_family_jet_bound V hV p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi E hE K hK hKV k
  refine ⟨A,hA,fun x hx => ?_⟩
  rw [familyClosureJets,dite_eq_left (hKV hx)]
  exact LinearMap.opNorm_extendOfNorm_le (readoutDenseMap_denseRange L) hA
    (fun z => hbound z x hx)

end WeightedCalderon.LinearizedLocal

end
