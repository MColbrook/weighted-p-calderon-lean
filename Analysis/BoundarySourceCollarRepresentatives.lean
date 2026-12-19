module

public import BoundarySourceCollarSupercritical
public import MorreySourceEvaluation

/-! Actual bounded derivative source operators for the canonical weighted
inverse localized to a true smooth SPD collar. The supercritical Sobolev
operators are selected from proved existence, and genuine Morrey extension
and evaluation supply ONE global point cap before all source labels/points.
No point, jet, inverse or regularity estimate certificate is supplied.
The true original collar coefficient matching input remains explicit.
New assembly Codex AI; canonical inverse by
Codex AI and pinned Apache-2.0 PDEAtlas
Sobolev/Morrey/Holder operators are reused with attribution. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient
open SobolevSpace.GraphSpace

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (c C N : ℝ)
    (hp : 2 < p) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (hγlo : ∀ x ∈ D.carrier, c ≤ γ x) (hγhi : ∀ x ∈ D.carrier, γ x ≤ C)
    (hahi : ∀ x ∈ D.carrier, ‖a x‖ ≤ N)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (Γ : Set (Space (m+1))) (hΓ : Γ ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hΓne : ∀ b ∈ Γ, a b ≠ 0)

local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  C hp hC γ a hγm hγnonneg hγC ha
local notation "e" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha
local notation "Source" => Lp ℝ 2 (domainMeasure D.carrier)
local notation "Rstar" => boundaryJoinedRegular D.carrier a Γ

local notation "he" => testEmbedding_denseRange D C hp hC γ a hγm hγnonneg hγC ha
local notation "T" => actualBoundarySourceOperator D c C N hp hc hC hN γ a hγm ham
  hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne

local instance : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
local instance : Fact (1 ≤ ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))) := ⟨by
  apply ENNReal.one_le_ofReal.mpr
  exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩


theorem collarSource_dimension_lt_double (n : ℕ) (hn : 0 < n) :
    (n : ℝ) < ((2*n : ℕ) : ℝ) := by
  exact_mod_cast (show n < 2*n by omega)

theorem collarSource_double_holderConjugate (n : ℕ) (hn : 0 < n) :
    (((2*n : ℕ) : ℝ)).HolderConjugate
      (Real.conjExponent (((2*n : ℕ) : ℝ))) :=
  Real.HolderConjugate.conjExponent (by
    exact_mod_cast (show 1 < 2*n by omega))

variable
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (I : (WeightedCompletion.weightedGradientClosure
      (μ := (volume : Measure (Space (m+1))))
      (Ω := (D.carrier : Set (Space (m+1))))
      C hp hC γ a hγm hγnonneg hγC ha).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier,
      I (testEmbedding D C hp hC γ a hγm hγnonneg hγC ha φ) = testRestriction D V hV φ)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (hGmatch : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ V))
    (K : Set (Space (m+1))) (hK : IsCompact K)
    (hKR : K ⊆ boundaryJoinedRegular D.carrier a Γ) (hKV : Disjoint K V)
    (ρ : Friedrichs.NativeTest (m+1)) (hρ : tsupport ρ.toFun ⊆ V)

local instance collarMorreyAtlas :
    SobolevSpace.Boundary.C1ExtensionAtlas (m+1)
      (D.carrier : Set (Space (m+1))) := D.geometricAtlas

local notation "σ" => (((2*(m+1) : ℕ) : ℝ))
local notation "hmor" => collarSource_dimension_lt_double (m+1) (Nat.succ_pos m)
local notation "hconj" => collarSource_double_holderConjugate (m+1) (Nat.succ_pos m)

def actualCollarSourceSupercriticalMap (k : ℕ) :
    SourceBanach.supportedL2Subspace (domainMeasure D.carrier) K →L[ℝ]
      W^{k+1,ENNReal.ofReal σ}((D.carrier : Set (Space (m+1)))) :=
  (actualBoundarySource_exists_collar_supercritical_operator
    D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
    V hV I hi G hG hGmatch K hK hKR hKV k ρ hρ).choose

local notation "Lk" => actualCollarSourceSupercriticalMap
  D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
  V hV I hi G hG hGmatch K hK hKR hKV ρ hρ

theorem actualCollarSourceSupercriticalMap_base (k : ℕ)
    (F : SourceBanach.supportedL2Subspace (domainMeasure D.carrier) K) :
    baseRepresentative (Lk k F)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        (baseCoordCLM
          (cutoffReadoutH10 D V hV ρ hρ e he I hi
            (T K hK hKR (F : Source))) : Space (m+1) → ℝ) :=
  (actualBoundarySource_exists_collar_supercritical_operator
    D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
    V hV I hi G hG hGmatch K hK hKR hKV k ρ hρ).choose_spec.1 F

def actualCollarSourceDerivativeOperator (α : List (Fin (m+1))) :
    SourceBanach.supportedL2Subspace (domainMeasure D.carrier) K →L[ℝ]
      HolderSpace.C0GammaOn (Space (m+1))
        (SobolevSpace.finiteMorreyHolderExponent (m+1) σ (Nat.succ_pos m) hmor) :=
  SobolevLift.morreySourceDerivativeOperator hmor hconj α (le_refl _) (Lk α.length)

local notation "JetOp" => actualCollarSourceDerivativeOperator
  D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
  V hV I hi G hG hGmatch K hK hKR hKV ρ hρ

theorem actualCollarSourceDerivativeOperator_apply
    (α : List (Fin (m+1)))
    (F : SourceBanach.supportedL2Subspace (domainMeasure D.carrier) K)
    (x : Space (m+1)) :
    JetOp α F x =
      finiteMorreyDerivativeRepresentativeOn hmor hconj α (le_refl _)
        (Lk α.length F) x :=
  rfl

theorem actualCollarSourceDerivativeOperator_continuous
    (α : List (Fin (m+1)))
    (F : SourceBanach.supportedL2Subspace (domainMeasure D.carrier) K) :
    Continuous (JetOp α F) :=
  (JetOp α F).continuous

theorem actualCollarSourceDerivative_norm
    (α : List (Fin (m+1)))
    (F : SourceBanach.supportedL2Subspace (domainMeasure D.carrier) K)
    (x : Space (m+1)) :
    ‖JetOp α F x‖ ≤ ‖JetOp α‖ * ‖F‖ :=
  ((JetOp α F).norm_apply_le x).trans ((JetOp α).le_opNorm F)

def actualCollarSourceDerivativeEvaluation
    (α : List (Fin (m+1))) (x : Space (m+1)) :
    SourceBanach.supportedL2Subspace (domainMeasure D.carrier) K →L[ℝ] ℝ :=
  (HolderSpace.C0GammaOn.evalCLM x).comp (JetOp α)

local notation "JetEval" => actualCollarSourceDerivativeEvaluation
  D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
  V hV I hi G hG hGmatch K hK hKR hKV ρ hρ

theorem actualCollarSourceDerivativeEvaluation_spec
    (α : List (Fin (m+1))) (x : Space (m+1)) :
    (∀ F, JetEval α x F = JetOp α F x) ∧
      ‖JetEval α x‖ ≤ ‖JetOp α‖ := by
  refine ⟨fun _ => rfl,?_⟩
  exact SobolevLift.morreySourceDerivativeEvaluation_opNorm_le
    hmor hconj α (le_refl _) (Lk α.length) x

theorem actualCollarSourceDerivativeOperator_nil_ae
    (F : SourceBanach.supportedL2Subspace (domainMeasure D.carrier) K) :
    (fun x => JetOp [] F x)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        (baseCoordCLM
          (cutoffReadoutH10 D V hV ρ hρ e he I hi
            (T K hK hKR (F : Source))) : Space (m+1) → ℝ) := by
  exact (SobolevLift.morreySourceBase_ae hmor hconj (by norm_num) (Lk 0) F).trans
    (actualCollarSourceSupercriticalMap_base
      D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
      V hV I hi G hG hGmatch K hK hKR hKV ρ hρ 0 F)

end WeightedCalderon.SuperquadraticSource
end
