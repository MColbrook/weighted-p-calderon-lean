module

public import UniformLocalSource
public import SupportedL2SourceSpace
public import PDE.Elliptic.Regularity.Interior.DivergenceForm.HigherOrder
public import PDE.Analysis.Normed.Operator.InjectiveLift
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
public import PDE.Spaces.Sobolev.GraphSpace.Topology.Completeness

/-! The ACTUAL generic matrix Dirichlet inverse has every Sobolev order away
from its compact source. Rough L2 sources are allowed. The true source support
makes the equation homogeneous on the stated separated open set; real interior
elliptic regularity proves membership, and the injective Banach lift derives a
bounded source-to-Sobolev map, with one constant before all sources.
AI-author Codex AI. Reuses the actual matrix source operator
by Codex AI and pinned PDEAtlas interior regularity/closed graph
(5667695a5658fd715b2b0066e961f33fe056b258, Apache-2.0). No desired regularity,
Green kernel, source representative or operator estimate certificate is input. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff
open SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 theorem matrixDirichletSource_interiorWeak
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α) (F : DerivLp n 2 (Ω : Set E)) :
    IsInteriorWeakDivergenceSolution A F
      ((matrixDirichletSource hn hΩb A hA F).val) := by
  refine ⟨Ω.isOpen,?_⟩
  intro W
  change interiorVariableCoeffForm (multiplicationCoefficientOperator A)
    (h10SubtypeL (matrixDirichletSource hn hΩb A hA F)) W = loadFunctional F W
  rw [interiorVariableCoeffForm_h10SubtypeL]
  exact matrixDirichletSource_weak hn hΩb A hA F W

 theorem matrixSource_restrict_zero
    (Ω : Opens E) (K : Compacts E) (U : Set E) (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set E)) (hKU : Disjoint (K : Set E) U)
    (F : SourceBanach.supportedL2Subspace
      (SobolevSpace.domainMeasure n (Ω : Set E)) (K : Set E)) :
    restrictDerivLp hUΩ (F : DerivLp n 2 (Ω : Set E)) = 0 := by
  apply Lp.ext
  have hs := SourceBanach.supportedL2Subspace_support
    (SobolevSpace.domainMeasure n (Ω : Set E)) K.isCompact.measurableSet F
  filter_upwards [restrictDerivLp_apply_ae hUΩ F.val,
    ae_mono (domainMeasure_le hUΩ) hs,
    ae_restrict_mem hU.measurableSet,
    Lp.coeFn_zero ℝ 2 (SobolevSpace.domainMeasure n U)] with x hx hs hxU hz
  rw [hx,hs (fun hxK => Set.disjoint_left.mp hKU hxK hxU)]
  exact hz.symm

private theorem zeroCoefficient_smul (V : Set E) (v : DerivLp n 2 V) :
    (0 : DerivLp n ∞ V) • v = 0 := by
  apply Lp.ext
  have hp := mulLpLeft_apply_ae (p := 2) (0 : DerivLp n ∞ V) v
  simp only [mulLpLeft_apply] at hp
  filter_upwards [hp,Lp.coeFn_zero ℝ ∞ (SobolevSpace.domainMeasure n V),
    Lp.coeFn_zero ℝ 2 (SobolevSpace.domainMeasure n V)] with x hx h0 hz
  simpa only [h0,hz,Pi.zero_apply,zero_mul] using hx

 theorem matrixSource_exists_awaySource_sobolev_operator
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (Ω : Set E))
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (K : Compacts E) (U V : Set E) (hU : IsOpen U) (hV : IsOpen V)
    (hUΩ : U ⊆ (Ω : Set E)) (hKU : Disjoint (K : Set E) U)
    (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U) (q : ℕ) :
    ∃ L : SourceBanach.supportedL2Subspace
        (SobolevSpace.domainMeasure n (Ω : Set E)) (K : Set E) →L[ℝ]
          WkpSpaceOn n (q+2) 2 V,
      (∀ F, wkpBaseCoordinateCLM (L F) =
        restrictDerivLp (subset_closure.trans hVU)
          (wkpBaseCoordinateCLM
            (restrictCLM hU.measurableSet hUΩ
              ((matrixDirichletSource hn hΩb A hA F.val).val)))) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ F, ‖L F‖ ≤ B * ‖F‖ := by
  let S := matrixDirichletSource hn hΩb A hA
  let TU := (restrictCLM (k := 1) (p := 2) hU.measurableSet hUΩ).comp
    (h10SubtypeL.comp (S.comp
      (SourceBanach.supportedL2Subspace
        (SobolevSpace.domainMeasure n (Ω : Set E)) (K : Set E)).subtypeL))
  let B0 := (restrictDerivLp (p := 2) (subset_closure.trans hVU)).comp
    (wkpBaseCoordinateCLM.comp TU)
  have hgain (F : SourceBanach.supportedL2Subspace
      (SobolevSpace.domainMeasure n (Ω : Set E)) (K : Set E)) :
      ∃ W : WkpSpaceOn n (q+2) 2 V, wkpBaseCoordinateCLM W = B0 F := by
    have hp := (matrixDirichletSource_interiorWeak Ω hn hΩb A hA F.val).restrict hU hUΩ
    rw [matrixSource_restrict_zero Ω K U hU hUΩ hKU F] at hp
    have hfull : IsInteriorWeakFullDivergenceSolution
        (fun i j => restrictDerivLp hUΩ (A i j)) 0 0
        (wkpBaseCoordinateCLM (0 : WkpSpaceOn n q 2 U)) (TU F) := by
      rw [isInteriorWeakFullDivergenceSolution_iff]
      simpa only [interiorLowerOrderOperator_apply,map_zero,zero_smul,
        Finset.sum_const_zero,add_zero,sub_zero,Pi.zero_apply,zeroCoefficient_smul,TU,S,ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply,h10SubtypeL_apply] using hp
    exact exists_interior_higherOrder_of_contDiffOn q hU
      (fun i j => restrictDerivLp hUΩ (A i j)) 0 0 a 0 0
      (fun i j => ((ha i j).mono hUΩ).of_le (by simp))
      (fun i => contDiffOn_const) contDiffOn_const
      (fun i j => (restrictDerivLp_apply_ae hUΩ (A i j)).trans
        (ae_mono (domainMeasure_le hUΩ) (hArep i j)))
      (fun i => Lp.coeFn_zero ℝ ∞ (SobolevSpace.domainMeasure n U))
      (Lp.coeFn_zero ℝ ∞ (SobolevSpace.domainMeasure n U))
      (hA.restrict hUΩ) 0 (TU F) hfull hV hVc hVU
  obtain ⟨L,hL⟩ := ContinuousLinearMap.exists_lift_of_injective
    (wkpBaseCoordinateCLM (m := q+2) (p := 2) (Ω := V)) B0
    (wkpBaseCoordinateCLM_injective hV) hgain
  refine ⟨L,fun F => DFunLike.congr_fun hL F,‖L‖+1,by positivity,?_⟩
  intro F
  exact (L.le_opNorm F).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)) (norm_nonneg F))


end WeightedCalderon.DistributionRegularity
end
