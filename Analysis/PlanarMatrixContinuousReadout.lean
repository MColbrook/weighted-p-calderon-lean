module
public import MatrixSourceSobolevLift
public import PDE.Analysis.MeasureTheory.Lp.ContinuousExtension
public import PDE.Spaces.Sobolev.GraphSpace.Operators.ZeroOrder
public import PDE.Spaces.Sobolev.Inequalities.Morrey.HigherOrder.Interior
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Tactic

/-! A genuine bounded L2-source to bounded-continuous interior reading of the
unshifted matrix Dirichlet solve in dimension two. The actual source PDE gives
H2 membership; true Morrey representatives give bounded continuous readings
on a smaller relatively compact open set. L2-base injectivity and the Banach
closed graph theorem derive ONE source operator and norm cap. No source
smoothness, desired representative, uniform estimate, Green kernel or inverse
certificate is input. Reuse: PDEAtlas Apache-2.0 native elliptic/Morrey/Lp and
closed-graph proofs; actual matrix source by Codex AI and earlier
Sobolev source lift by Codex AI. New AI assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource
open scoped ENNReal Sobolev ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def continuousSubtypeL2CLM (V : Set E) (hV : IsOpen V)
    [IsFiniteMeasure (volume.restrict V)] :
    (V →ᵇ ℝ) →L[ℝ] DerivLp n 2 V :=
  (BoundedContinuousFunction.subtypeRestrictedLpLinear
    (p := 2) (μ := volume) hV.measurableSet).mkContinuous
      ((measureUnivNNReal (volume.restrict V) : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹)
      (BoundedContinuousFunction.norm_subtypeRestrictedLp_le hV.measurableSet)

theorem continuousSubtypeL2CLM_ae (V : Set E) (hV : IsOpen V)
    [IsFiniteMeasure (volume.restrict V)] (f : V →ᵇ ℝ) :
    (continuousSubtypeL2CLM V hV f : E → ℝ) =ᵐ[volume.restrict V]
      Function.extend Subtype.val f (fun _ : E => (0 : ℝ)) := by
  exact (BoundedContinuousFunction.memLp_subtype_extend
    (p := 2) (μ := volume) hV.measurableSet f).coeFn_toLp

theorem continuousSubtypeL2CLM_continuousOn (V : Set E) (f : V →ᵇ ℝ) :
    ContinuousOn (Function.extend Subtype.val f (fun _ : E => (0 : ℝ))) V := by
  apply continuousOn_iff_continuous_restrict.mpr
  convert f.continuous using 1
  funext x
  exact Subtype.coe_injective.extend_apply _ _ x

theorem continuousSubtypeL2CLM_injective (V : Set E) (hV : IsOpen V)
    [IsFiniteMeasure (volume.restrict V)] :
    Function.Injective (continuousSubtypeL2CLM V hV) := by
  intro f g heq
  have hf := continuousSubtypeL2CLM_ae V hV f
  have hg := continuousSubtypeL2CLM_ae V hV g
  have hfg : Function.extend Subtype.val f (fun _ : E => (0 : ℝ))
      =ᵐ[volume.restrict V]
        Function.extend Subtype.val g (fun _ : E => (0 : ℝ)) := by
    exact hf.symm.trans ((Filter.EventuallyEq.of_eq
      (congrArg (fun u : DerivLp n 2 V => (u : E → ℝ)) heq)).trans hg)
  have hpoint := Measure.eqOn_open_of_ae_eq hfg hV
    (continuousSubtypeL2CLM_continuousOn V f)
    (continuousSubtypeL2CLM_continuousOn V g)
  apply BoundedContinuousFunction.ext
  intro x
  have hx := hpoint x.property
  simpa only [Subtype.coe_injective.extend_apply] using hx

private theorem exists_bounded_restriction_of_continuousOn_near_closure
    (U V : Set E) (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U)
    (f : E → ℝ) (hf : ContinuousOn f U) :
    ∃ v : V →ᵇ ℝ, ∀ x : V, v x = f x := by
  letI : CompactSpace (closure V) := isCompact_iff_compactSpace.mp hVc
  let w : closure V →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => f x,continuousOn_iff_continuous_restrict.mp (hf.mono hVU)⟩
  let inclusion : C(V,closure V) :=
    ⟨fun x => ⟨x,subset_closure x.property⟩,by fun_prop⟩
  refine ⟨BoundedContinuousFunction.compContinuousCLM ℝ ℝ inclusion w,?_⟩
  intro x
  rfl

theorem exists_planar_matrixSource_bounded_continuous_readout
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (A : Fin 2 → Fin 2 → DerivLp 2 ∞ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (a : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hArep : ∀ i j, (A i j : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[domainMeasure 2 (Ω : Set (EuclideanSpace ℝ (Fin 2)))] a i j)
    (U V : Set (EuclideanSpace ℝ (Fin 2))) (hU : IsOpen U) (hV : IsOpen V)
    (hUc : IsCompact (closure U))
    (hUΩ : closure U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U) :
    ∃ R : DerivLp 2 2 (Ω : Set (EuclideanSpace ℝ (Fin 2))) →L[ℝ] (V →ᵇ ℝ),
      (∀ F, Function.extend Subtype.val (R F) (fun _ => (0 : ℝ))
        =ᵐ[domainMeasure 2 V]
          (wkpBaseCoordinateCLM ((matrixDirichletSource (by norm_num) hΩb A hA F).val) :
            EuclideanSpace ℝ (Fin 2) → ℝ)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ F (x : V), |R F x| ≤ C * ‖F‖ := by
  let Y := EuclideanSpace ℝ (Fin 2)
  have hVΩ : V ⊆ (Ω : Set Y) := subset_closure.trans (hVU.trans (subset_closure.trans hUΩ))
  letI : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_domainMeasure_of_isBounded (hVc.isBounded.subset subset_closure)
  let J := continuousSubtypeL2CLM V hV
  let B : DerivLp 2 2 (Ω : Set Y) →L[ℝ] DerivLp 2 2 V :=
    (restrictDerivLp hVΩ).comp
      (wkpBaseCoordinateCLM.comp (h10SubtypeL.comp (matrixDirichletSource (by norm_num) hΩb A hA)))
  obtain ⟨L,hL⟩ := exists_matrixSource_sobolev_lift
    Ω (by norm_num) hΩb A hA a ha hArep U hU hUc hUΩ 0
  have hmem : ∀ F : DerivLp 2 2 (Ω : Set Y), ∃ v : V →ᵇ ℝ, J v = B F := by
    intro F
    let W := L (lpToZeroOrder F)
    obtain ⟨f,hf,hrep⟩ := exists_contDiffAt_representative_of_order
      (n := 2) (k := 0) (by norm_num) hU W (by norm_num)
    have hfc : ContinuousOn f U := fun x hx => (hf x hx).continuousAt.continuousWithinAt
    obtain ⟨v,hv⟩ := exists_bounded_restriction_of_continuousOn_near_closure
      U V hVc hVU f hfc
    have hbase : wkpBaseCoordinateCLM W =
        restrictDerivLp (subset_closure.trans hUΩ)
          (wkpBaseCoordinateCLM ((matrixDirichletSource (by norm_num) hΩb A hA F).val)) := by
      simpa only [W,wkpBaseCoordinateCLM_lpToZeroOrder] using hL (lpToZeroOrder F)
    have hrepU : f =ᵐ[domainMeasure 2 U]
        (wkpBaseCoordinateCLM ((matrixDirichletSource (by norm_num) hΩb A hA F).val) : Y → ℝ) := by
      apply hrep.trans
      change (wkpBaseCoordinateCLM W : Y → ℝ) =ᵐ[domainMeasure 2 U] _
      rw [hbase]
      exact restrictDerivLp_apply_ae (subset_closure.trans hUΩ) _
    refine ⟨v,Lp.ext ?_⟩
    filter_upwards [continuousSubtypeL2CLM_ae V hV v,
      ae_mono (domainMeasure_le (subset_closure.trans hVU)) hrepU,
      restrictDerivLp_apply_ae hVΩ
        (wkpBaseCoordinateCLM ((matrixDirichletSource (by norm_num) hΩb A hA F).val)),
      ae_restrict_mem hV.measurableSet] with x hx hf hb hxV
    have he := Subtype.coe_injective.extend_apply v (fun _ : Y => (0 : ℝ)) (⟨x,hxV⟩ : V)
    change J v x = B F x
    exact hx.trans (he.trans ((hv ⟨x,hxV⟩).trans (hf.trans hb.symm)))
  obtain ⟨R,hR⟩ := ContinuousLinearMap.exists_lift_of_injective J B
    (continuousSubtypeL2CLM_injective V hV) hmem
  refine ⟨R,?_,‖R‖+1,by positivity,?_⟩
  · intro F
    have he : J (R F) = B F := DFunLike.congr_fun hR F
    have hbase := continuousSubtypeL2CLM_ae V hV (R F)
    have hbaseB : (B F : Y → ℝ) =ᵐ[domainMeasure 2 V]
        (wkpBaseCoordinateCLM ((matrixDirichletSource (by norm_num) hΩb A hA F).val) : Y → ℝ) :=
      restrictDerivLp_apply_ae hVΩ _
    exact hbase.symm.trans ((Filter.EventuallyEq.of_eq
      (congrArg (fun z : DerivLp 2 2 V => (z : Y → ℝ)) he)).trans hbaseB)
  · intro F x
    have hpoint : |R F x| ≤ ‖R F‖ := by
      simpa only [Real.norm_eq_abs] using (R F).norm_coe_le_norm x
    exact hpoint.trans
      ((R.le_opNorm F).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)) (norm_nonneg F)))

end WeightedCalderon.DistributionRegularity
