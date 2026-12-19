module
public import MorreyOperatorWordJets
public import HilbertReadoutExtension
public import BoundarySourceCollarRepresentatives

/-! A true jointly within-closure smooth kernel from a symmetric operator
and ACTUAL Sobolev reconstructions of its L2 value-image closure.
The Riesz source is constructed in that actual closure, so reciprocity
proves the integral represents the localized ORIGINAL operator rather
than its square. Strong operator-norm Morrey smoothness supplies the
joint calculus. No kernel/point/jet certificate is supplied. This generic
analytic assembly is instantiated with genuine homogeneous collar image
maps downstream. Reused Mathlib/PDEAtlas/AI proofs retain attribution.
New proof assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SobolevLift
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ} {Ω : Set (Space (m+1))}
variable [Boundary.C1ExtensionAtlas (m+1) Ω]
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance : Fact (1 ≤ ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))) := ⟨by
  apply ENNReal.one_le_ofReal.mpr
  exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩
local notation "σ" => (((2*(m+1) : ℕ) : ℝ))
local notation "hmor" => WeightedCalderon.SuperquadraticSource.collarSource_dimension_lt_double (m+1) (by omega)
local notation "hconj" => WeightedCalderon.SuperquadraticSource.collarSource_double_holderConjugate (m+1) (by omega)
local notation "Y" => DerivLp (m+1) 2 Ω

 def closureEvaluationRiesz (L : Y →L[ℝ] Y)
    (e : Space (m+1) → (readoutRangeClosure L).toSubmodule →L[ℝ] ℝ)
    (x : Space (m+1)) : Y :=
  ((InnerProductSpace.toDual ℝ (readoutRangeClosure L).toSubmodule).symm (e x)).val

 theorem closureEvaluationRiesz_pair (L : Y →L[ℝ] Y)
    (e : Space (m+1) → (readoutRangeClosure L).toSubmodule →L[ℝ] ℝ)
    (x : Space (m+1)) (z : (readoutRangeClosure L).toSubmodule) :
    ⟪closureEvaluationRiesz L e x,z.val⟫_ℝ = e x z := by
  change ⟪(InnerProductSpace.toDual ℝ (readoutRangeClosure L).toSubmodule).symm (e x),z⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply]

 theorem actual_coherent_image_exists_joint_collar_kernel
    (hΩ : IsOpen Ω) (L : Y →L[ℝ] Y)
    (hL : ∀ F G : Y,⟪L F,G⟫_ℝ = ⟪F,L G⟫_ℝ)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}(Ω))
    (hA : ∀ j z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] fun y => ψ.toFun y*z.val y) :
    ∃ (e : Space (m+1) → (readoutRangeClosure L).toSubmodule →L[ℝ] ℝ)
      (K : Space (m+1) × Space (m+1) → ℝ),
      ContDiffOn ℝ ∞ e (closure Ω) ∧
      ContDiffOn ℝ ∞ K (closure Ω ×ˢ closure Ω) ∧
      (∀ x y,K (x,y) = K (y,x)) ∧
      (∀ z,(fun y => e y z) =ᵐ[SobolevSpace.domainMeasure (m+1) Ω]
        fun y => ψ.toFun y*z.val y) ∧
      (∀ x,(fun y => K (x,y)) =ᵐ[SobolevSpace.domainMeasure (m+1) Ω]
        fun y => ψ.toFun y*L (closureEvaluationRiesz L e x) y) ∧
      ∀ (x : Space (m+1)) (F : Y),
        Integrable (fun y => F y*K (x,y)) (SobolevSpace.domainMeasure (m+1) Ω) ∧
        (∫ y,F y*K (x,y) ∂SobolevSpace.domainMeasure (m+1) Ω) =
          e x (readoutDenseMap L (mulLpLeft (testFunctionLpTop (Ω := Ω) ψ) F)) := by
  let e := morreyOperatorWord hmor hconj A []
  let v := closureEvaluationRiesz L e
  let K : Space (m+1) × Space (m+1) → ℝ :=
    fun z => e z.1 (readoutDenseMap L (v z.2))
  have he : ContDiffOn ℝ ∞ e (closure Ω) :=
    morreyOperatorWord_contDiffOn_closure hΩ hmor hconj A
      (fun j k z => (hA j z).trans (hA k z).symm) []
  have hv : ContDiffOn ℝ ∞ v (closure Ω) := by
    let R : ((readoutRangeClosure L).toSubmodule →L[ℝ] ℝ) →L[ℝ] Y :=
      (readoutRangeClosure L).toSubmodule.subtypeL.comp
        (InnerProductSpace.toDual ℝ (readoutRangeClosure L).toSubmodule).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact R.contDiff.comp_contDiffOn he
  have hK : ContDiffOn ℝ ∞ K (closure Ω ×ˢ closure Ω) := by
    have hx : ContDiffOn ℝ ∞ (fun z : Space (m+1) × Space (m+1) => e z.1)
        (closure Ω ×ˢ closure Ω) := he.comp contDiffOn_fst (fun z hz => hz.1)
    have hy : ContDiffOn ℝ ∞ (fun z : Space (m+1) × Space (m+1) => readoutDenseMap L (v z.2))
        (closure Ω ×ˢ closure Ω) :=
      ((readoutDenseMap L).contDiff.comp_contDiffOn hv).comp contDiffOn_snd (fun z hz => hz.2)
    exact hx.clm_apply hy
  have hsym (x y : Space (m+1)) : K (x,y) = K (y,x) := by
    calc
      _ = ⟪v x,L (v y)⟫_ℝ := (closureEvaluationRiesz_pair L e x (readoutDenseMap L (v y))).symm
      _ = ⟪L (v x),v y⟫_ℝ := (hL (v x) (v y)).symm
      _ = ⟪v y,L (v x)⟫_ℝ := real_inner_comm _ _
      _ = _ := closureEvaluationRiesz_pair L e y (readoutDenseMap L (v x))
  have heAE (z : (readoutRangeClosure L).toSubmodule) :
      (fun y => e y z) =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] fun y => ψ.toFun y*z.val y := by
    exact (morreySourceBase_ae hmor hconj (by decide : 1 ≤ 0+1) (A 0) z).trans (hA 0 z)
  have hKAE (x : Space (m+1)) :
      (fun y => K (x,y)) =ᵐ[SobolevSpace.domainMeasure (m+1) Ω]
        fun y => ψ.toFun y*L (v x) y := by
    filter_upwards [heAE (readoutDenseMap L (v x))] with y hy
    exact (hsym x y).trans hy
  refine ⟨e,K,he,hK,hsym,heAE,hKAE,?_⟩
  intro x F
  let Mψ : Y →L[ℝ] Y := mulLpLeft (testFunctionLpTop (Ω := Ω) ψ)
  have hprod : (fun y => ⟪(Mψ F) y,L (v x) y⟫_ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] fun y => F y*K (x,y) := by
    filter_upwards [hKAE x,mulLpLeft_apply_ae (testFunctionLpTop (Ω := Ω) ψ) F,
      testFunctionLpTop_apply_ae (Ω := Ω) ψ] with y hky hmy hψy
    change ⟪(mulLpLeft (testFunctionLpTop (Ω := Ω) ψ) F) y,L (v x) y⟫_ℝ = _
    rw [hmy,hψy,hky]
    simp only [Real.inner_apply]
    ring
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (Mψ F) (L (v x))).congr hprod,?_⟩
  calc
    _ = ⟪Mψ F,L (v x)⟫_ℝ := (integral_congr_ae hprod).symm.trans (L2.inner_def _ _).symm
    _ = ⟪L (Mψ F),v x⟫_ℝ := (hL (Mψ F) (v x)).symm
    _ = ⟪v x,L (Mψ F)⟫_ℝ := real_inner_comm _ _
    _ = _ := closureEvaluationRiesz_pair L e x (readoutDenseMap L (Mψ F))

end WeightedCalderon.GreenSource
