module

public import WindowFullSource
public import SuperquadraticRegularEquation
public import LocalTensorEquation
public import SupportedL2Source

/-! True adjoint reciprocity and the literal homogeneous tensor equation
for separated observation/source windows of the actual weighted form.
The window operators are the explicit Hilbert adjoints of the actual H1
readings. Genuine compact-test agreement supplies their PDE equation;
source zero extension and disjointness make the local forcing zero.
No reciprocity or homogeneous-PDE certificate is assumed.
New bridge: Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

variable (D : SmoothBoundedDomain (m+1)) (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))

local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  C hp hC γ a hγm hγnonneg hγC ha
local notation "e" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha

 theorem extended_source_window_pairing
    (U : Set (Space (m+1))) (hU : IsOpen U) (hUΩ : U ⊆ (D.carrier : Set (Space (m+1))))
    (I : (M).toSubmodule →L[ℝ] H¹(U)) (F : DerivLp (m+1) 2 U) (z : (M).toSubmodule) :
    ⟪windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha U I
      (sourceExtension D.carrier U hU.measurableSet F),z⟫_ℝ =
      ∫ y, F y * wkpBaseCoordinateCLM (I z) y ∂SobolevSpace.domainMeasure (m+1) U := by
  have hzero := sourceExtension_zero_outside D.carrier U hU.measurableSet F
  have hp := (window_source_equation_global D C hp hC γ a hγm hγnonneg hγC ha U hU I
    (sourceExtension D.carrier U hU.measurableSet F) hzero z).2
  exact hp.trans (by
    simpa only [domainMeasure,SobolevSpace.domainMeasure] using!
      sourceExtension_pairing D.carrier U hU.measurableSet hUΩ F
        (wkpBaseCoordinateCLM (I z) : Space (m+1) → ℝ))

 theorem separated_window_source_reciprocity
    (U V : Set (Space (m+1))) (hU : IsOpen U) (hV : IsOpen V)
    (hUΩ : U ⊆ (D.carrier : Set (Space (m+1))))
    (hVΩ : V ⊆ (D.carrier : Set (Space (m+1))))
    (I : (M).toSubmodule →L[ℝ] H¹(U)) (J : (M).toSubmodule →L[ℝ] H¹(V))
    (F : DerivLp (m+1) 2 U) (G : DerivLp (m+1) 2 V) :
    (∫ y, G y * wkpBaseCoordinateCLM
      (J (windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha U I
        (sourceExtension D.carrier U hU.measurableSet F))) y
      ∂SobolevSpace.domainMeasure (m+1) V) =
    ∫ y, F y * wkpBaseCoordinateCLM
      (I (windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha V J
        (sourceExtension D.carrier V hV.measurableSet G))) y
      ∂SobolevSpace.domainMeasure (m+1) U := by
  have hF := extended_source_window_pairing D C hp hC γ a hγm hγnonneg hγC ha
    U hU hUΩ I F (windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha V J
      (sourceExtension D.carrier V hV.measurableSet G))
  have hG := extended_source_window_pairing D C hp hC γ a hγm hγnonneg hγC ha
    V hV hVΩ J G (windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha U I
      (sourceExtension D.carrier U hU.measurableSet F))
  exact hG.symm.trans ((real_inner_comm _ _).trans hF)

 theorem extended_source_homogeneous_on_disjoint_window
    (U V : Set (Space (m+1))) (hU : IsOpen U) (hV : IsOpen V)
    (hVΩ : V ⊆ (D.carrier : Set (Space (m+1)))) (hUV : Disjoint U V)
    (I : (M).toSubmodule →L[ℝ] H¹(U)) (J : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ ψ : SmoothTest D.carrier, I (e ψ) = testRestriction D U hU ψ)
    (hj : ∀ ψ : SmoothTest D.carrier, J (e ψ) = testRestriction D V hV ψ)
    (F : DerivLp (m+1) 2 U) :
    ∀ φ : TestFunctionOn (m+1) V,
      (∫ y, ⟪fluxDerivative p (γ y) (a y)
        (wkpGradientCLM (J (windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha U I
          (sourceExtension D.carrier U hU.measurableSet F))) y),
        gradient φ.1.toFun y⟫_ℝ ∂SobolevSpace.domainMeasure (m+1) V) = 0 := by
  let S := sourceExtension (D.carrier : Set (Space (m+1))) U hU.measurableSet
  let T := windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha U I
  have hpair (ψ : SmoothTest D.carrier) :
      ⟪T (S F),e ψ⟫_ℝ = ∫ y, S F y * ψ y ∂domainMeasure D.carrier :=
    window_source_equation_on_test D C hp hC γ a hγm hγnonneg hγC ha U hU I hi
      (S F) (sourceExtension_zero_outside D.carrier U hU.measurableSet F) ψ
  have hglobal (ψ : SmoothTest D.carrier) (hs : tsupport (ψ : Space (m+1) → ℝ) ⊆ V) :=
    (source_equation_regular_test D C hp hC γ a hγm hγnonneg hγC ha V hV J hj
      (S F) (T (S F)) hpair ψ hs).2.2
  intro φ
  have hlocal := LinearizedLocal.tested_tensor_on_window D.carrier V hV hVΩ
    p γ a (S F) (J (T (S F))) hglobal φ
  change (∫ y, ⟪fluxDerivative p (γ y) (a y) (wkpGradientCLM (J (T (S F))) y),
    gradient φ.1.toFun y⟫_ℝ ∂SobolevSpace.domainMeasure (m+1) V) = 0
  rw [hlocal]
  apply integral_eq_zero_of_ae
  filter_upwards [restrictDerivLp_apply_ae hVΩ (S F),
    ae_mono (domainMeasure_le hVΩ)
      (sourceExtension_zero_outside D.carrier U hU.measurableSet F),
    ae_restrict_mem hV.measurableSet] with y hy hs hyV
  have hyU : y ∉ U := fun hyU => Set.disjoint_left.mp hUV hyU hyV
  rw [hy]
  change S F y * φ.1.toFun y = (0 : ℝ)
  have hz : S F y = 0 := hs hyU
  rw [hz,zero_mul]

end WeightedCalderon.SuperquadraticSource

end
