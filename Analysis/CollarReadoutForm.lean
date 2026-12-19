module

public import CollarReadoutAgreement
public import SuperquadraticRegularEquation
public import LinearizedTestEquation

/-! The genuine H10 collar state has the original weighted form on every
compact test inside the region where the outer cutoff is one and the
extended coefficient agrees with the actual DJ matrix. The equality
is proved from true gradient coordinates and actual finite L2 products.
No global tensor bound, global H1 reading, or desired PDE identity is
assumed. New bridge: Codex AI; prior PDEAtlas/Mathlib
form, density and original tensor attribution is retained. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.SuperquadraticSource

open Filter MeasureTheory Set TopologicalSpace
open WeightedCalderon.WeakProblem
open SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology InnerProductSpace Gradient

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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
local notation "he" => testEmbedding_denseRange D C hp hC γ a hγm hγnonneg hγC ha

theorem collarReadout_form_pairing
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (ζ : Friedrichs.NativeTest (m+1)) (hζ : tsupport ζ.toFun ⊆ V)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (W : Set (Space (m+1))) (hW : IsOpen W) (hWV : W ⊆ V)
    (hζone : EqOn ζ.toFun (fun _ => 1) W)
    (A : Fin (m+1) → Fin (m+1) →
      DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    (hA : ∀ i j, ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))), x ∈ W →
        A i j x = LinearizedLocal.coefficient p γ a i j x)
    (z : (M).toSubmodule) (φ : SmoothTest D.carrier)
    (hφ : tsupport (φ : Space (m+1) → ℝ) ⊆ W) :
    variableCoeffForm (multiplicationCoefficientOperator A)
      (cutoffReadoutH10 D V hV ζ hζ e he I hi z) (testFunctionToH10 (atlasTestOfSmooth φ)) =
        ⟪z,e φ⟫_ℝ := by
  let U := cutoffReadoutH10 D V hV ζ hζ e he I hi z
  let t := testFunctionToH10 (atlasTestOfSmooth φ)
  have hUA : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))), x ∈ W → ∀ j : Fin (m+1),
      wkpCoordinateCLM (singleDerivIndex (m+1) j) U.val x =
        (wkpGradientCLM (I z) x) j := by
    filter_upwards [wkpGradientCLM_apply_ae U.val,
      cutoffReadoutH10_gradient_eq_on_one D V hV ζ hζ e he I hi W hW hWV hζone z]
        with x hx hxe hxW j
    exact (hx j).symm.trans
      (congrArg (fun v : Space (m+1) => v j) (hxe hxW))
  have ht : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))), ∀ i : Fin (m+1),
      derivCoordCLM i t x = (gradient (φ : Space (m+1) → ℝ) x) i :=
    ae_all_iff.mpr fun i => (derivCoordCLM_testFunction_apply_ae i (atlasTestOfSmooth φ)).mono
      (fun x hx => hx.trans (PDE.gradient_apply_eq_partialDeriv
        (φ : Space (m+1) → ℝ) x i).symm)
  have hAA : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))), ∀ i j : Fin (m+1), x ∈ W →
      A i j x = LinearizedLocal.coefficient p γ a i j x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hA i j
  have hsum : (fun x => ∑ i : Fin (m+1), ∑ j : Fin (m+1),
      A i j x * wkpCoordinateCLM (singleDerivIndex (m+1) j) U.val x *
        derivCoordCLM i t x)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (I z) x),
          gradient (φ : Space (m+1) → ℝ) x⟫_ℝ := by
    filter_upwards [hUA,ht,hAA] with x hxU hxt hxA
    by_cases hxW : x ∈ W
    · calc
        _ = ∑ i : Fin (m+1), ∑ j : Fin (m+1),
            LinearizedLocal.coefficient p γ a i j x *
              (wkpGradientCLM (I z) x) j *
                (gradient (φ : Space (m+1) → ℝ) x) i := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [hxA i j hxW,hxU hxW j,hxt i]
        _ = _ := LinearizedLocal.matrix_bilinear _ _ _
    · have hnot : x ∉ tsupport (φ : Space (m+1) → ℝ) := fun hs => hxW (hφ hs)
      have hz : gradient (φ : Space (m+1) → ℝ) x = 0 := by
        simp only [gradient,fderiv_of_notMem_tsupport ℝ hnot,map_zero]
      rw [hz,inner_zero_right]
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      have ht0 : derivCoordCLM i t x = 0 :=
        (hxt i).trans (congrArg (fun v : Space (m+1) => v i) hz)
      exact mul_eq_zero_of_right _ ht0
  have hint (i j : Fin (m+1)) :=
    (LinearizedLocal.interior_term_integral A U.val t i j).1
  have hform : interiorVariableCoeffForm (multiplicationCoefficientOperator A) U.val t =
      ∫ x, ∑ i : Fin (m+1), ∑ j : Fin (m+1),
        A i j x * wkpCoordinateCLM (singleDerivIndex (m+1) j) U.val x *
          derivCoordCLM i t x
        ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))) := by
    rw [interiorVariableCoeffForm_apply,
      integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => hint i j]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ fun j _ => hint i j]
    exact Finset.sum_congr rfl fun j _ =>
      (LinearizedLocal.interior_term_integral A U.val t i j).2
  change interiorVariableCoeffForm (multiplicationCoefficientOperator A) U.val t = _
  rw [hform,integral_congr_ae hsum]
  exact (form_pairing_regular_test D C hp hC γ a hγm hγnonneg hγC ha
    V hV I hi z φ (hφ.trans hWV)).2.symm

end WeightedCalderon.SuperquadraticSource
end
