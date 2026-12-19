module

public import CollarReadoutForm
public import CutoffTestDensity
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


theorem collarSource_cutoff_tests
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
    (F : Lp ℝ 2 (domainMeasure D.carrier)) (r : (M).toSubmodule)
    (hr : ∀ φ : SmoothTest D.carrier,
      ⟪r,e φ⟫_ℝ = ∫ x, F x * φ x ∂domainMeasure D.carrier)
    (ρ : Friedrichs.NativeTest (m+1)) (hρ : tsupport ρ.toFun ⊆ W)
    (v : H¹₀((D.carrier : Set (Space (m+1))))) :
    variableCoeffForm (multiplicationCoefficientOperator A)
      (cutoffReadoutH10 D V hV ζ hζ e he I hi r)
      (cutoffH10 D.carrier.isOpen ρ v) =
        loadFunctional F (cutoffH10 D.carrier.isOpen ρ v) := by
  let U := cutoffReadoutH10 D V hV ζ hζ e he I hi r
  apply cutoff_test_equation_dense D.carrier.isOpen W ρ hρ
    (variableCoeffForm (multiplicationCoefficientOperator A) U) (loadFunctional F)
    ?_ v
  intro φ hφ
  let σ : SmoothTest D.carrier :=
    ⟨φ.1.toFun,φ.1.contDiff,φ.1.hasCompactSupport,φ.2⟩
  have hσ : atlasTestOfSmooth σ = φ := by
    apply Subtype.ext
    ext x
    rfl
  have hsupport : tsupport (σ : Space (m+1) → ℝ) ⊆ W := hφ
  have hpair := collarReadout_form_pairing D C hp hC γ a hγm hγnonneg hγC ha
    V hV ζ hζ I hi W hW hWV hζone A hA r σ hsupport
  change variableCoeffForm (multiplicationCoefficientOperator A) U
    (testFunctionToH10 (atlasTestOfSmooth σ)) = _ at hpair
  rw [hσ] at hpair
  rw [hpair,loadFunctional_apply,inner_base_testFunction_eq_integral]
  exact hr σ

end WeightedCalderon.SuperquadraticSource
end
