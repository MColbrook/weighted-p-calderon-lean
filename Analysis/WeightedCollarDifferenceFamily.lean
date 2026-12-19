module
public import WindowCutoffSourceReciprocity
public import MatrixSameCutoffSymmetry
public import CollarSourceCutoffTests
public import LocalSmoothTensorAgreement

/-! The ACTUAL same-cutoff weighted/SPD difference family is symmetric
and satisfies the homogeneous comparison equation wherever the cutoff
is one. Both conclusions are DERIVED from genuine canonical source
identities, true cutoff rows and actual common coefficient agreement.
The window observation is still the explicit intermediate interface;
the raw source wrapper constructs it from the real boundary collar.
No symmetry/PDE/regularity certificate is added. Reused variational and
pinned native graph proofs retain attribution. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SuperquadraticSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier,0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier,γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  C hp hC γ a hγm hγnonneg hγC ha
local notation "etest" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha
local notation "edense" => testEmbedding_denseRange D C hp hC γ a hγm hγnonneg hγC ha
local notation "Y" => DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))

 def windowSPDCutoffDifference
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier,I (etest φ) = testRestriction D V hV φ)
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hχ : tsupport χ.toFun ⊆ V)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    {α : ℝ} (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α) :
    Y →L[ℝ] H¹₀((D.carrier : Set (Space (m+1)))) :=
  let Mχ : Y →L[ℝ] Y := mulLpLeft (testFunctionLpTop χ)
  let T : Y →L[ℝ] (M).toSubmodule := windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha V I
  let S := matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
    (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
  let B : Y →L[ℝ] H¹₀((D.carrier : Set (Space (m+1)))) :=
    (cutoffReadoutH10 D V hV χ hχ etest edense I hi).comp (T.comp Mχ)
  let B0 : Y →L[ℝ] H¹₀((D.carrier : Set (Space (m+1)))) :=
    (cutoffH10 D.carrier.isOpen χ).comp (S.comp Mχ)
  B-B0

 theorem windowSPDCutoffDifference_apply
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier,I (etest φ) = testRestriction D V hV φ)
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hχ : tsupport χ.toFun ⊆ V)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    {α : ℝ} (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (F : Y) :
    windowSPDCutoffDifference D C hp hC γ a hγm hγnonneg hγC ha V hV I hi χ hχ G hG hA F =
      cutoffReadoutH10 D V hV χ hχ etest edense I hi
        (windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha V I
          (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) χ) F))-
      cutoffH10 D.carrier.isOpen χ
        (matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
          (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
          (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) χ) F)) := rfl
 theorem windowSPDCutoffDifference_value_symmetry
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier,I (etest φ) = testRestriction D V hV φ)
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hχ : tsupport χ.toFun ⊆ V)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    {α : ℝ} (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (F H : Y) :
    let R := windowSPDCutoffDifference D C hp hC γ a hγm hγnonneg hγC ha V hV I hi χ hχ G hG hA
    ⟪baseCoordCLM (R F),H⟫_ℝ = ⟪F,baseCoordCLM (R H)⟫_ℝ := by
  have hw := window_source_same_cutoff_reciprocity D C hp hC γ a hγm hγnonneg hγC ha
    V hV I hi χ hχ F H
  have hm := matrixDirichletSource_same_cutoff_reciprocity (Nat.zero_lt_succ m)
    D.carrier.isOpen D.bounded (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
    (smoothTensor_native_matrix_symmetric D G hG) χ F H
  dsimp only
  rw [windowSPDCutoffDifference_apply,windowSPDCutoffDifference_apply,
    map_sub,map_sub,inner_sub_left,inner_sub_right]
  exact congrArg₂ (fun s t : ℝ => s-t) hw hm

 theorem windowSPDCutoffDifference_homogeneous
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier,I (etest φ) = testRestriction D V hV φ)
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hχ : tsupport χ.toFun ⊆ V)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    {α : ℝ} (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (P : Set (Space (m+1))) (hP : IsOpen P) (hχone : EqOn χ.toFun (fun _ => 1) P)
    (hGmatch : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ P))
    (F : Y) (σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hσ : tsupport σ.toFun ⊆ P)
    (v : H¹₀((D.carrier : Set (Space (m+1))))) :
    variableCoeffForm (multiplicationCoefficientOperator (w1MatrixBase (globalSmoothTensorGraph D G hG 1)))
      (windowSPDCutoffDifference D C hp hC γ a hγm hγnonneg hγC ha V hV I hi χ hχ G hG hA F)
      (cutoffH10 D.carrier.isOpen σ v) = 0 := by
  let Mχ : Y →L[ℝ] Y := mulLpLeft (testFunctionLpTop χ)
  let T : Y →L[ℝ] (M).toSubmodule := windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha V I
  let S := matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
    (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
  have hPV : P ⊆ V := fun x hx =>
    hχ (subset_tsupport χ.toFun (by change χ.toFun x ≠ 0;rw [hχone hx];exact one_ne_zero))
  have hs : ∀ᵐ x ∂domainMeasure D.carrier,x ∉ V → Mχ F x = 0 := by
    filter_upwards [mulLpLeft_apply_ae (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) χ) F,
      testFunctionLpTop_apply_ae (Ω := (D.carrier : Set (Space (m+1)))) χ] with x hm hχx hx
    change mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) χ) F x = 0
    rw [hm,hχx,image_eq_zero_of_notMem_tsupport (fun ht => hx (hχ ht)),zero_mul]
  have hcoeff (i j : Fin (m+1)) :
      ∀ᵐ x ∂domainMeasure D.carrier,x ∈ P → w1MatrixBase (globalSmoothTensorGraph D G hG 1) i j x =
        LinearizedLocal.coefficient p γ a i j x :=
    globalSmoothTensorGraph_local_DJ_ae D G hG p γ a P hGmatch 1 i j
  have hw := collarSource_cutoff_tests D C hp hC γ a hγm hγnonneg hγC ha
    V hV χ hχ I hi P hP hPV hχone (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hcoeff
    (Mχ F) (T (Mχ F))
    (fun φ => window_source_equation_on_test D C hp hC γ a hγm hγnonneg hγC ha
      V hV I hi (Mχ F) hs φ) σ hσ v
  have hb := (native_cutoff_form_agrees_on_plateau D.carrier.isOpen
    (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) χ σ P hP hχone hσ (S (Mχ F)) v).trans
      (matrixDirichletSource_weak (Nat.zero_lt_succ m) D.bounded
        (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA (Mχ F) (cutoffH10 D.carrier.isOpen σ v))
  rw [windowSPDCutoffDifference_apply,map_sub]
  change variableCoeffForm _ _ (cutoffH10 D.carrier.isOpen σ v)-
    variableCoeffForm _ _ (cutoffH10 D.carrier.isOpen σ v) = 0
  exact sub_eq_zero.mpr (hw.trans hb.symm)

end WeightedCalderon.SuperquadraticSource
