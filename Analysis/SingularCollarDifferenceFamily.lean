module
public import H10SameCutoffReciprocity
public import SingularCollarCutoffTests
public import LocalSmoothTensorAgreement

/-! True constrained-singular/SPD same-cutoff inverse difference.
The canonical singular source is the actual L2-to-H10 operator, with its
proved value symmetry and actual compact-test equations. Local native
H10 test density transfers the original DJ equation inside the genuine
noncritical collar; no global H10-to-singular-energy embedding, global
tensor upper bound or critical-set nullity is assumed. The real local
source cancellation is proved. Imported proofs retain attribution.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SingularSource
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
variable (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
local notation "Y" => DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))

 def singularSPDCutoffDifference
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    {α : ℝ} (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α) :
    Y →L[ℝ] H¹₀((D.carrier : Set (Space (m+1)))) :=
  let Mχ : Y →L[ℝ] Y := mulLpLeft (testFunctionLpTop χ)
  let S1 : Y →L[ℝ] H¹₀((D.carrier : Set (Space (m+1)))) := actualSingularSource D hp hp2 γ a hγ ha
  let S0 := matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
    (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
  let B : Y →L[ℝ] H¹₀((D.carrier : Set (Space (m+1)))) :=
    (cutoffH10 D.carrier.isOpen χ).comp (S1.comp Mχ)
  let B0 : Y →L[ℝ] H¹₀((D.carrier : Set (Space (m+1)))) :=
    (cutoffH10 D.carrier.isOpen χ).comp (S0.comp Mχ)
  B-B0

 theorem singularSPDCutoffDifference_apply
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    {α : ℝ} (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (F : Y) :
    singularSPDCutoffDifference D hp hp2 γ a hγ ha χ G hG hA F =
      cutoffH10 D.carrier.isOpen χ (actualSingularSource D hp hp2 γ a hγ ha
        (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) χ) F))-
      cutoffH10 D.carrier.isOpen χ (matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
        (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
        (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) χ) F)) := rfl

 theorem singularSPDCutoffDifference_value_symmetry
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    {α : ℝ} (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (F H : Y) :
    ⟪baseCoordCLM (singularSPDCutoffDifference D hp hp2 γ a hγ ha χ G hG hA F),H⟫_ℝ =
      ⟪F,baseCoordCLM (singularSPDCutoffDifference D hp hp2 γ a hγ ha χ G hG hA H)⟫_ℝ := by
  let S1 : Y →L[ℝ] H¹₀((D.carrier : Set (Space (m+1)))) := actualSingularSource D hp hp2 γ a hγ ha
  have hw := native_H10_source_same_cutoff_reciprocity D.carrier.isOpen S1
    (fun F H => actualSingularSource_value_symmetry D hp hp2 γ a hγ ha F H) χ F H
  have hm := matrixDirichletSource_same_cutoff_reciprocity (Nat.zero_lt_succ m)
    D.carrier.isOpen D.bounded (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
    (smoothTensor_native_matrix_symmetric D G hG) χ F H
  rw [singularSPDCutoffDifference_apply,singularSPDCutoffDifference_apply,
    map_sub,map_sub,inner_sub_left,inner_sub_right]
  exact congrArg₂ (fun s t : ℝ => s-t) hw hm

 theorem singularSPDCutoffDifference_homogeneous
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    {α : ℝ} (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (P : Set (Space (m+1))) (hP : IsOpen P) (hχone : EqOn χ.toFun (fun _ => 1) P)
    (hne : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ P,a x ≠ 0)
    (hGmatch : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ P))
    (F : Y) (σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hσ : tsupport σ.toFun ⊆ P)
    (v : H¹₀((D.carrier : Set (Space (m+1))))) :
    variableCoeffForm (multiplicationCoefficientOperator (w1MatrixBase (globalSmoothTensorGraph D G hG 1)))
      (singularSPDCutoffDifference D hp hp2 γ a hγ ha χ G hG hA F)
      (cutoffH10 D.carrier.isOpen σ v) = 0 := by
  let Mχ : Y →L[ℝ] Y := mulLpLeft (testFunctionLpTop χ)
  let S1 : Y →L[ℝ] H¹₀((D.carrier : Set (Space (m+1)))) := actualSingularSource D hp hp2 γ a hγ ha
  let S0 := matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
    (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
  have hcoeff (i j : Fin (m+1)) :
      ∀ᵐ x ∂domainMeasure D.carrier,x ∈ P → w1MatrixBase (globalSmoothTensorGraph D G hG 1) i j x =
        LinearizedLocal.coefficient p γ a i j x :=
    globalSmoothTensorGraph_local_DJ_ae D G hG p γ a P hGmatch 1 i j
  have hw := (native_cutoff_form_agrees_on_plateau D.carrier.isOpen
    (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) χ σ P hP hχone hσ (S1 (Mχ F)) v).trans
      (actualSingularSource_local_cutoff_tests D hp hp2 γ a hγ ha P hP hne
        (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hcoeff (Mχ F) σ hσ v)
  have hb := (native_cutoff_form_agrees_on_plateau D.carrier.isOpen
    (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) χ σ P hP hχone hσ (S0 (Mχ F)) v).trans
      (matrixDirichletSource_weak (Nat.zero_lt_succ m) D.bounded
        (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA (Mχ F) (cutoffH10 D.carrier.isOpen σ v))
  rw [singularSPDCutoffDifference_apply,map_sub]
  change variableCoeffForm _ _ (cutoffH10 D.carrier.isOpen σ v)-
    variableCoeffForm _ _ (cutoffH10 D.carrier.isOpen σ v) = 0
  exact sub_eq_zero.mpr (hw.trans hb.symm)

end WeightedCalderon.SingularSource
