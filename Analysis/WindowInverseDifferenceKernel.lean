module
public import WeightedCollarDifferenceFamily
public import HomogeneousCollarKernelRepresentation
public import NativeLpNestedCutoff

/-! Actual two-variable boundary-approaching kernel for the common-collar
weighted/SPD INVERSE DIFFERENCE, with the same real cutoff in both slots.
The actual source operators supply symmetry and homogeneous cancellation;
all image reconstruction, regularity, point readings and joint calculus
are derived. The literal integral is the localized weighted reading minus
the true unshifted SPD inverse, not an inverse square. The actual window
observation is an intermediate interface discharged by the raw wrapper.
Within-closure smoothness is not an ambient-extension or DN claim.
Imported proofs retain attribution. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SuperquadraticSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev Distributions ContDiff Topology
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

 theorem windowSPDCutoffDifference_smaller_readout
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier,I (etest φ) = testRestriction D V hV φ)
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hχ : tsupport χ.toFun ⊆ V)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    {α : ℝ} (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hχψ : ∀ x ∈ tsupport ψ.toFun,χ.toFun x = 1) (F : Y) :
    let T := windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha V I
    let S := matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
      (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
    let f : Y := mulLpLeft (testFunctionLpTop ψ) F
    (fun x => ψ.toFun x*baseCoordCLM
      (windowSPDCutoffDifference D C hp hC γ a hγm hγnonneg hγC ha V hV I hi χ hχ G hG hA f) x)
      =ᵐ[domainMeasure D.carrier] fun x =>
        ψ.toFun x*(wkpBaseCoordinateCLM (I (T f)) x-baseCoordCLM (S f) x) := by
  let T : Y →L[ℝ] (M).toSubmodule := windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha V I
  let S := matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
    (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
  let f : Y := mulLpLeft (testFunctionLpTop ψ) F
  let Rχ := cutoffReadoutH10 D V hV χ hχ etest edense I hi
  have hr := congrArg baseCoordCLM (windowSPDCutoffDifference_apply D C hp hC γ a hγm hγnonneg hγC ha
    V hV I hi χ hχ G hG hA f)
  rw [map_sub] at hr
  have hf := nativeLp_nested_cutoff (Ω := (D.carrier : Set (Space (m+1)))) χ ψ hχψ F
  change mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) χ) f = f at hf
  rw [hf] at hr
  filter_upwards [Lp.coeFn_sub (baseCoordCLM (Rχ (T f))) (baseCoordCLM (cutoffH10 D.carrier.isOpen χ (S f))),
    cutoffReadoutH10_base D V hV χ hχ etest edense I hi (T f),
    cutoffCLM_base_apply_ae (n := m+1) (p := 2) (Ω := (D.carrier : Set (Space (m+1)))) χ (S f).val] with x hs hw hb
  change baseCoordCLM (Rχ (T f)) x = χ.toFun x*wkpBaseCoordinateCLM (I (T f)) x at hw
  change baseCoordCLM (cutoffH10 D.carrier.isOpen χ (S f)) x = χ.toFun x*baseCoordCLM (S f) x at hb
  change ψ.toFun x*baseCoordCLM
    (windowSPDCutoffDifference D C hp hC γ a hγm hγnonneg hγC ha V hV I hi χ hχ G hG hA f) x = _
  have hpoint := congrArg (fun z : Y => z x) hr
  have ht : baseCoordCLM
      (windowSPDCutoffDifference D C hp hC γ a hγm hγnonneg hγC ha V hV I hi χ hχ G hG hA f) x =
      χ.toFun x*wkpBaseCoordinateCLM (I (T f)) x-χ.toFun x*baseCoordCLM (S f) x :=
    hpoint.trans (hs.trans (congrArg₂ (fun s t : ℝ => s-t) hw hb))
  have hmul : ψ.toFun x*χ.toFun x = ψ.toFun x := by
    by_cases hx : x ∈ tsupport ψ.toFun
    · rw [hχψ x hx,mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  calc
    _ = ψ.toFun x*(χ.toFun x*wkpBaseCoordinateCLM (I (T f)) x-χ.toFun x*baseCoordCLM (S f) x) :=
      congrArg (fun t : ℝ => ψ.toFun x*t) ht
    _ = (ψ.toFun x*χ.toFun x)*(wkpBaseCoordinateCLM (I (T f)) x-baseCoordCLM (S f) x) := by ring
    _ = _ := congrArg (fun t : ℝ => t*(wkpBaseCoordinateCLM (I (T f)) x-baseCoordCLM (S f) x)) hmul

 theorem actual_window_common_collar_inverse_difference_kernel
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier,I (etest φ) = testRestriction D V hV φ)
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hχ : tsupport χ.toFun ⊆ V)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    {α : ℝ} (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (P : Set (Space (m+1))) (hP : IsOpen P) (hχone : EqOn χ.toFun (fun _ => 1) P)
    (hGmatch : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ P))
    (η : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hηP : tsupport η.toFun ⊆ P)
    (W : Set (Space (m+1))) (hW : IsOpen W) (hηone : EqOn η.toFun (fun _ => 1) W)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hψ : tsupport ψ.toFun ⊆ W) :
    let T := windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha V I
    let S := matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
      (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
    ∃ K : Space (m+1) × Space (m+1) → ℝ,
      ContDiffOn ℝ ∞ K (closure (D.carrier : Set (Space (m+1))) ×ˢ
        closure (D.carrier : Set (Space (m+1)))) ∧
      (∀ x y,K (x,y) = K (y,x)) ∧
      ∀ F : Y,(∀ x,Integrable (fun y => F y*K (x,y)) (domainMeasure D.carrier)) ∧
        (fun x => ∫ y,F y*K (x,y) ∂domainMeasure D.carrier)
          =ᵐ[domainMeasure D.carrier] fun x => ψ.toFun x*
            (wkpBaseCoordinateCLM (I (T (mulLpLeft (testFunctionLpTop ψ) F))) x-
              baseCoordCLM (S (mulLpLeft (testFunctionLpTop ψ) F)) x) := by
  let R := windowSPDCutoffDifference D C hp hC γ a hγm hγnonneg hγC ha V hV I hi χ hχ G hG hA
  obtain ⟨K,hK,hs,hrep⟩ := actual_symmetric_homogeneous_collar_kernel_representation D G hG R
    (windowSPDCutoffDifference_value_symmetry D C hp hC γ a hγm hγnonneg hγC ha V hV I hi χ hχ G hG hA)
    P (fun F σ hσ v => windowSPDCutoffDifference_homogeneous D C hp hC γ a hγm hγnonneg hγC ha
      V hV I hi χ hχ G hG hA P hP hχone hGmatch F σ hσ v) η hηP W hW hηone ψ hψ
  have hWP : W ⊆ P := fun x hx =>
    hηP (subset_tsupport η.toFun (by change η.toFun x ≠ 0;rw [hηone hx];exact one_ne_zero))
  refine ⟨K,hK,hs,?_⟩
  intro F
  exact ⟨(hrep F).1,(hrep F).2.trans (windowSPDCutoffDifference_smaller_readout
    D C hp hC γ a hγm hγnonneg hγC ha V hV I hi χ hχ G hG hA ψ
      (fun x hx => hχone (hWP (hψ hx))) F)⟩

end WeightedCalderon.SuperquadraticSource
