module
public import SingularCollarDifferenceFamily
public import HomogeneousCollarKernelRepresentation
public import NativeLpNestedCutoff

/-! True joint boundary-approaching kernel of the ACTUAL constrained
singular inverse minus a smooth SPD comparison inverse. The source
symmetry and common-collar equations are derived in the imported actual
family; the generic image-closure/Riesz construction supplies genuine
joint within-closure infinity and the literal same-cutoff L2 integral.
No global upper tensor bound, arbitrary-H10 admissibility, critical-set
nullity, point/kernel certificate or separated interior pole is used.
Imported proofs retain attribution. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SingularSource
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
variable (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
local notation "Y" => DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))

 theorem singularSPDCutoffDifference_smaller_readout
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    {α : ℝ} (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hχψ : ∀ x ∈ tsupport ψ.toFun,χ.toFun x = 1) (F : Y) :
    let S1 := actualSingularSource D hp hp2 γ a hγ ha
    let S0 := matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
      (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
    let f : Y := mulLpLeft (testFunctionLpTop ψ) F
    (fun x => ψ.toFun x*baseCoordCLM (singularSPDCutoffDifference D hp hp2 γ a hγ ha χ G hG hA f) x)
      =ᵐ[domainMeasure D.carrier] fun x => ψ.toFun x*(baseCoordCLM (S1 f) x-baseCoordCLM (S0 f) x) := by
  let S1 : Y →L[ℝ] H¹₀((D.carrier : Set (Space (m+1)))) := actualSingularSource D hp hp2 γ a hγ ha
  let S0 := matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
    (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
  let f : Y := mulLpLeft (testFunctionLpTop ψ) F
  have hr := congrArg baseCoordCLM (singularSPDCutoffDifference_apply D hp hp2 γ a hγ ha χ G hG hA f)
  rw [map_sub] at hr
  have hf := nativeLp_nested_cutoff (Ω := (D.carrier : Set (Space (m+1)))) χ ψ hχψ F
  change mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) χ) f = f at hf
  rw [hf] at hr
  filter_upwards [Lp.coeFn_sub (baseCoordCLM (cutoffH10 D.carrier.isOpen χ (S1 f)))
      (baseCoordCLM (cutoffH10 D.carrier.isOpen χ (S0 f))),
    cutoffCLM_base_apply_ae (n := m+1) (p := 2) (Ω := (D.carrier : Set (Space (m+1)))) χ (S1 f).val,
    cutoffCLM_base_apply_ae (n := m+1) (p := 2) (Ω := (D.carrier : Set (Space (m+1)))) χ (S0 f).val] with x hs hw hb
  change baseCoordCLM (cutoffH10 D.carrier.isOpen χ (S1 f)) x = χ.toFun x*baseCoordCLM (S1 f) x at hw
  change baseCoordCLM (cutoffH10 D.carrier.isOpen χ (S0 f)) x = χ.toFun x*baseCoordCLM (S0 f) x at hb
  change ψ.toFun x*baseCoordCLM (singularSPDCutoffDifference D hp hp2 γ a hγ ha χ G hG hA f) x = _
  have hpoint := congrArg (fun z : Y => z x) hr
  have ht : baseCoordCLM (singularSPDCutoffDifference D hp hp2 γ a hγ ha χ G hG hA f) x =
      χ.toFun x*baseCoordCLM (S1 f) x-χ.toFun x*baseCoordCLM (S0 f) x :=
    hpoint.trans (hs.trans (congrArg₂ (fun s t : ℝ => s-t) hw hb))
  have hmul : ψ.toFun x*χ.toFun x = ψ.toFun x := by
    by_cases hx : x ∈ tsupport ψ.toFun
    · rw [hχψ x hx,mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  calc
    _ = ψ.toFun x*(χ.toFun x*baseCoordCLM (S1 f) x-χ.toFun x*baseCoordCLM (S0 f) x) :=
      congrArg (fun t : ℝ => ψ.toFun x*t) ht
    _ = (ψ.toFun x*χ.toFun x)*(baseCoordCLM (S1 f) x-baseCoordCLM (S0 f) x) := by ring
    _ = _ := congrArg (fun t : ℝ => t*(baseCoordCLM (S1 f) x-baseCoordCLM (S0 f) x)) hmul

 theorem actual_singular_common_collar_inverse_difference_kernel
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    {α : ℝ} (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (P : Set (Space (m+1))) (hP : IsOpen P) (hχone : EqOn χ.toFun (fun _ => 1) P)
    (hne : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ P,a x ≠ 0)
    (hGmatch : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ P))
    (η : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hηP : tsupport η.toFun ⊆ P)
    (W : Set (Space (m+1))) (hW : IsOpen W) (hηone : EqOn η.toFun (fun _ => 1) W)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hψ : tsupport ψ.toFun ⊆ W) :
    let S1 := actualSingularSource D hp hp2 γ a hγ ha
    let S0 := matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
      (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
    ∃ K : Space (m+1) × Space (m+1) → ℝ,
      ContDiffOn ℝ ∞ K (closure (D.carrier : Set (Space (m+1))) ×ˢ
        closure (D.carrier : Set (Space (m+1)))) ∧
      (∀ x y,K (x,y) = K (y,x)) ∧
      ∀ F : Y,(∀ x,Integrable (fun y => F y*K (x,y)) (domainMeasure D.carrier)) ∧
        (fun x => ∫ y,F y*K (x,y) ∂domainMeasure D.carrier)
          =ᵐ[domainMeasure D.carrier] fun x => ψ.toFun x*
            (baseCoordCLM (S1 (mulLpLeft (testFunctionLpTop ψ) F)) x-
              baseCoordCLM (S0 (mulLpLeft (testFunctionLpTop ψ) F)) x) := by
  let R := singularSPDCutoffDifference D hp hp2 γ a hγ ha χ G hG hA
  obtain ⟨K,hK,hs,hrep⟩ := actual_symmetric_homogeneous_collar_kernel_representation D G hG R
    (singularSPDCutoffDifference_value_symmetry D hp hp2 γ a hγ ha χ G hG hA)
    P (fun F σ hσ v => singularSPDCutoffDifference_homogeneous D hp hp2 γ a hγ ha
      χ G hG hA P hP hχone hne hGmatch F σ hσ v) η hηP W hW hηone ψ hψ
  have hWP : W ⊆ P := fun x hx =>
    hηP (subset_tsupport η.toFun (by change η.toFun x ≠ 0;rw [hηone hx];exact one_ne_zero))
  refine ⟨K,hK,hs,?_⟩
  intro F
  exact ⟨(hrep F).1,(hrep F).2.trans (singularSPDCutoffDifference_smaller_readout
    D hp hp2 γ a hγ ha χ G hG hA ψ (fun x hx => hχone (hWP (hψ hx))) F)⟩

end WeightedCalderon.SingularSource
