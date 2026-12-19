module
public import NativeCutoffConstantWindow

/-! Moving a genuine native row cutoff to the test side when it is
constant on EACH of two actual open rooms. The constants may differ.
Whole weak-graph locality derives the derivative identities in each
room; true compact test support handles their complement. Actual H01
density gives EVERY rough cut-off test. No commutator is omitted and
no connectedness or partition certificate is assumed.
Codex AI; actual constant-room graph locality,
literal native matrix integral, and pinned test density are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem matrix_form_cutoff_transfer_on_two_rooms
    (D : SmoothBoundedDomain (m+1))
    (V W : Opens (Space (m+1)))
    (hVD : (V : Set (Space (m+1)))⊆D.carrier)
    (hWD : (W : Set (Space (m+1)))⊆D.carrier)
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞
      (D.carrier : Set (Space (m+1))))
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (cV cW : ℝ)
    (hχV : EqOn χ.toFun (fun _ => cV) (V : Set (Space (m+1))))
    (hχW : EqOn χ.toFun (fun _ => cW) (W : Set (Space (m+1))))
    (u : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hσ : tsupport σ.toFun⊆(V : Set (Space (m+1)))∪(W : Set (Space (m+1))))
    (v : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1)))) :
    variableCoeffForm (multiplicationCoefficientOperator A)
      (cutoffH10 D.carrier.isOpen χ u) (cutoffH10 D.carrier.isOpen σ v) =
    variableCoeffForm (multiplicationCoefficientOperator A)
      u (cutoffH10 D.carrier.isOpen χ (cutoffH10 D.carrier.isOpen σ v)) := by
  let B := variableCoeffForm (multiplicationCoefficientOperator A)
  have hroom (Z : Opens (Space (m+1)))
      (hZD : (Z : Set (Space (m+1)))⊆D.carrier)
      (c : ℝ) (hc : EqOn χ.toFun (fun _ => c) (Z : Set (Space (m+1))))
      (q : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1)))) :
      ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
        x∈Z → wkpGradientCLM (cutoffH10 D.carrier.isOpen χ q).val x =
          c • wkpGradientCLM q.val x := by
    apply (ae_restrict_iff' Z.isOpen.measurableSet).mp
    have hg := cutoffH10_gradient_const D Z hZD χ c hc q
    have hh : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
        (Z : Set (Space (m+1))),
        wkpGradientCLM (cutoffH10 D.carrier.isOpen χ q).val x =
          c • wkpGradientCLM q.val x := by
      filter_upwards [hg] with x hx
      exact hx
    simpa only [SobolevSpace.domainMeasure,
      Measure.restrict_restrict Z.isOpen.measurableSet,inter_eq_left.mpr hZD] using hh
  have ht (φ : TestFunctionOn (m+1) (D.carrier : Set (Space (m+1))))
      (hφ : tsupport φ.1.toFun⊆(V : Set (Space (m+1)))∪(W : Set (Space (m+1)))) :
      B (cutoffH10 D.carrier.isOpen χ u) (testFunctionToH10 φ) =
        B u (cutoffH10 D.carrier.isOpen χ (testFunctionToH10 φ)) := by
    let φχ : TestFunctionOn (m+1) (D.carrier : Set (Space (m+1))) :=
      ⟨TestFunction.mul χ φ.1,tsupport_mul_subset_right.trans φ.2⟩
    have hL := matrix_form_eq_gradient_sum A
      (cutoffH10 D.carrier.isOpen χ u).val (testFunctionToH10 φ)
    have hR := matrix_form_eq_gradient_sum A u.val
      (cutoffH10 D.carrier.isOpen χ (testFunctionToH10 φ))
    have hT : (wkpGradientCLM (testFunctionToH10 φ).val :
        Space (m+1) → Space (m+1))
          =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
            gradient φ.1.toFun :=
      AnchoredBall.smoothGraph_gradient_ae (D.carrier : Set (Space (m+1)))
        φ.1.toFun φ.1.contDiff φ.1.hasCompactSupport
    have hTχ : (wkpGradientCLM
        (cutoffH10 D.carrier.isOpen χ (testFunctionToH10 φ)).val :
        Space (m+1) → Space (m+1))
          =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
            gradient φχ.1.toFun := by
      rw [cutoffH10_testFunction]
      exact AnchoredBall.smoothGraph_gradient_ae (D.carrier : Set (Space (m+1)))
        φχ.1.toFun φχ.1.contDiff φχ.1.hasCompactSupport
    have hAE :
        (fun x => ∑ i,∑ j,A i j x*
          (wkpGradientCLM (cutoffH10 D.carrier.isOpen χ u).val x) j*
            (wkpGradientCLM (testFunctionToH10 φ).val x) i)
          =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => ∑ i,∑ j,A i j x*(wkpGradientCLM u.val x) j*
          (wkpGradientCLM
            (cutoffH10 D.carrier.isOpen χ (testFunctionToH10 φ)).val x) i := by
      filter_upwards [hroom V hVD cV hχV u,hroom W hWD cW hχW u,
        hroom V hVD cV hχV (testFunctionToH10 φ),
        hroom W hWD cW hχW (testFunctionToH10 φ),hT,hTχ]
        with x huV huW htV htW htx htχx
      by_cases hxV : x∈V
      · rw [huV hxV,htV hxV]
        simp only [PiLp.smul_apply,smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      · by_cases hxW : x∈W
        · rw [huW hxW,htW hxW]
          simp only [PiLp.smul_apply,smul_eq_mul]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
        · let ψ : TestFunctionOn (m+1) (univ : Set (Space (m+1))) :=
            ⟨φ.1,subset_univ _⟩
          let ψχ : TestFunctionOn (m+1) (univ : Set (Space (m+1))) :=
            ⟨φχ.1,subset_univ _⟩
          have hx : x∉(V : Set (Space (m+1)))∪(W : Set (Space (m+1))) := by
            rintro (h|h)
            · exact hxV h
            · exact hxW h
          have hz := physicalSmoothTest_gradient_zero_off_support
            ((V : Set (Space (m+1)))∪(W : Set (Space (m+1)))) ψ hφ x hx
          have hzχ := physicalSmoothTest_gradient_zero_off_support
            ((V : Set (Space (m+1)))∪(W : Set (Space (m+1)))) ψχ
              (tsupport_mul_subset_right.trans hφ) x hx
          rw [htx,htχx,hz,hzχ]
          simp
    exact hL.2.trans ((integral_congr_ae hAE).trans hR.2.symm)
  let L := (B (cutoffH10 D.carrier.isOpen χ u)).comp
    (cutoffH10 D.carrier.isOpen σ)
  let R := (B u).comp ((cutoffH10 D.carrier.isOpen χ).comp
    (cutoffH10 D.carrier.isOpen σ))
  have hEq : (L : Wkp0SpaceOn (m+1) 1 (2 : ENNReal)
      (D.carrier : Set (Space (m+1))) → ℝ)=R :=
    denseRange_testFunctionToH10Linear.equalizer L.continuous R.continuous (by
      funext φ
      change B (cutoffH10 D.carrier.isOpen χ u)
        (cutoffH10 D.carrier.isOpen σ (testFunctionToH10 φ)) =
        B u (cutoffH10 D.carrier.isOpen χ
          (cutoffH10 D.carrier.isOpen σ (testFunctionToH10 φ)))
      have hcut := cutoffH10_testFunction D.carrier.isOpen σ φ
      simp only [hcut]
      exact ht
        (⟨TestFunction.mul σ φ.1,tsupport_mul_subset_right.trans φ.2⟩ :
          TestFunctionOn (m+1) (D.carrier : Set (Space (m+1))))
        (tsupport_mul_subset_left.trans hσ))
  exact congrFun hEq v

end WeightedCalderon.PhysicalExterior
