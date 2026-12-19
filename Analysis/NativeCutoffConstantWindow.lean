module
public import NativeMatrixGradientForm
public import PhysicalH10ResidualDensity
public import PhysicalInterfaceIntegralSplit
public import PDE.Spaces.Sobolev.GraphSpace.Local.Restriction

/-! Genuine constant-room locality of a native H01 cutoff, including
the ENTIRE weak derivative graph. Base multiplication and uniqueness
of actual weak derivatives prove the graph identity; no commutator
term is discarded. The literal matrix integral and real H01 test
density then prove local weak-form locality for ALL cutoff H01 tests.
Codex AI; attributed physical scalar restriction
and pinned PDEAtlas cutoff/graph uniqueness/density proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem cutoffH10_restrict_const
    (D : SmoothBoundedDomain (m+1)) (W : Opens (Space (m+1)))
    (hWD : (W : Set (Space (m+1)))⊆D.carrier)
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (c : ℝ)
    (hχ : EqOn χ.toFun (fun _ => c) (W : Set (Space (m+1))))
    (u : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1)))) :
    restrictCLM W.isOpen.measurableSet hWD (cutoffH10 D.carrier.isOpen χ u).val =
      c • restrictCLM W.isOpen.measurableSet hWD u.val := by
  apply wkpBaseCoordinateCLM_injective W.isOpen
  rw [map_smul]
  apply Lp.ext
  have hl := restrictCLM_apply_ae W.isOpen.measurableSet hWD
    (cutoffH10 D.carrier.isOpen χ u).val (baseIndex (m+1) 1)
  have hr := restrictCLM_apply_ae W.isOpen.measurableSet hWD
    u.val (baseIndex (m+1) 1)
  have hc := ae_restrict_of_ae_restrict_of_subset hWD
    (cutoffCLM_base_apply_ae χ u.val)
  have hs := Lp.coeFn_smul c (wkpBaseCoordinateCLM
    (restrictCLM W.isOpen.measurableSet hWD u.val))
  have hm := ae_restrict_mem (μ := (volume : Measure (Space (m+1))))
    W.isOpen.measurableSet
  filter_upwards [hl,hr,hc,hs,hm] with x hlx hrx hcx hsx hx
  change wkpBaseCoordinateCLM
    (restrictCLM W.isOpen.measurableSet hWD (cutoffH10 D.carrier.isOpen χ u).val) x =
      wkpBaseCoordinateCLM (cutoffH10 D.carrier.isOpen χ u).val x at hlx
  change wkpBaseCoordinateCLM
    (restrictCLM W.isOpen.measurableSet hWD u.val) x =
      wkpBaseCoordinateCLM u.val x at hrx
  change wkpBaseCoordinateCLM (cutoffH10 D.carrier.isOpen χ u).val x =
    χ.toFun x*wkpBaseCoordinateCLM u.val x at hcx
  change (c • wkpBaseCoordinateCLM
    (restrictCLM W.isOpen.measurableSet hWD u.val)) x =
      c*wkpBaseCoordinateCLM (restrictCLM W.isOpen.measurableSet hWD u.val) x at hsx
  change wkpBaseCoordinateCLM
    (restrictCLM W.isOpen.measurableSet hWD (cutoffH10 D.carrier.isOpen χ u).val) x =
      (c • wkpBaseCoordinateCLM
        (restrictCLM W.isOpen.measurableSet hWD u.val)) x
  rw [hlx,hcx,hχ hx,hsx,hrx]

theorem cutoffH10_gradient_const
    (D : SmoothBoundedDomain (m+1)) (W : Opens (Space (m+1)))
    (hWD : (W : Set (Space (m+1)))⊆D.carrier)
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (c : ℝ)
    (hχ : EqOn χ.toFun (fun _ => c) (W : Set (Space (m+1))))
    (u : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1)))) :
    (wkpGradientCLM (cutoffH10 D.carrier.isOpen χ u).val :
      Space (m+1) → Space (m+1))
        =ᵐ[SobolevSpace.domainMeasure (m+1) (W : Set (Space (m+1)))]
          fun x => c • wkpGradientCLM u.val x := by
  have hr := cutoffH10_restrict_const D W hWD χ c hχ u
  have hl := wkpGradientCLM_restrictCLM_ae W.isOpen.measurableSet hWD
    (cutoffH10 D.carrier.isOpen χ u).val
  have hu := wkpGradientCLM_restrictCLM_ae W.isOpen.measurableSet hWD u.val
  rw [hr,map_smul] at hl
  have hs := Lp.coeFn_smul c (wkpGradientCLM
    (restrictCLM W.isOpen.measurableSet hWD u.val))
  filter_upwards [hl,hu,hs] with x hlx hux hsx
  exact hlx.symm.trans (hsx.trans (congrArg (fun z : Space (m+1) => c • z) hux))

theorem matrix_form_cutoff_on_constant_window
    (D : SmoothBoundedDomain (m+1)) (W : Opens (Space (m+1)))
    (hWD : (W : Set (Space (m+1)))⊆D.carrier)
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞
      (D.carrier : Set (Space (m+1))))
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (c : ℝ)
    (hχ : EqOn χ.toFun (fun _ => c) (W : Set (Space (m+1))))
    (u : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hσ : tsupport σ.toFun⊆(W : Set (Space (m+1))))
    (v : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1)))) :
    variableCoeffForm (multiplicationCoefficientOperator A)
      (cutoffH10 D.carrier.isOpen χ u) (cutoffH10 D.carrier.isOpen σ v) =
      c*variableCoeffForm (multiplicationCoefficientOperator A)
        u (cutoffH10 D.carrier.isOpen σ v) := by
  let B := variableCoeffForm (multiplicationCoefficientOperator A)
  have hg := cutoffH10_gradient_const D W hWD χ c hχ u
  have hgCond : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))),x∈W →
        wkpGradientCLM (cutoffH10 D.carrier.isOpen χ u).val x =
          c • wkpGradientCLM u.val x := by
    apply (ae_restrict_iff' W.isOpen.measurableSet).mp
    have hh : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
        (W : Set (Space (m+1))),
        wkpGradientCLM (cutoffH10 D.carrier.isOpen χ u).val x =
          c • wkpGradientCLM u.val x := by
      filter_upwards [hg] with x hx
      exact hx
    simpa only [SobolevSpace.domainMeasure,
      Measure.restrict_restrict W.isOpen.measurableSet,inter_eq_left.mpr hWD] using hh
  have hgc : (wkpGradientCLM (c • u).val : Space (m+1) → Space (m+1))
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => c • wkpGradientCLM u.val x := by
    change (wkpGradientCLM (c • u.val) : Space (m+1) → Space (m+1)) =ᵐ[_] _
    rw [map_smul]
    exact Lp.coeFn_smul c (wkpGradientCLM u.val)
  have ht (φ : TestFunctionOn (m+1) (D.carrier : Set (Space (m+1))))
      (hφ : tsupport φ.1.toFun⊆(W : Set (Space (m+1)))) :
      B (cutoffH10 D.carrier.isOpen χ u) (testFunctionToH10 φ) =
        B (c • u) (testFunctionToH10 φ) := by
    have hL := matrix_form_eq_gradient_sum A
      (cutoffH10 D.carrier.isOpen χ u).val (testFunctionToH10 φ)
    have hR := matrix_form_eq_gradient_sum A (c • u).val (testFunctionToH10 φ)
    have hT : (wkpGradientCLM (testFunctionToH10 φ).val :
        Space (m+1) → Space (m+1))
          =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
            gradient φ.1.toFun :=
      AnchoredBall.smoothGraph_gradient_ae (D.carrier : Set (Space (m+1)))
        φ.1.toFun φ.1.contDiff φ.1.hasCompactSupport
    have hAE :
        (fun x => ∑ i,∑ j,A i j x*
          (wkpGradientCLM (cutoffH10 D.carrier.isOpen χ u).val x) j*
            (wkpGradientCLM (testFunctionToH10 φ).val x) i)
          =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => ∑ i,∑ j,A i j x*
          (wkpGradientCLM (c • u).val x) j*
            (wkpGradientCLM (testFunctionToH10 φ).val x) i := by
      filter_upwards [hgCond,hgc,hT] with x hc hs ht
      by_cases hx : x∈W
      · rw [hc hx,hs]
      · let ψ : TestFunctionOn (m+1) (univ : Set (Space (m+1))) :=
          ⟨φ.1,subset_univ _⟩
        have hz := physicalSmoothTest_gradient_zero_off_support
          (W : Set (Space (m+1))) ψ hφ x hx
        rw [ht,hz]
        simp
    exact hL.2.trans ((integral_congr_ae hAE).trans hR.2.symm)
  have hEq := cutoffH10_form_eq_of_tests D.carrier.isOpen B
    (cutoffH10 D.carrier.isOpen χ u) (c • u)
      (W : Set (Space (m+1))) σ hσ ht v
  exact hEq.trans (by
    rw [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul])

end WeightedCalderon.PhysicalExterior
