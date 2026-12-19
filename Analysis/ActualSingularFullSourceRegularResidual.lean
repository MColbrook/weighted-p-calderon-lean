module
public import ActualSingularRegularH10Test
public import MatchedPhysicalCollarResidual
public import MatrixSameCutoffSymmetry

/-! SAME arbitrary enlarged singular source: its literal FULL global constrained
H01 variational law implies the actual smooth-matrix residual equation on ANY
positive-gradient mixed interior/exterior room. Actual exterior coefficient
matching is explicit and is discharged by the selected collar geometry. The matching globally smooth SPD extension and
native uniform ellipticity are genuine mathematical data/conclusions. This is
the local analytic bridge used to extend the SELECTED coupled Green source
through the original regular component; no canonical-source substitution.
Codex AI; actual regular-test admissibility and
physical matrix-test/H01 density proofs by Codex AI
are reused with their existing attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]

theorem exists_actual_singular_full_source_residual_on_regular_room
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
    (hClosure : closure (D.carrier : Set (Space (m+1)))⊆Dhat.carrier)
    (hExterior : (O : Set (Space (m+1)))=
      (Dhat.carrier : Set (Space (m+1))) \ closure (D.carrier : Set (Space (m+1))))
    (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (bE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set (Space (m+1))))
    (Q : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat.carrier : Set (Space (m+1))))
    (hGlobal : ∀ (F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))))
      (Φ : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat.carrier : Set (Space (m+1)))),
      (∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,a x=0 →
        wkpGradientCLM Φ.val x=0) →
      Integrable (fun x => ⟪wkpGradientCLM Φ.val x,
        fluxDerivative p (γ x) (a x) (wkpGradientCLM Φ.val x)⟫_ℝ)
          (WeightedCalderon.WeakProblem.domainMeasure D.carrier) →
      (∫ x,∑ i,∑ j,bE i j x*(wkpGradientCLM (Q F).val x) j*
        (wkpGradientCLM Φ.val x) i
          ∂SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1))))+
      (∫ x,⟪wkpGradientCLM (Q F).val x,
        fluxDerivative p (γ x) (a x) (wkpGradientCLM Φ.val x)⟫_ℝ
          ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier)=
      ∫ x,F x*wkpBaseCoordinateCLM Φ.val x
        ∂SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1))))
    (W : Set (Space (m+1))) (hWDhat : W⊆Dhat.carrier)
    (δ : ℝ) (hδ : 0<δ)
    (hBand : ∀ x∈(D.carrier : Set (Space (m+1)))∩W,δ≤‖a x‖)
    (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
    (hMatch : ∀ x∈(D.carrier : Set (Space (m+1)))∩W,∀ i j,
      C x i j=LinearizedLocal.coefficient p γ a i j x)
    (hMatchExterior : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (O : Set (Space (m+1))),x∈W → C x i j=bE i j x) :
    let A := w1MatrixBase (globalSmoothTensorGraph Dhat C hC 1)
    ∃ (α : ℝ) (hA : AEUniformlyElliptic A α),
      ∀ (F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))))
        (σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)),tsupport σ.toFun⊆W →
        ∀ v : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat.carrier : Set (Space (m+1))),
          variableCoeffForm (multiplicationCoefficientOperator A)
            (matchedPhysicalSourceResidual (Nat.succ_pos m) Dhat.bounded A hA Q F)
            (cutoffH10 Dhat.carrier.isOpen σ v)=0 := by
  dsimp only
  let A := w1MatrixBase (globalSmoothTensorGraph Dhat C hC 1)
  have hDDhat : (D.carrier : Set (Space (m+1)))⊆Dhat.carrier :=
    subset_closure.trans hClosure
  have hODhat : (O : Set (Space (m+1)))⊆Dhat.carrier := by
    rw [hExterior];exact sdiff_subset
  obtain ⟨α,hA⟩ := globalSmoothTensorGraph_exists_uniformlyElliptic Dhat C hC 1
  change AEUniformlyElliptic A α at hA
  refine ⟨α,hA,?_⟩
  have hRep (i j : Fin (m+1)) :
      (A i j : Space (m+1)→ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))]
          fun x => C x i j :=
    globalSmoothTensorGraph_base_ae Dhat C hC 1 i j
  have hAD (i j : Fin (m+1)) :
      ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
        x∈W → A i j x=LinearizedLocal.coefficient p γ a i j x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hDDhat (hRep i j),
      ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hxD hxW
    exact hx.trans (hMatch x ⟨hxD,hxW⟩ i j)
  have hAO (i j : Fin (m+1)) :
      ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1))),
        x∈W → A i j x=bE i j x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hODhat (hRep i j),
      hMatchExterior i j] with x hx hy hxW
    exact hx.trans (hy hxW)
  have hQlaw (F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))))
      (φ : TestFunctionOn (m+1) (univ : Set (Space (m+1))))
      (hφ : tsupport φ.1.toFun⊆W) :
      (∫ x,∑ i,∑ j,bE i j x*(wkpGradientCLM (Q F).val x) j*
        (gradient φ.1.toFun x) i
          ∂SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))) +
      (∫ x,⟪wkpGradientCLM (Q F).val x,
        fluxDerivative p (γ x) (a x) (gradient φ.1.toFun x)⟫_ℝ
          ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier) =
      ∫ x,F x*φ.1.toFun x
        ∂SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1))) := by
    let φhat : TestFunctionOn (m+1) (Dhat.carrier : Set (Space (m+1))) :=
      ⟨φ.1,hφ.trans hWDhat⟩
    let Φ := testFunctionToWkp0 (k := 1) (p := (2 : ENNReal)) φhat
    have hr := actual_singular_regular_H10_test D Dhat hDDhat hp hp2 γ a
      hγ ha δ hδ W hBand φ hφ (hφ.trans hWDhat)
    have hg : (wkpGradientCLM Φ.val : Space (m+1) → Space (m+1))
        =ᵐ[SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))]
          gradient φ.1.toFun :=
      AnchoredBall.smoothGraph_gradient_ae (Dhat.carrier : Set (Space (m+1)))
        φ.1.toFun φ.1.contDiff φ.1.hasCompactSupport
    have hb : (wkpBaseCoordinateCLM Φ.val : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))]
          φ.1.toFun := by
      have h := testFunctionToWkp_coordinate_ae (k := 1) (p := (2 : ENNReal))
        φhat (baseIndex (m+1) 1)
      simpa only [Φ,φhat,testFunctionToWkp0,wkpBaseCoordinateCLM_apply,
        baseIndex_toList,PDE.iteratedPartialDeriv] using h
    have hEq := hGlobal F Φ hr.1 hr.2
    have hExt :
        (fun x => ∑ i,∑ j,bE i j x*(wkpGradientCLM (Q F).val x) j*
          (wkpGradientCLM Φ.val x) i)
          =ᵐ[SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))]
        fun x => ∑ i,∑ j,bE i j x*(wkpGradientCLM (Q F).val x) j*
          (gradient φ.1.toFun x) i := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hODhat hg] with x hx
      rw [hx]
    have hInt :
        (fun x => ⟪wkpGradientCLM (Q F).val x,
          fluxDerivative p (γ x) (a x) (wkpGradientCLM Φ.val x)⟫_ℝ)
          =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier]
        fun x => ⟪wkpGradientCLM (Q F).val x,
          fluxDerivative p (γ x) (a x) (gradient φ.1.toFun x)⟫_ℝ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hDDhat hg] with x hx
      rw [hx]
    have hLoad :
        (fun x => F x*wkpBaseCoordinateCLM Φ.val x)
          =ᵐ[SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))]
        fun x => F x*φ.1.toFun x := by
      filter_upwards [hb] with x hx
      rw [hx]
    rw [integral_congr_ae hExt,integral_congr_ae hInt,integral_congr_ae hLoad]
      at hEq
    exact hEq
  intro F σ hσ v
  exact matchedPhysicalSourceResidual_homogeneous_collar D Dhat O hClosure hExterior
    p γ a W hWDhat A hA bE hAD hAO Q hQlaw F σ hσ v

end WeightedCalderon.PhysicalExterior
