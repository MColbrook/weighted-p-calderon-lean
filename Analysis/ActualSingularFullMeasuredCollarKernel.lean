module
public import ActualSingularFullPhysicalSource
public import ActualSingularRegularH10Test
public import ActualCollarCutoffKernel
public import PhysicalEnlargedExteriorReadout
public import MatchedPhysicalCollarResidual
public import MatrixSameCutoffSymmetry

/-! ONE exact singular DATA G/M/L-derived enlarged H01 source has BOTH
the full original constrained finite-energy variational equation and the
actual matched homogeneous collar residual / jointly smooth symmetric
kernel. The global form source is selected FIRST; regular compact tests
are proved admissible and its own full form law derives homogeneity.
No equality of separately chosen existential witnesses is assumed.
The SAME Q retains the supported-exterior whole-H1 DATA readout.
Literal conductivity matching and the actual source/domain hypotheses
remain explicit; metric-volume conversion, positivity, inverse geometry
and original nonlinear regularity are not claimed.
Codex AI. Attributed actual completion, physical
trace/gluing/test recovery, tensor pairing, matrix inverse, H01 density
and homogeneous kernel proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]

theorem exists_actual_singular_full_measured_collar_kernel
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (hClosure : closure (D.carrier : Set (Space (m+1)))⊆Dhat.carrier)
    (hExterior : (O : Set (Space (m+1))) =
      (Dhat.carrier : Set (Space (m+1))) \ closure (D.carrier : Set (Space (m+1))))
    (hFront : frontier (O : Set (Space (m+1))) =
      frontier (D.carrier : Set (Space (m+1)))∪frontier (Dhat.carrier : Set (Space (m+1))))
    (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a x≠0)
    (U : Set (Space (m+1))) (hU : IsOpen U)
    (hΓU : frontier (D.carrier : Set (Space (m+1)))⊆U)
    (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
    (hCD : ∀ x∈(D.carrier : Set (Space (m+1)))∩U,∀ i j,
      C x i j=LinearizedLocal.coefficient p γ a i j x) :
    let A := w1MatrixBase (globalSmoothTensorGraph Dhat C hC 1)
    let S := frontier (Dhat.carrier : Set (Space (m+1)))
    let M := actualSingularInteriorSpace D hp γ a hγ ha
    let L := actualSingularExteriorInteriorLift D hp hp2 γ a hγ ha hne O S
    let hΓhatO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1))) := by
      rw [hFront]; exact subset_union_right
    let hODhat : (O : Set (Space (m+1)))⊆Dhat.carrier := by
      rw [hExterior]; exact sdiff_subset
    ∃ (G : (partialDirichletH1 O S) × M.toSubmodule →L[ℝ]
        HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
      (he : ∀ u z,restrictCLM O.isOpen.measurableSet
        (subset_univ (O : Set (Space (m+1)))) (G (u,z))=u.val),
      ∀ (bE : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (Space (m+1))))
        (hB : IsCoercive (exteriorMatrixForm O S bE))
        (hBSym : AESymmetricCoefficient bE)
        (hCO : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
          (O : Set (Space (m+1))),x∈U → bE i j x=C x i j),
        let Q := exteriorEnlargedH10Source Dhat O hΓhatO bE hB M.toSubmodule L G he
        (∀ F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))),
          (∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,a x=0 →
            wkpGradientCLM (Q F).val x=0) ∧
          Integrable (fun x => ⟪wkpGradientCLM (Q F).val x,
            fluxDerivative p (γ x) (a x) (wkpGradientCLM (Q F).val x)⟫_ℝ)
              (WeightedCalderon.WeakProblem.domainMeasure D.carrier)) ∧
        (∀ (F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))))
          (Φ : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat.carrier : Set (Space (m+1)))),
          (∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,a x=0 →
            wkpGradientCLM Φ.val x=0) →
          Integrable (fun x => ⟪wkpGradientCLM Φ.val x,
            fluxDerivative p (γ x) (a x) (wkpGradientCLM Φ.val x)⟫_ℝ)
              (WeightedCalderon.WeakProblem.domainMeasure D.carrier) →
          Integrable (fun x => ∑ i,∑ j,bE i j x*(wkpGradientCLM (Q F).val x) j*
            (wkpGradientCLM Φ.val x) i)
              (SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))) ∧
          Integrable (fun x => ⟪wkpGradientCLM (Q F).val x,
            fluxDerivative p (γ x) (a x) (wkpGradientCLM Φ.val x)⟫_ℝ)
              (WeightedCalderon.WeakProblem.domainMeasure D.carrier) ∧
          Integrable (fun x => F x*wkpBaseCoordinateCLM Φ.val x)
            (SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))) ∧
          (∫ x,∑ i,∑ j,bE i j x*(wkpGradientCLM (Q F).val x) j*
            (wkpGradientCLM Φ.val x) i
              ∂SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))) +
          (∫ x,⟪wkpGradientCLM (Q F).val x,
            fluxDerivative p (γ x) (a x) (wkpGradientCLM Φ.val x)⟫_ℝ
              ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier) =
          ∫ x,F x*wkpBaseCoordinateCLM Φ.val x
            ∂SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))) ∧
        ∃ (δ : ℝ) (W : Set (Space (m+1))) (hW : IsOpen W),
          0<δ ∧ frontier (D.carrier : Set (Space (m+1)))⊆W ∧
          W⊆U∩(Dhat.carrier : Set (Space (m+1))) ∧
          ∃ (α : ℝ) (hA : AEUniformlyElliptic A α),
          let R := matchedPhysicalSourceResidual (Nat.succ_pos m) Dhat.bounded A hA Q
        (∀ F H,⟪baseCoordCLM (R F),H⟫_ℝ = ⟪F,baseCoordCLM (R H)⟫_ℝ) ∧
        (∀ (F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))))
          (σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)),
          tsupport σ.toFun⊆W →
          ∀ v : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat.carrier : Set (Space (m+1))),
            variableCoeffForm (multiplicationCoefficientOperator A) (R F)
              (cutoffH10 Dhat.carrier.isOpen σ v)=0) ∧
        (∀ (J : Set (Space (m+1))) (hJ : MeasurableSet J),J⊆O →
          ∀ F : DerivLp (m+1) 2 J,
            restrictCLM O.isOpen.measurableSet hODhat
              (Q (sourceExtension (Dhat.carrier : Set (Space (m+1))) J hJ F)).val =
            (exteriorMatrixSource O (frontier (Dhat.carrier : Set (Space (m+1))))
              bE hB M.toSubmodule L
              (sourceExtension (O : Set (Space (m+1))) J hJ F)).1.val) ∧
        ∃ (η ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
          (V0 V1 : Set (Space (m+1))) (h0 : IsOpen V0) (h1 : IsOpen V1),
          frontier (D.carrier : Set (Space (m+1)))⊆V1 ∧ V1⊆V0 ∧ V0⊆W ∧
          tsupport η.toFun⊆W ∧ EqOn η.toFun (fun _ => 1) V0 ∧
          tsupport ψ.toFun⊆V0 ∧ EqOn ψ.toFun (fun _ => 1) V1 ∧
          (∀ x,0≤η.toFun x ∧ η.toFun x≤1) ∧
          (∀ x,0≤ψ.toFun x ∧ ψ.toFun x≤1) ∧
          ∃ K : Space (m+1) × Space (m+1) → ℝ,
            ContDiffOn ℝ ∞ K (closure (Dhat.carrier : Set (Space (m+1))) ×ˢ
              closure (Dhat.carrier : Set (Space (m+1)))) ∧
            (∀ x y,K (x,y)=K (y,x)) ∧
            ∀ F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))),
              (∀ x,Integrable (fun y => F y*K (x,y))
                (SobolevSpace.domainMeasure (m+1)
                  (Dhat.carrier : Set (Space (m+1))))) ∧
              (fun x => ∫ y,F y*K (x,y) ∂SobolevSpace.domainMeasure (m+1)
                (Dhat.carrier : Set (Space (m+1))))
                =ᵐ[SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))]
                  fun x => ψ.toFun x*baseCoordCLM (R (mulLpLeft
                    (testFunctionLpTop (Ω := (Dhat.carrier : Set (Space (m+1)))) ψ) F)) x := by
  dsimp only
  let A := w1MatrixBase (globalSmoothTensorGraph Dhat C hC 1)
  let S := frontier (Dhat.carrier : Set (Space (m+1)))
  let M := actualSingularInteriorSpace D hp γ a hγ ha
  let L := actualSingularExteriorInteriorLift D hp hp2 γ a hγ ha hne O S
  have hΓhatO : frontier (Dhat.carrier : Set (Space (m+1)))⊆
      frontier (O : Set (Space (m+1))) := by
    rw [hFront]; exact subset_union_right
  have hODhat : (O : Set (Space (m+1)))⊆Dhat.carrier := by
    rw [hExterior]; exact sdiff_subset
  have hDDhat : (D.carrier : Set (Space (m+1)))⊆Dhat.carrier :=
    subset_closure.trans hClosure
  obtain ⟨G,he,hFull⟩ := exists_actual_singular_full_physical_source
    D Dhat O hClosure hExterior hFront hp hp2 γ a hγ ha hne
  refine ⟨G,he,?_⟩
  intro bE hB hBSym hCO
  let Q := exteriorEnlargedH10Source Dhat O hΓhatO bE hB M.toSubmodule L G he
  have hf := hFull bE hB
  refine ⟨hf.1,hf.2,?_⟩
  obtain ⟨δ,V,hδ,hV,hΓV,hband,_χ,_hχV,_hone,_hwindow,_hid⟩ :=
    exists_singular_full_boundary_regular_cutoff D a ha hne
  let W := V∩(U∩(Dhat.carrier : Set (Space (m+1))))
  have hW : IsOpen W := hV.inter (hU.inter Dhat.carrier.isOpen)
  have hΓW : frontier (D.carrier : Set (Space (m+1)))⊆W :=
    fun x hx => ⟨hΓV hx,hΓU hx,hClosure (frontier_subset_closure hx)⟩
  have hWU : W⊆U∩(Dhat.carrier : Set (Space (m+1))) := inter_subset_right
  have hbandW : ∀ x∈(D.carrier : Set (Space (m+1)))∩W,δ≤‖a x‖ :=
    fun x hx => hband x ⟨hx.1,hx.2.1⟩
  obtain ⟨α,hA⟩ := globalSmoothTensorGraph_exists_uniformlyElliptic Dhat C hC 1
  change AEUniformlyElliptic A α at hA
  let R := matchedPhysicalSourceResidual (Nat.succ_pos m) Dhat.bounded A hA Q
  have hsym : ∀ F H,⟪baseCoordCLM (R F),H⟫_ℝ =
      ⟪F,baseCoordCLM (R H)⟫_ℝ := by
    apply matchedPhysicalSourceResidual_selfadjoint
      (Nat.succ_pos m) Dhat.bounded A hA
      (smoothTensor_native_matrix_symmetric Dhat C hC) Q
    intro F H
    exact exteriorEnlargedH10Source_selfadjoint Dhat O hΓhatO bE hB M.toSubmodule
      L G he (exteriorMatrixForm_symmetric O S bE hBSym) F H
  have hhom : ∀ (F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))))
      (σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)),
      tsupport σ.toFun⊆W →
      ∀ v : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat.carrier : Set (Space (m+1))),
        variableCoeffForm (multiplicationCoefficientOperator A) (R F)
          (cutoffH10 Dhat.carrier.isOpen σ v)=0 := by
    have hRep (i j : Fin (m+1)) :
        (A i j : Space (m+1) → ℝ)
          =ᵐ[SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))]
            fun x => C x i j := by
      exact globalSmoothTensorGraph_base_ae Dhat C hC 1 i j
    have hAD (i j : Fin (m+1)) :
        ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
          x∈W → A i j x=LinearizedLocal.coefficient p γ a i j x := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hDDhat (hRep i j),
        ae_restrict_mem (μ := (volume : Measure (Space (m+1))))
          D.carrier.isOpen.measurableSet] with x hx hxD hxW
      exact hx.trans (hCD x ⟨hxD,(hWU hxW).1⟩ i j)
    have hAO (i j : Fin (m+1)) :
        ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1))),
          x∈W → A i j x=bE i j x := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hODhat (hRep i j),hCO i j]
        with x hx hy hxW
      exact hx.trans (hy (hWU hxW).1).symm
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
        ⟨φ.1,hφ.trans (hWU.trans inter_subset_right)⟩
      let Φ := testFunctionToWkp0 (k := 1) (p := (2 : ENNReal)) φhat
      have hr := actual_singular_regular_H10_test D Dhat hDDhat hp hp2 γ a
        hγ ha δ hδ W hbandW φ hφ (hφ.trans (hWU.trans inter_subset_right))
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
      have hEq := (hf.2 F Φ hr.1 hr.2).2.2.2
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
      p γ a W (hWU.trans inter_subset_right) A hA bE hAD hAO Q hQlaw F σ hσ v
  refine ⟨δ,W,hW,hδ,hΓW,hWU,α,hA,hsym,hhom,?_,?_⟩
  · intro J hJ hJO F
    exact exteriorEnlargedH10Source_on_supported_exterior Dhat O hΓhatO hODhat
      bE hB M.toSubmodule L G he J hJ hJO F
  · exact exists_actual_whole_frontier_cutoff_residual_kernel
      D Dhat C hC R hsym W hW hΓW hhom

end WeightedCalderon.PhysicalExterior
