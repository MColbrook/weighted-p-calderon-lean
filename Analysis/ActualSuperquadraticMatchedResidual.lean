module
public import ActualSuperquadraticEnlargedWeakSource
public import PhysicalEnlargedExteriorReadout
public import MatchedPhysicalCollarResidual
public import MatrixSameCutoffSymmetry

/-! Actual measured-source homogeneous residual. The source is EXPLICITLY
the canonical enlarged H01 readout of the real completed DATA M/L full-pair
solve using the constructed physical G. Its supported-exterior WHOLE H1
response is retained as the exact prior DATA-compared exterior source.
Subtracting the genuine native SPD matrix inverse gives actual symmetry
and homogeneity against ALL cut-off H01 tests. Ellipticity and symmetry
of the comparison matrix are derived from its global smooth SPD field.
Literal interior/exterior coefficient matching on U is explicit; original
nonlinear regularity and metric-to-conductivity matching are not assumed
to have been solved. No source/readout/residual/Green certificate is input.
Codex AI; attributed actual completion, physical
gluing/trace, native matrix inverse, test density and SPD proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]

theorem exists_actual_superquadratic_matched_collar_residual
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (hClosure : closure (D.carrier : Set (Space (m+1)))⊆Dhat.carrier)
    (hExterior : (O : Set (Space (m+1))) =
      (Dhat.carrier : Set (Space (m+1))) \ closure (D.carrier : Set (Space (m+1))))
    (hFront : frontier (O : Set (Space (m+1))) =
      frontier (D.carrier : Set (Space (m+1))) ∪
        frontier (Dhat.carrier : Set (Space (m+1))))
    (hp : 2<p) (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a x≠0)
    (U : Set (Space (m+1))) (hU : IsOpen U)
    (hΓU : frontier (D.carrier : Set (Space (m+1)))⊆U)
    (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
    (hCD : ∀ x∈(D.carrier : Set (Space (m+1)))∩U,∀ i j,
      C x i j=LinearizedLocal.coefficient p γ a i j x)
    (bE : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (Space (m+1))))
    (hB : IsCoercive
      (exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) bE))
    (hBSym : AESymmetricCoefficient bE)
    (hCO : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (O : Set (Space (m+1))),x∈U → bE i j x=C x i j) :
    let A := w1MatrixBase (globalSmoothTensorGraph Dhat C hC 1)
    let M := actualSuperquadraticInteriorSpace D hp γ a hγ ha
    let L := actualSuperquadraticExteriorInteriorLift D hp γ a hγ ha O
      (frontier (Dhat.carrier : Set (Space (m+1))))
    let hΓhatO : frontier (Dhat.carrier : Set (Space (m+1)))⊆
        frontier (O : Set (Space (m+1))) := by
      rw [hFront]; exact subset_union_right
    let hODhat : (O : Set (Space (m+1)))⊆Dhat.carrier := by
      rw [hExterior]; exact sdiff_subset
    ∃ (δ : ℝ) (W : Set (Space (m+1))) (hW : IsOpen W),
      0<δ ∧ frontier (D.carrier : Set (Space (m+1)))⊆W ∧
      W⊆U∩(Dhat.carrier : Set (Space (m+1))) ∧
      ∃ (G : (partialDirichletH1 O
          (frontier (Dhat.carrier : Set (Space (m+1))))) × M.toSubmodule →L[ℝ]
            HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
        (he : ∀ u z,restrictCLM O.isOpen.measurableSet
          (subset_univ (O : Set (Space (m+1)))) (G (u,z))=u.val)
        (α : ℝ) (hA : AEUniformlyElliptic A α),
        let Q := exteriorEnlargedH10Source Dhat O hΓhatO bE hB M.toSubmodule L G he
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
              (sourceExtension (O : Set (Space (m+1))) J hJ F)).1.val) := by
  dsimp only
  let A := w1MatrixBase (globalSmoothTensorGraph Dhat C hC 1)
  let M := actualSuperquadraticInteriorSpace D hp γ a hγ ha
  let S := frontier (Dhat.carrier : Set (Space (m+1)))
  let L := actualSuperquadraticExteriorInteriorLift D hp γ a hγ ha O S
  have hΓhatO : frontier (Dhat.carrier : Set (Space (m+1)))⊆
      frontier (O : Set (Space (m+1))) := by
    rw [hFront]; exact subset_union_right
  have hODhat : (O : Set (Space (m+1)))⊆Dhat.carrier := by
    rw [hExterior]; exact sdiff_subset
  have hDDhat : (D.carrier : Set (Space (m+1)))⊆Dhat.carrier :=
    subset_closure.trans hClosure
  obtain ⟨δ,W,hW,hδ,hΓW,hWU,_hband,G,he,_hGweight,hEq⟩ :=
    exists_actual_superquadratic_enlarged_weak_source D Dhat O hClosure hExterior
      hFront hp γ a hγ ha hne U hU hΓU
  obtain ⟨α,hA⟩ := globalSmoothTensorGraph_exists_uniformlyElliptic Dhat C hC 1
  change AEUniformlyElliptic A α at hA
  let Q := exteriorEnlargedH10Source Dhat O hΓhatO bE hB M.toSubmodule L G he
  refine ⟨δ,W,hW,hδ,hΓW,hWU,G,he,α,hA,?_,?_,?_⟩
  · apply matchedPhysicalSourceResidual_selfadjoint
      (Nat.succ_pos m) Dhat.bounded A hA
      (smoothTensor_native_matrix_symmetric Dhat C hC) Q
    intro F H
    exact exteriorEnlargedH10Source_selfadjoint Dhat O hΓhatO bE hB M.toSubmodule
      L G he (exteriorMatrixForm_symmetric O S bE hBSym) F H
  · have hRep (i j : Fin (m+1)) :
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
      have hE := (hEq bE hB F φ hφ).2.2
      let state := exteriorFullWindowSource O Dhat.carrier S bE hB M.toSubmodule L G F
      let P := G state
      have hGrad := exteriorEnlargedH10Source_gradient_ae Dhat O hΓhatO bE hB
        M.toSubmodule L G he F
      have hiAE :
          (fun x => ⟪wkpGradientCLM P x,
            fluxDerivative p (γ x) (a x) (gradient φ.1.toFun x)⟫_ℝ)
            =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier]
          fun x => ⟪wkpGradientCLM (Q F).val x,
            fluxDerivative p (γ x) (a x) (gradient φ.1.toFun x)⟫_ℝ := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hDDhat hGrad] with x hx
        rw [hx]
      have heAE :
          (fun x => ∑ i,∑ j,bE i j x*(wkpGradientCLM P x) j*
            (gradient φ.1.toFun x) i)
            =ᵐ[SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))]
          fun x => ∑ i,∑ j,bE i j x*(wkpGradientCLM (Q F).val x) j*
            (gradient φ.1.toFun x) i := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hODhat hGrad] with x hx
        rw [hx]
      rw [integral_congr_ae hiAE,integral_congr_ae heAE] at hE
      exact hE
    intro F σ hσ v
    exact matchedPhysicalSourceResidual_homogeneous_collar D Dhat O hClosure hExterior
      p γ a W (hWU.trans inter_subset_right) A hA bE hAD hAO Q hQlaw F σ hσ v
  · intro J hJ hJO F
    exact exteriorEnlargedH10Source_on_supported_exterior Dhat O hΓhatO hODhat
      bE hB M.toSubmodule L G he J hJ hJO F

end WeightedCalderon.PhysicalExterior
