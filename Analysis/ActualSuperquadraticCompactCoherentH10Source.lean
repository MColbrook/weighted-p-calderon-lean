module
public import ActualSuperquadraticCompactCoherentEnvelopeWeakSource
public import PhysicalEnlargedH10Source
/-! ANY compact accessible K containing the whole frontier admits ONE genuine coupled G before ALL exterior forms and loads. Its actual H01 source is the exact BOTH-coordinate full-energy solve, with EVERY true regular observation retained and the literal original mixed weak equation on the whole K window. Codex AI; attributed actual completion, compact interface, zero outer trace and H01 graph packaging proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open EllipticPdes SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem WeightedCalderon.ExteriorHilbert
open WeightedCalderon.Accessibility WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]

theorem exists_actual_superquadratic_compact_coherent_enlarged_H10_source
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
    (K : Set (Space (m+1))) (hK : IsCompact K)
    (hΓK : frontier (D.carrier : Set (Space (m+1)))⊆K)
    (hKA : K⊆exteriorAccessible D.carrier a)
    (hKU : K⊆U) (hKhat : K⊆Dhat.carrier) :
    let S := frontier (Dhat.carrier : Set (Space (m+1)))
    let M := actualSuperquadraticInteriorSpace D hp γ a hγ ha
    let b := actualContinuousSourceBounds D p γ a hγ ha
    let e := testEmbedding D b.upper hp b.upper_nonneg γ a
      b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp
    let L := actualSuperquadraticExteriorInteriorLift D hp γ a hγ ha O S
    ∃ (δ : ℝ) (W : Set (Space (m+1))) (hW : IsOpen W),
      0<δ ∧ K⊆W ∧ frontier (D.carrier : Set (Space (m+1)))⊆W ∧
      IsCompact (closure W) ∧ closure W⊆exteriorAccessible D.carrier a ∧
      W⊆U∩(Dhat.carrier : Set (Space (m+1))) ∧
      (∀ x∈(D.carrier : Set (Space (m+1)))∩W,δ≤‖a x‖) ∧
      ∃ G : (partialDirichletH1 O S × M.toSubmodule) →L[ℝ]
          HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))),
        ∃ hG : ∀ (u : partialDirichletH1 O S) (z : M.toSubmodule),
          restrictCLM O.isOpen.measurableSet
            (subset_univ (O : Set (Space (m+1)))) (G (u,z))=u.val,
        (∀ (u : partialDirichletH1 O S) (z : M.toSubmodule),
          (fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM (G (u,z)) x))
            =ᵐ[volume.restrict ((D.carrier : Set (Space (m+1)))∩W)]
              fun x => actualSuperquadraticBoundaryLift D hp γ a hγ ha
                (exteriorInnerTrace D O S u) x+z.val x) ∧
        (∀ (Q : Opens (Space (m+1))) (hQD : (Q : Set (Space (m+1)))⊆D.carrier)
          (hQW : (Q : Set (Space (m+1)))⊆W)
          (J : M.toSubmodule→L[ℝ] HkSpaceOn (m+1) 1 (Q : Set (Space (m+1)))),
          (∀ φ : SmoothTest D.carrier,J (e φ)=testRestriction D (Q : Set (Space (m+1))) Q.isOpen φ) →
          ∀ (u : partialDirichletH1 O S) (z : M.toSubmodule),
            restrictCLM Q.isOpen.measurableSet
              (subset_univ (Q : Set (Space (m+1)))) (G (u,z))=
            physicalRegularInteriorPairReadout D O Q S hQD M.toSubmodule J (u,z)) ∧
      ∀ (bE : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (Space (m+1))))
        (hB : IsCoercive
          (exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) bE)),
        let hΓhatO : frontier (Dhat.carrier : Set (Space (m+1)))⊆
            frontier (O : Set (Space (m+1))) := by
          rw [hFront]
          exact subset_union_right
        let Q := exteriorEnlargedH10Source Dhat O hΓhatO bE hB M.toSubmodule L G hG;

          ((∀ u v : partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1)))),
              exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) bE u v =
                exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) bE v u) →
            ∀ F H,⟪wkpBaseCoordinateCLM (Q F).val,H⟫_ℝ =
              ⟪F,wkpBaseCoordinateCLM (Q H).val⟫_ℝ) ∧
          ∀ (F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))))
            (φ : TestFunctionOn (m+1) (univ : Set (Space (m+1)))),
            tsupport φ.1.toFun⊆W →
            Integrable (fun x => ⟪wkpGradientCLM (Q F).val x,
              fluxDerivative p (γ x) (a x) (gradient φ.1.toFun x)⟫_ℝ)
              (WeightedCalderon.WeakProblem.domainMeasure D.carrier) ∧
            Integrable (fun x => F x*φ.1.toFun x)
              (SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))) ∧
            (∫ x,∑ i,∑ j,bE i j x*(wkpGradientCLM (Q F).val x) j*
              (gradient φ.1.toFun x) i
                ∂SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))) +
            (∫ x,⟪wkpGradientCLM (Q F).val x,
              fluxDerivative p (γ x) (a x) (gradient φ.1.toFun x)⟫_ℝ
                ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier) =
            ∫ x,F x*φ.1.toFun x
              ∂SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1))) := by
  dsimp only
  obtain ⟨δ,W,hW,hδ,hKW,hΓW,hWc,hWA,hWU,hband,G,hG,hGweight,hRead,hEq⟩ :=
    exists_actual_superquadratic_compact_coherent_envelope_weak_source
      D Dhat O hClosure hExterior hFront hp γ a hγ ha hne
        U hU K hK hΓK hKA hKU hKhat
  refine ⟨δ,W,hW,hδ,hKW,hΓW,hWc,hWA,hWU,hband,G,hG,hGweight,hRead,?_⟩
  intro bE hB
  let S := frontier (Dhat.carrier : Set (Space (m+1)))
  let M := actualSuperquadraticInteriorSpace D hp γ a hγ ha
  let L := actualSuperquadraticExteriorInteriorLift D hp γ a hγ ha O S
  have hΓhatO : frontier (Dhat.carrier : Set (Space (m+1)))⊆
      frontier (O : Set (Space (m+1))) := by
    rw [hFront]
    exact subset_union_right
  let Q := exteriorEnlargedH10Source Dhat O hΓhatO bE hB M.toSubmodule L G hG
  refine ⟨?_,?_⟩
  · intro hsym F H
    exact exteriorEnlargedH10Source_selfadjoint Dhat O hΓhatO bE hB
      M.toSubmodule L G hG hsym F H
  · intro F φ hφ
    obtain ⟨hInt,hLoad,hE⟩ := hEq bE hB F φ hφ
    let state := exteriorFullWindowSource O Dhat.carrier S bE hB M.toSubmodule L G F
    let P := G state
    have hGrad := exteriorEnlargedH10Source_gradient_ae Dhat O hΓhatO bE hB
      M.toSubmodule L G hG F
    have hDDhat : (D.carrier : Set (Space (m+1)))⊆Dhat.carrier :=
      subset_closure.trans hClosure
    have hODhat : (O : Set (Space (m+1)))⊆Dhat.carrier := by
      rw [hExterior]
      exact sdiff_subset
    have hD := ae_restrict_of_ae_restrict_of_subset hDDhat hGrad
    have hO := ae_restrict_of_ae_restrict_of_subset hODhat hGrad
    have hiAE :
        (fun x => ⟪wkpGradientCLM P x,
          fluxDerivative p (γ x) (a x) (gradient φ.1.toFun x)⟫_ℝ)
          =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier]
        fun x => ⟪wkpGradientCLM (Q F).val x,
          fluxDerivative p (γ x) (a x) (gradient φ.1.toFun x)⟫_ℝ := by
      filter_upwards [hD] with x hx
      rw [hx]
    have heAE :
        (fun x => ∑ i,∑ j,bE i j x*(wkpGradientCLM P x) j*
          (gradient φ.1.toFun x) i)
          =ᵐ[SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))]
        fun x => ∑ i,∑ j,bE i j x*(wkpGradientCLM (Q F).val x) j*
          (gradient φ.1.toFun x) i := by
      filter_upwards [hO] with x hx
      rw [hx]
    have hiEq := integral_congr_ae hiAE
    have heEq := integral_congr_ae heAE
    rw [hiEq,heEq] at hE
    exact ⟨hInt.congr hiAE,hLoad,hE⟩

end WeightedCalderon.PhysicalExterior
