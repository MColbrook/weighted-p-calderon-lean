module
public import ActualPairedSuperquadraticMetricL2Source
public import ActualSingularCanonicalWholeExteriorGreenPotentials
public import GenericPairedBoundaryPatchedGreenCovariance
import Mathlib.Tactic
/-! ORIGINAL actual quadratic DATA compare the WHOLE exterior H1 graphs of
two SAME selected enlarged H01 sources on different physical exterior rooms.
The actual G_i/M_i/L_i, ALL-state weighted gradients and actual source extensions remain EXPLICIT. The
metric-L2 T/N_i are constructed and fixed before ALL loads, and each selected
G_i's true exterior graph is used without substituting a local inverse.
This auxiliary adapter retains actual gluing G_i/he_i; the real measured
Green factories construct these witnesses in the final source assembly.
Codex AI; attributed actual DATA/metric-source
comparison and genuine enlarged H01 supported-source reading reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ExteriorHilbert WeightedCalderon.SuperquadraticSource
open SobolevSpace.WeakChangeOfVariables
open WeightedCalderon.ConductivityMetric WeightedCalderon.Accessibility
open WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ}
variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)] [NeZero (m+1)]

theorem exists_actual_singular_paired_whole_exterior_green_kernels_with_canonical_potentials
    (D Dhat₁ Dhat₂ : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ₁ γ₂ : Space (m+1)→ℝ) (a₁ a₂ : Space (m+1)→Space (m+1))
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁)
    (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (hne₁ : ∀ x ∈ frontier (D.carrier : Set (Space (m+1))),a₁ x ≠ 0)
    (hne₂ : ∀ x ∈ frontier (D.carrier : Set (Space (m+1))),a₂ x ≠ 0)
    (hDATA : SingularSource.actualSingularDataForm D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁=
      SingularSource.actualSingularDataForm D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂)
    (E : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.source]
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.target]
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (hΓhat₁ : frontier (Dhat₁.carrier : Set (Space (m+1)))⊆frontier E.source)
    (hΓhat₂ : frontier (Dhat₂.carrier : Set (Space (m+1)))⊆frontier E.target)
    (hO₁ : E.source⊆Dhat₁.carrier) (hO₂ : E.target⊆Dhat₂.carrier)
    (hΓS : frontier (D.carrier : Set (Space (m+1)))⊆frontier E.source)
    (hΓT : frontier (D.carrier : Set (Space (m+1)))⊆frontier E.target)
    (hFix : EqOn E id (frontier (D.carrier : Set (Space (m+1)))))
    (J : partialDirichletH1 ⟨E.target,E.open_target⟩ (frontier (Dhat₂.carrier : Set (Space (m+1)))) ≃L[ℝ]
      partialDirichletH1 ⟨E.source,E.open_source⟩ (frontier (Dhat₁.carrier : Set (Space (m+1)))))
    (hJ : ∀ u,(J u : H1SpaceOn (m+1) E.source)=
      boundedW1pPullbackCLM (hE.of_le (by simp)) (hEi.of_le (by simp)) hTarget u.val)
    (g₁ g₂ : MetricField (m+1))
    (hg₁ : SmoothMetric univ g₁) (hg₂ : SmoothMetric univ g₂)
    (hMetric : EqOn g₁ (pullbackMetric g₂ E) E.source)
    (A₁ : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ E.source)
    (A₂ : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ E.target)
    (hRep₁ : ∀ i j,(A₁ i j : Space (m+1)→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) E.source] (fun x => divergenceCoeff g₁ x i j))
    (hRep₂ : ∀ i j,(A₂ i j : Space (m+1)→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) E.target] (fun x => divergenceCoeff g₂ x i j))
    (hB₁ : IsCoercive (exteriorMatrixForm ⟨E.source,E.open_source⟩ (frontier (Dhat₁.carrier : Set (Space (m+1)))) A₁))

    (hB₂ : IsCoercive (exteriorMatrixForm ⟨E.target,E.open_target⟩
      (frontier (Dhat₂.carrier : Set (Space (m+1)))) A₂))
    (hBsym₁ : ∀ u v,exteriorMatrixForm ⟨E.source,E.open_source⟩
      (frontier (Dhat₁.carrier : Set (Space (m+1)))) A₁ u v =
      exteriorMatrixForm ⟨E.source,E.open_source⟩
        (frontier (Dhat₁.carrier : Set (Space (m+1)))) A₁ v u)
    (hBsym₂ : ∀ u v,exteriorMatrixForm ⟨E.target,E.open_target⟩
      (frontier (Dhat₂.carrier : Set (Space (m+1)))) A₂ u v =
      exteriorMatrixForm ⟨E.target,E.open_target⟩
        (frontier (Dhat₂.carrier : Set (Space (m+1)))) A₂ v u)
    (hn : 3 ≤ m+1)
    (hClosure₁ : closure (D.carrier : Set (Space (m+1))) ⊆ Dhat₁.carrier)
    (hClosure₂ : closure (D.carrier : Set (Space (m+1))) ⊆ Dhat₂.carrier)
    (hExterior₁ : E.source = (Dhat₁.carrier : Set (Space (m+1))) \ closure D.carrier)
    (hExterior₂ : E.target = (Dhat₂.carrier : Set (Space (m+1))) \ closure D.carrier)
    (hFront₁ : frontier E.source = frontier (D.carrier : Set (Space (m+1))) ∪
      frontier (Dhat₁.carrier : Set (Space (m+1))))
    (hFront₂ : frontier E.target = frontier (D.carrier : Set (Space (m+1))) ∪
      frontier (Dhat₂.carrier : Set (Space (m+1))))
    (haR₁ : ContDiffOn ℝ ∞ a₁ (boundaryJoinedRegular D.carrier a₁
      (frontier (D.carrier : Set (Space (m+1))))))
    (haR₂ : ContDiffOn ℝ ∞ a₂ (boundaryJoinedRegular D.carrier a₂
      (frontier (D.carrier : Set (Space (m+1))))))
    (N₁ N₂ : Set (Space (m+1))) (hN₁ : IsOpen N₁) (hN₂ : IsOpen N₂)
    (hΓN₁ : frontier (D.carrier : Set (Space (m+1))) ⊆ N₁)
    (hΓN₂ : frontier (D.carrier : Set (Space (m+1))) ⊆ N₂)
    (hON₁ : E.source ⊆ N₁) (hON₂ : E.target ⊆ N₂)
    (hMatch₁ : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ N₁,∀ i j,
      divergenceCoeff g₁ x i j=LinearizedLocal.coefficient p γ₁ a₁ i j x)
    (hMatch₂ : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ N₂,∀ i j,
      divergenceCoeff g₂ x i j=LinearizedLocal.coefficient p γ₂ a₂ i j x) :
    let S₁ := frontier (Dhat₁.carrier : Set (Space (m+1)))
    let S₂ := frontier (Dhat₂.carrier : Set (Space (m+1)))
    let M₁ := actualSingularInteriorSpace D hp γ₁ a₁ hγ₁ ha₁
    let M₂ := actualSingularInteriorSpace D hp γ₂ a₂ hγ₂ ha₂
    let L₁ := actualSingularExteriorInteriorLift D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁
      ⟨E.source,E.open_source⟩ S₁
    let L₂ := actualSingularExteriorInteriorLift D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂
      ⟨E.target,E.open_target⟩ S₂
    ∃ (Z₁ : (partialDirichletH1 ⟨E.source,E.open_source⟩ S₁ × M₁.toSubmodule) →L[ℝ]
        HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
      (he₁ : ∀ u z,restrictCLM E.open_source.measurableSet (subset_univ E.source)
        (Z₁ (u,z))=u.val)
      (Z₂ : (partialDirichletH1 ⟨E.target,E.open_target⟩ S₂ × M₂.toSubmodule) →L[ℝ]
        HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
      (he₂ : ∀ u z,restrictCLM E.open_target.measurableSet (subset_univ E.target)
        (Z₂ (u,z))=u.val),
      let Q₁ := exteriorEnlargedH10Source Dhat₁ ⟨E.source,E.open_source⟩ hΓhat₁
        A₁ hB₁ M₁.toSubmodule L₁ Z₁ he₁
      let Q₂ := exteriorEnlargedH10Source Dhat₂ ⟨E.target,E.open_target⟩ hΓhat₂
        A₂ hB₂ M₂.toSubmodule L₂ Z₂ he₂
      (∀ u z,
        (fun x => tensorSqrt p (γ₁ x) (a₁ x) (wkpGradientCLM (Z₁ (u,z)) x))
          =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier]
            ((L₁ u+z.val : Lp (Space (m+1)) 2
              (WeightedCalderon.WeakProblem.domainMeasure D.carrier)) :
                Space (m+1)→Space (m+1))) ∧
      (∀ u z,
        (fun x => tensorSqrt p (γ₂ x) (a₂ x) (wkpGradientCLM (Z₂ (u,z)) x))
          =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier]
            ((L₂ u+z.val : Lp (Space (m+1)) 2
              (WeightedCalderon.WeakProblem.domainMeasure D.carrier)) :
                Space (m+1)→Space (m+1))) ∧
      ActualSingularFullPhysicalSourceConclusions D Dhat₁ ⟨E.source,E.open_source⟩
        p γ₁ a₁ A₁ Q₁ ∧
      ActualSingularFullPhysicalSourceConclusions D Dhat₂ ⟨E.target,E.open_target⟩
        p γ₂ a₂ A₂ Q₂ ∧
      ∃ (T₁ : Set (Space (m+1))) (GJ₁ : MetricField (m+1))
        (cover₁ : ∀ q ∈ WeightedCalderon.SuperquadraticSource.regularOffDiagonal T₁,
          ∃ r : ActualSourceKernelRectangle Dhat₁ Q₁ T₁,q.1 ∈ r.V ∧ q.2 ∈ r.U)
        (T₂ : Set (Space (m+1))) (GJ₂ : MetricField (m+1))
        (cover₂ : ∀ q ∈ WeightedCalderon.SuperquadraticSource.regularOffDiagonal T₂,
          ∃ r : ActualSourceKernelRectangle Dhat₂ Q₂ T₂,q.1 ∈ r.V ∧ q.2 ∈ r.U),
        let H₁ := actualPatchedSourceKernel Dhat₁ Q₁ T₁ cover₁
        let H₂ := actualPatchedSourceKernel Dhat₂ Q₂ T₂ cover₂
        (IsOpen T₁ ∧ E.source ⊆ T₁ ∧ frontier (D.carrier : Set (Space (m+1))) ⊆ T₁ ∧
        boundaryJoinedRegular D.carrier a₁
          (frontier (D.carrier : Set (Space (m+1)))) ⊆ T₁ ∧
        T₁ ⊆ Dhat₁.carrier ∧ T₁ ⊆ exteriorAccessible D.carrier a₁ ∧
        CalderonN.SmoothMetric T₁ GJ₁ ∧ EqOn GJ₁ g₁ N₁ ∧
        EqOn GJ₁ (linearizedMetric p γ₁ a₁)
          (boundaryJoinedRegular D.carrier a₁
            (frontier (D.carrier : Set (Space (m+1))))) ∧
        CalderonN.GreenGerm T₁ GJ₁ H₁ ∧ LocallyIntegrableOn H₁ (T₁ ×ˢ T₁) volume ∧
        Measurable H₁ ∧ (∀ x y, H₁ (x,y) = H₁ (y,x)) ∧
        (∀ q, q ∉ CalderonN.OffDiagonal T₁ → H₁ q = 0) ∧
        ∀ (K : Set (Space (m+1))),IsCompact K → K⊆T₁ →
        ∃ N : Opens (Space (m+1)),K⊆N ∧ (N : Set (Space (m+1)))⊆T₁ ∧
          (∀ f : SmoothTest Dhat₁.carrier,tsupport (f : Space (m+1)→ℝ)⊆N →
          ∃ v : Space (m+1)→ℝ,ContDiffOn ℝ ∞ v (N : Set (Space (m+1))) ∧
            v=ᵐ[SobolevSpace.domainMeasure (m+1) (N : Set (Space (m+1)))]
              (baseCoordCLM (Q₁ (nativeCompactTestSource
                (Dhat₁.carrier : Set (Space (m+1))) (globalizeNativeTest f))) : Space (m+1)→ℝ) ∧
            ∀ x∈N,Integrable (fun y => H₁ (x,y)*f y)
              (SobolevSpace.domainMeasure (m+1) (Dhat₁.carrier : Set (Space (m+1)))) ∧
              (∫ y,H₁ (x,y)*f y
                ∂SobolevSpace.domainMeasure (m+1) (Dhat₁.carrier : Set (Space (m+1))))=v x)) ∧
        (IsOpen T₂ ∧ E.target ⊆ T₂ ∧ frontier (D.carrier : Set (Space (m+1))) ⊆ T₂ ∧
        boundaryJoinedRegular D.carrier a₂
          (frontier (D.carrier : Set (Space (m+1)))) ⊆ T₂ ∧
        T₂ ⊆ Dhat₂.carrier ∧ T₂ ⊆ exteriorAccessible D.carrier a₂ ∧
        CalderonN.SmoothMetric T₂ GJ₂ ∧ EqOn GJ₂ g₂ N₂ ∧
        EqOn GJ₂ (linearizedMetric p γ₂ a₂)
          (boundaryJoinedRegular D.carrier a₂
            (frontier (D.carrier : Set (Space (m+1))))) ∧
        CalderonN.GreenGerm T₂ GJ₂ H₂ ∧ LocallyIntegrableOn H₂ (T₂ ×ˢ T₂) volume ∧
        Measurable H₂ ∧ (∀ x y, H₂ (x,y) = H₂ (y,x)) ∧
        (∀ q, q ∉ CalderonN.OffDiagonal T₂ → H₂ q = 0) ∧
        ∀ (K : Set (Space (m+1))),IsCompact K → K⊆T₂ →
        ∃ N : Opens (Space (m+1)),K⊆N ∧ (N : Set (Space (m+1)))⊆T₂ ∧
          (∀ f : SmoothTest Dhat₂.carrier,tsupport (f : Space (m+1)→ℝ)⊆N →
          ∃ v : Space (m+1)→ℝ,ContDiffOn ℝ ∞ v (N : Set (Space (m+1))) ∧
            v=ᵐ[SobolevSpace.domainMeasure (m+1) (N : Set (Space (m+1)))]
              (baseCoordCLM (Q₂ (nativeCompactTestSource
                (Dhat₂.carrier : Set (Space (m+1))) (globalizeNativeTest f))) : Space (m+1)→ℝ) ∧
            ∀ x∈N,Integrable (fun y => H₂ (x,y)*f y)
              (SobolevSpace.domainMeasure (m+1) (Dhat₂.carrier : Set (Space (m+1)))) ∧
              (∫ y,H₂ (x,y)*f y
                ∂SobolevSpace.domainMeasure (m+1) (Dhat₂.carrier : Set (Space (m+1))))=v x)) ∧

        (∀ x y,x ∈ E.source → y ∈ E.source → x≠y → H₁ (x,y)=H₂ (E x,E y)) := by
  dsimp only
  obtain ⟨Z₁,he₁,hWeight₁,hFull₁,T₁,GJ₁,cover₁,hT₁,hOT₁,hΓT₁,hRT₁,hTD₁,hTA₁,
      hgJ₁,hGN₁,hGR₁,hGreen₁,hJoint₁,hMeas₁,hSym₁,hZero₁,hPoint₁⟩ :=
    exists_actual_singular_whole_exterior_joined_source_greenGerm_with_canonical_potentials
      D Dhat₁ ⟨E.source,E.open_source⟩ hn hClosure₁ hExterior₁ hFront₁ hp hp2
      γ₁ a₁ hγ₁ ha₁ hne₁ haR₁ A₁ hB₁ hBsym₁
      N₁ hN₁ hΓN₁ hON₁ g₁ hg₁ hMatch₁ hRep₁
  obtain ⟨Z₂,he₂,hWeight₂,hFull₂,T₂,GJ₂,cover₂,hT₂,hOT₂,hΓT₂,hRT₂,hTD₂,hTA₂,
      hgJ₂,hGN₂,hGR₂,hGreen₂,hJoint₂,hMeas₂,hSym₂,hZero₂,hPoint₂⟩ :=
    exists_actual_singular_whole_exterior_joined_source_greenGerm_with_canonical_potentials
      D Dhat₂ ⟨E.target,E.open_target⟩ hn hClosure₂ hExterior₂ hFront₂ hp hp2
      γ₂ a₂ hγ₂ ha₂ hne₂ haR₂ A₂ hB₂ hBsym₂
      N₂ hN₂ hΓN₂ hON₂ g₂ hg₂ hMatch₂ hRep₂
  refine ⟨Z₁,he₁,Z₂,he₂,hWeight₁,hWeight₂,hFull₁,hFull₂,T₁,GJ₁,cover₁,T₂,GJ₂,cover₂,
    ⟨hT₁,hOT₁,hΓT₁,hRT₁,hTD₁,hTA₁,hgJ₁,hGN₁,hGR₁,hGreen₁,hJoint₁,hMeas₁,hSym₁,hZero₁,hPoint₁⟩,
    ⟨hT₂,hOT₂,hΓT₂,hRT₂,hTD₂,hTA₂,hgJ₂,hGN₂,hGR₂,hGreen₂,hJoint₂,hMeas₂,hSym₂,hZero₂,hPoint₂⟩,?_⟩
  have hForms : HilbertBoundary.projectedBoundaryForm
      (actualSingularInteriorSpace D hp γ₁ a₁ hγ₁ ha₁)
      (actualSingularBoundaryLift D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁) =
      HilbertBoundary.projectedBoundaryForm
      (actualSingularInteriorSpace D hp γ₂ a₂ hγ₂ ha₂)
      (actualSingularBoundaryLift D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂) := by
    rw [← actualSingularDataForm_eq_projected,← actualSingularDataForm_eq_projected]
    exact hDATA
  exact actual_bounded_boundary_forms_paired_patched_green_kernel_covariance
    D Dhat₁ Dhat₂
    (actualSingularInteriorSpace D hp γ₁ a₁ hγ₁ ha₁)
    (actualSingularBoundaryLift D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁)
    (actualSingularInteriorSpace D hp γ₂ a₂ hγ₂ ha₂)
    (actualSingularBoundaryLift D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂)
    hForms E hE hEi hTarget hΓhat₁ hΓhat₂ hO₁ hO₂ hΓS hΓT hFix J hJ
    g₁ g₂ hg₁ hg₂ hMetric A₁ A₂ hRep₁ hRep₂ hB₁ Z₁ he₁ Z₂ he₂ hB₂
    T₁ T₂ hOT₁ hOT₂ cover₁ cover₂

end WeightedCalderon.PhysicalExterior
