module
public import FullPaperUniformMatrixSourceBridge
public import GreenProductTranspose
/-! Generic actual full matrix LF laws from genuine column equations.
The true joint Fubini argument and both variable laws are retained.
Codex AI; the explicit conversion follows Root's attributed uniform-kernel
bridge, without rechoosing or substituting the supplied kernel. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set Filter MeasureTheory SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem matrixKernelProperties_of_linearized_columns {m : ℕ}
    (Omega : TopologicalSpace.Opens (Space (m+1))) (p : ℝ)
    (gamma : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hgamma : ContDiffOn ℝ ∞ gamma (Omega : Set (Space (m+1))))
    (ha : ContDiffOn ℝ ∞ a (Omega : Set (Space (m+1))))
    (hne : ∀ x∈(Omega : Set (Space (m+1))),a x≠0)
    (G : Space (m+1) × Space (m+1) → ℝ)
    (hSmooth : ContDiffOn ℝ ∞ G (offDiagonal (Omega : Set (Space (m+1)))))
    (hJoint : LocallyIntegrableOn G
      ((Omega : Set (Space (m+1))) ×ˢ (Omega : Set (Space (m+1)))) volume)
    (hSym : ∀ x y,G (x,y)=G (y,x))
    (hRows : ∀ y∈(Omega : Set (Space (m+1))),
      LocallyIntegrableOn (fun x => G (x,y)) (Omega : Set (Space (m+1))) volume)
    (hColumns : ∀ y∈(Omega : Set (Space (m+1))),
      ∀ phi : TestFunctionOn (m+1) (Omega : Set (Space (m+1))),
        Integrable (fun x => G (x,y) *
          (-∑ i : Fin (m+1),PDE.partialDeriv i
            (fun z => WeightedCalderon.fluxDerivative p (gamma z) (a z)
              (gradient phi.1.toFun z) i) x)) (domainMeasure Omega) ∧
        (∫ x,G (x,y) *
          (-∑ i : Fin (m+1),PDE.partialDeriv i
            (fun z => WeightedCalderon.fluxDerivative p (gamma z) (a z)
              (gradient phi.1.toFun z) i) x) ∂domainMeasure Omega)=phi.1.toFun y) :
    MatrixKernelProperties Omega (linearizedConductivity p gamma a) G
      (kernelDistribution Omega G) := by
  refine ⟨hSmooth,hJoint,(fun x _hx y _hy => hSym x y),?_,?_,?_⟩
  · intro y hy
    refine ⟨hRows y hy,?_⟩
    intro phi
    let phiN : TestFunctionOn (m+1) (Omega : Set (Space (m+1))) :=
      ⟨⟨phi.toFun,phi.contDiff,phi.hasCompactSupport,subset_univ _⟩,
        phi.tsupport_subset⟩
    simpa only [←matrixOperator_linearized_eq_divergence] using! hColumns y hy phiN
  · intro Psi
    have hL : LocallyIntegrableOn G
        (productDomain Omega : Set (Space (m+1) × Space (m+1)))
        (volume.restrict (productDomain Omega : Set (Space (m+1) × Space (m+1)))) :=
      hJoint.mono_measure Measure.restrict_le_self
    refine ⟨?_,?_⟩
    · simpa only [smul_eq_mul] using Psi.integrable_smul hL
    · exact Distribution.ofFun_apply hL
  · intro Psi
    have hFirst := first_product_green_equation_of_columns Omega
      (Omega : Set (Space (m+1))) Omega.isOpen (subset_refl _)
      p gamma a hgamma ha hne G hJoint hColumns Psi
    have hSecond := second_product_green_equation_of_symmetric_columns Omega
      (Omega : Set (Space (m+1))) Omega.isOpen (subset_refl _)
      p gamma a hgamma ha hne G hJoint hSym hColumns Psi
    let F1 := firstProductTestForcing (Omega : Set (Space (m+1)))
      Omega.isOpen p gamma a hgamma ha hne Psi
    let F2 := secondProductTestForcing (Omega : Set (Space (m+1)))
      Omega.isOpen p gamma a hgamma ha hne Psi
    have hF1 : ∀ z,F1 z =
        -matrixFirstTestOperator (linearizedConductivity p gamma a) Psi z := by
      intro z
      change firstProductForcing p gamma a Psi (z.1,z.2)=_
      rw [firstProductForcing_eq_slice (Omega : Set (Space (m+1)))
        Omega.isOpen p gamma a hgamma ha hne Psi z.1 z.2]
      rw [matrixFirstTestOperator,matrixOperator_linearized_eq_divergence]
    have hF2 : ∀ z,F2 z =
        -matrixSecondTestOperator (linearizedConductivity p gamma a) Psi z := by
      intro z
      change secondProductForcing p gamma a Psi (z.1,z.2)=_
      rw [secondProductForcing_eq_slice (Omega : Set (Space (m+1)))
        Omega.isOpen p gamma a hgamma ha hne Psi z.1 z.2]
      rw [matrixSecondTestOperator,matrixOperator_linearized_eq_divergence]
    have hRestr1 : (∫ z,G z*F1 z
        ∂volume.restrict (productDomain Omega : Set (Space (m+1) × Space (m+1)))) =
        ∫ z,G z*F1 z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [image_eq_zero_of_notMem_tsupport
        (fun hs => hz (F1.tsupport_subset hs)),mul_zero]
    have hRestr2 : (∫ z,G z*F2 z
        ∂volume.restrict (productDomain Omega : Set (Space (m+1) × Space (m+1)))) =
        ∫ z,G z*F2 z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [image_eq_zero_of_notMem_tsupport
        (fun hs => hz (F2.tsupport_subset hs)),mul_zero]
    have hDiag : (∫ x,Psi (x,x) ∂domainMeasure Omega)=
        ∫ x,Psi (x,x) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      exact image_eq_zero_of_notMem_tsupport
        (fun hs => hx (Psi.tsupport_subset hs).1)
    have hi1 : Integrable (fun z => G z*F1 z) volume := hFirst.2.1
    have hi2 : Integrable (fun z => G z*F2 z) volume := hSecond.2.1
    have he1 : (∫ z,G z*F1 z
        ∂volume.restrict (productDomain Omega : Set (Space (m+1) × Space (m+1)))) =
        ∫ x,Psi (x,x) ∂domainMeasure Omega :=
      hRestr1.trans (hFirst.2.2.trans hDiag.symm)
    have he2 : (∫ z,G z*F2 z
        ∂volume.restrict (productDomain Omega : Set (Space (m+1) × Space (m+1)))) =
        ∫ x,Psi (x,x) ∂domainMeasure Omega :=
      hRestr2.trans (hSecond.2.2.trans hDiag.symm)
    exact ⟨by simpa only [hF1] using hi1.restrict,
      by simpa only [hF2] using hi2.restrict,
      by simpa only [hF1] using he1,
      by simpa only [hF2] using he2⟩

end PalomarPaper
end
