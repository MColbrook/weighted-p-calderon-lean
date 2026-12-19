module
public import FullPaperMatrixSourceBridge
public import RootFirstVariableMatrixSlice
public import GreenProductTranspose
/-! Full joint matrix LF laws for ANY locally smooth matrix from actual
column laws. Genuine LF matrix forcings and compact slices supply a direct
Fubini proof; no tensor-only or joint-law certificate is input.
Adapted from the attributed GreenProductEquation/Transpose proofs (Codex AI
Codex AI, Mathlib Fubini and actual compact LF operator construction). -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set Filter MeasureTheory TopologicalSpace
open WeightedCalderon.GreenSource WeightedCalderon.DistributionRegularity
open scoped ENNReal ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem matrix_first_negative_forcing_eq {m : ℕ}
    (Ω : Opens (Space (m+1))) (A : MatrixField (m+1))
    (hA : ∀ i j,ContDiffOn ℝ ∞ (fun x => A x i j) (Ω : Set (Space (m+1))))
    (Psi : ProductTest Ω) (x y : Space (m+1)) :
    firstVariableMatrixOperatorCLM (Nat.succ_pos m) Ω Ω
      (fun i j z => A z i j) hA Psi (x,y)=
      -matrixFirstTestOperator A Psi (x,y) := by
  have h := congrArg (fun phi : SmoothTest Ω => phi x)
    (firstVariableMatrixOperatorCLM_slice (Nat.succ_pos m) Ω Ω
      (fun i j z => A z i j) hA Psi y)
  change firstVariableMatrixOperatorCLM (Nat.succ_pos m) Ω Ω
    (fun i j z => A z i j) hA Psi (x,y)=_ at h
  rw [nativeLocalMatrixOperatorCLM_apply] at h
  exact h

theorem matrix_joint_first_equation_of_columns {m : ℕ}
    (Ω : Opens (Space (m+1))) (A : MatrixField (m+1))
    (hA : ∀ i j,ContDiffOn ℝ ∞ (fun x => A x i j) (Ω : Set (Space (m+1))))
    (G : Space (m+1)×Space (m+1)→ℝ)
    (hJoint : LocallyIntegrableOn G
      ((Ω : Set (Space (m+1)))×ˢ(Ω : Set (Space (m+1)))) volume)
    (hColumns : ∀ y∈(Ω : Set (Space (m+1))),∀ phi : SmoothTest Ω,
      Integrable (fun x => G (x,y)*(-matrixOperator A phi x)) (domainMeasure Ω) ∧
      (∫ x,G (x,y)*(-matrixOperator A phi x) ∂domainMeasure Ω)=phi y)
    (Psi : ProductTest Ω) :
    Integrable (fun z => G z*(-matrixFirstTestOperator A Psi z))
      ((domainMeasure Ω).prod (domainMeasure Ω)) ∧
    (∫ z,G z*(-matrixFirstTestOperator A Psi z)
      ∂(domainMeasure Ω).prod (domainMeasure Ω))=
        ∫ x,Psi (x,x) ∂domainMeasure Ω := by
  letI : SFinite (domainMeasure Ω) := by
    change SFinite (volume.restrict (Ω : Set (Space (m+1))))
    infer_instance
  let F := firstVariableMatrixOperatorCLM (Nat.succ_pos m) Ω Ω
    (fun i j z => A z i j) hA Psi
  have hF (z : Space (m+1)×Space (m+1)) :
      F z= -matrixFirstTestOperator A Psi z :=
    matrix_first_negative_forcing_eq Ω A hA Psi z.1 z.2
  have hi0 : Integrable (fun z => G z*F z) volume := by
    convert F.integrable_smul hJoint using 1
    funext z
    simp only [smul_eq_mul,mul_comm]
  have hi : Integrable (fun z => G z*F z)
      ((domainMeasure Ω).prod (domainMeasure Ω)) := by
    change Integrable _ ((volume.restrict (Ω : Set (Space (m+1)))).prod
      (volume.restrict (Ω : Set (Space (m+1)))))
    rw [Measure.prod_restrict,←Measure.volume_eq_prod]
    exact hi0.restrict
  have hInner : ∀ᵐ y ∂domainMeasure Ω,
      (∫ x,G (x,y)*F (x,y) ∂domainMeasure Ω)=Psi (y,y) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    let phi := firstVariableSliceTest Ω Ω Psi y
    have he (x : Space (m+1)) : F (x,y)= -matrixOperator A phi x :=
      matrix_first_negative_forcing_eq Ω A hA Psi x y
    simpa only [he] using! (hColumns y hy phi).2
  have hEq : (∫ z,G z*F z ∂(domainMeasure Ω).prod (domainMeasure Ω))=
      ∫ x,Psi (x,x) ∂domainMeasure Ω :=
    (integral_prod_symm (fun z => G z*F z) hi).trans (integral_congr_ae hInner)
  exact ⟨by simpa only [hF] using hi,by simpa only [hF] using hEq⟩

theorem matrixKernelProperties_of_smooth_columns {m : ℕ}
    (Ω : Opens (Space (m+1))) (A : MatrixField (m+1))
    (hA : ∀ i j,ContDiffOn ℝ ∞ (fun x => A x i j) (Ω : Set (Space (m+1))))
    (G : Space (m+1)×Space (m+1)→ℝ)
    (hSmooth : ContDiffOn ℝ ∞ G (offDiagonal (Ω : Set (Space (m+1)))))
    (hJoint : LocallyIntegrableOn G
      ((Ω : Set (Space (m+1)))×ˢ(Ω : Set (Space (m+1)))) volume)
    (hSym : ∀ x∈(Ω : Set (Space (m+1))),∀ y∈(Ω : Set (Space (m+1))),
      G (x,y)=G (y,x))
    (hRows : ∀ y∈(Ω : Set (Space (m+1))),
      LocallyIntegrableOn (fun x => G (x,y)) (Ω : Set (Space (m+1))) volume)
    (hColumns : ∀ y∈(Ω : Set (Space (m+1))),∀ phi : SmoothTest Ω,
      Integrable (fun x => G (x,y)*(-matrixOperator A phi x)) (domainMeasure Ω) ∧
      (∫ x,G (x,y)*(-matrixOperator A phi x) ∂domainMeasure Ω)=phi y) :
    MatrixKernelProperties Ω A G (kernelDistribution Ω G) := by
  letI : SFinite (domainMeasure Ω) := by
    change SFinite (volume.restrict (Ω : Set (Space (m+1))))
    infer_instance
  refine ⟨hSmooth,hJoint,hSym,(fun y hy => ⟨hRows y hy,hColumns y hy⟩),?_,?_⟩
  · intro Psi
    have hL : LocallyIntegrableOn G (productDomain Ω : Set (Space (m+1)×Space (m+1)))
        (volume.restrict (productDomain Ω : Set (Space (m+1)×Space (m+1)))) :=
      hJoint.mono_measure Measure.restrict_le_self
    exact ⟨by simpa only [smul_eq_mul] using Psi.integrable_smul hL,
      Distribution.ofFun_apply hL⟩
  · intro Psi
    let mu := domainMeasure Ω
    have hMeasure : mu.prod mu=
        volume.restrict (productDomain Ω : Set (Space (m+1)×Space (m+1))) := by
      change (volume.restrict (Ω : Set (Space (m+1)))).prod
        (volume.restrict (Ω : Set (Space (m+1))))=_
      rw [Measure.prod_restrict,←Measure.volume_eq_prod]
      rfl
    let PsiS := productTestTranspose (Ω : Set (Space (m+1))) Ω.isOpen Psi
    have hFirst := matrix_joint_first_equation_of_columns Ω A hA G hJoint hColumns Psi
    have hFirstS := matrix_joint_first_equation_of_columns Ω A hA G hJoint hColumns PsiS
    have hMem : ∀ᵐ z ∂mu.prod mu,z∈(Ω : Set (Space (m+1)))×ˢΩ := by
      rw [hMeasure]
      exact ae_restrict_mem (Ω.isOpen.prod Ω.isOpen).measurableSet
    have hSwap : (fun z : Space (m+1)×Space (m+1) =>
        G z.swap*(-matrixFirstTestOperator A PsiS z.swap))=ᵐ[mu.prod mu]
        fun z => G z*(-matrixSecondTestOperator A Psi z) := by
      filter_upwards [hMem] with z hz
      change G (z.2,z.1)*(-matrixFirstTestOperator A PsiS (z.2,z.1))=_
      rw [hSym z.2 hz.2 z.1 hz.1]
      rfl
    have hiSecond : Integrable (fun z => G z*(-matrixSecondTestOperator A Psi z))
        (mu.prod mu) := hFirstS.1.swap.congr hSwap
    have heSecond : (∫ z,G z*(-matrixSecondTestOperator A Psi z) ∂mu.prod mu)=
        ∫ x,Psi (x,x) ∂mu := by
      calc
        _ = ∫ z,G z.swap*(-matrixFirstTestOperator A PsiS z.swap) ∂mu.prod mu :=
          (integral_congr_ae hSwap).symm
        _ = ∫ z,G z*(-matrixFirstTestOperator A PsiS z) ∂mu.prod mu :=
          integral_prod_swap (μ := mu) (ν := mu)
            (fun z : Space (m+1)×Space (m+1) =>
              G z*(-matrixFirstTestOperator A PsiS z))
        _ = _ := hFirstS.2
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [←hMeasure] using! hFirst.1
    · simpa only [←hMeasure] using! hiSecond
    · simpa only [←hMeasure] using! hFirst.2
    · simpa only [←hMeasure] using! heSecond

end PalomarPaper
end
