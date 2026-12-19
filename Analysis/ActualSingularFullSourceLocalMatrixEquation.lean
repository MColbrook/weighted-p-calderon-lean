module
public import ActualSingularRegularH10Test
public import ActualSingularFullSourceSplitWeakLaw
public import NativeCompactTestSource
public import MatchedPhysicalCollarResidual
public import MatrixSameCutoffSymmetry
public import FullPaperPhysicalSplitLocalMatrixEquation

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
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]

theorem actual_singular_full_source_local_matrix_equation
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
    (W : Opens (Space (m+1))) (hWDhat : (W : Set (Space (m+1)))⊆Dhat.carrier)
    (δ : ℝ) (hδ : 0<δ)
    (hBand : ∀ x∈(D.carrier : Set (Space (m+1)))∩W,δ≤‖a x‖)

    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric univ g)
    (C : PalomarPaper.MatrixField (m+1))
    (hModel : ∀ x∈W,CalderonN.divergenceCoeff g x=C x)
    (hMatch : ∀ x∈(D.carrier : Set (Space (m+1)))∩W,∀ i j,
      C x i j=LinearizedLocal.coefficient p γ a i j x)
    (hE : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1))),
      x∈W → C x i j=bE i j x)
    (F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))))
    (P : HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (hRead : restrictCLM Dhat.carrier.isOpen.measurableSet
      (subset_univ (Dhat.carrier : Set (Space (m+1)))) P=(Q F).val) :
    ∀ φ : PalomarPaper.SmoothTest W,
      Integrable (PalomarPaper.matrixPairDensity C (wkpGradientCLM P) (gradient φ.toFun))
        (PalomarPaper.domainMeasure W) ∧
      Integrable (fun x => F x*φ x) (PalomarPaper.domainMeasure W) ∧
      (∫ x,PalomarPaper.matrixPairDensity C (wkpGradientCLM P) (gradient φ.toFun) x
        ∂PalomarPaper.domainMeasure W)=∫ x,F x*φ x ∂PalomarPaper.domainMeasure W := by
  let X := Space (m+1)
  let A := w1MatrixBase (globalSmoothTensorGraph Dhat (CalderonN.divergenceCoeff g)
    (smoothMetric_divergenceCoeff_global g hg) 1)
  have hRep (i j : Fin (m+1)) : (A i j : X→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set X)]
        fun x => CalderonN.divergenceCoeff g x i j :=
    globalSmoothTensorGraph_base_ae Dhat (CalderonN.divergenceCoeff g)
      (smoothMetric_divergenceCoeff_global g hg) 1 i j
  have hd : (D.carrier : Set X)⊆Dhat.carrier := subset_closure.trans hClosure
  have ho : (O : Set X)⊆Dhat.carrier := by rw [hExterior]; exact sdiff_subset
  have hAD (i j : Fin (m+1)) :
      ∀ᵐ x ∂domainMeasure D.carrier,x∈W →
        A i j x=LinearizedLocal.coefficient p γ a i j x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hd (hRep i j),
      ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hxD hxW
    exact hx.trans ((congrFun (congrFun (hModel x hxW) i) j).trans (hMatch x ⟨hxD,hxW⟩ i j))
  have hAO (i j : Fin (m+1)) :
      ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set X),x∈W → A i j x=bE i j x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset ho (hRep i j),hE i j] with x hx hy hxW
    exact hx.trans ((congrFun (congrFun (hModel x hxW) i) j).trans (hy hxW))
  have hAC (i j : Fin (m+1)) :
      ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set X),x∈W → A i j x=C x i j := by
    filter_upwards [hRep i j] with x hx hxW
    exact hx.trans (congrFun (congrFun (hModel x hxW) i) j)
  have hGrad : (wkpGradientCLM (Q F).val : X→X)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set X)] wkpGradientCLM P := by
    rw [←hRead]
    exact wkpGradientCLM_restrictCLM_ae Dhat.carrier.isOpen.measurableSet
      (subset_univ (Dhat.carrier : Set X)) P
  intro φ
  let ψ : TestFunctionOn (m+1) (univ : Set X) := ⟨globalizeNativeTest φ,subset_univ _⟩
  have hψ : tsupport ψ.1.toFun⊆W := φ.tsupport_subset
  have hSplit := actual_singular_full_source_split_weak_law
    D Dhat O hClosure hExterior hp hp2 γ a hγ ha bE Q hGlobal
    (W : Set X) hWDhat δ hδ hBand F ψ hψ
  have hLocal := PalomarPaper.physical_split_source_local_matrix_integral
    D Dhat O W hClosure hExterior p γ a hWDhat A bE
    hAD hAO C hAC (Q F).val F ψ hψ hSplit
  have hAE :
      PalomarPaper.matrixPairDensity C (wkpGradientCLM (Q F).val) (gradient ψ.1.toFun)
      =ᵐ[PalomarPaper.domainMeasure W]
      PalomarPaper.matrixPairDensity C (wkpGradientCLM P) (gradient ψ.1.toFun) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hWDhat hGrad] with x hx
    simp only [PalomarPaper.matrixPairDensity]
    rw [hx]
  exact ⟨hLocal.1.congr hAE,hLocal.2.1,(integral_congr_ae hAE).symm.trans hLocal.2.2⟩
end WeightedCalderon.PhysicalExterior
