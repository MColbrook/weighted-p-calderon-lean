module
public import ActualPairedSingularMetricL2Source
public import ActualSingularFullMeasuredMetricGreen
public import PairedSelectedPhysicalGreenTransport
public import PairedEnlargedSourceCovariance
import Mathlib.Tactic
/-! ORIGINAL actual DATA select BOTH real measured Green factories once.
The SAME constructed gluing G_i/he_i and enlarged Q_i retain their true
matrix and metric Green laws. Actual DATA source comparison yields whole
exterior H1 covariance for THESE Q_i; genuine rectangle identification then
gives pointwise comparison of the selected Green functions under E.
Actual physical geometry, native exterior forms and literal original tensor
matching remain explicit inputs, derived by earlier source geometry factories.
No gluing/source/residual/kernel/covariance certificate is supplied.
Codex AI; attributed actual DATA, completed-space,
physical H1/gluing and measured Green constructions reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ExteriorHilbert WeightedCalderon.SuperquadraticSource WeightedCalderon.SingularSource
open SobolevSpace.WeakChangeOfVariables
open WeightedCalderon.ConductivityMetric
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ}
variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)] [NeZero (m+1)]

theorem exists_actual_singular_DATA_paired_selected_metric_green
    (D Dhat₁ Dhat₂ : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ₁ γ₂ : Space (m+1)→ℝ) (a₁ a₂ : Space (m+1)→Space (m+1))
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁)
    (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (hne₁ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₁ x≠0)
    (hne₂ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₂ x≠0)
    (hDATA : actualSingularDataForm D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁=
      actualSingularDataForm D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂)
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
    (hClosure₁ : closure (D.carrier : Set (Space (m+1)))⊆Dhat₁.carrier)
    (hClosure₂ : closure (D.carrier : Set (Space (m+1)))⊆Dhat₂.carrier)
    (hExterior₁ : E.source=(Dhat₁.carrier : Set (Space (m+1))) \
      closure (D.carrier : Set (Space (m+1))))
    (hExterior₂ : E.target=(Dhat₂.carrier : Set (Space (m+1))) \
      closure (D.carrier : Set (Space (m+1))))
    (hFront₁ : frontier E.source=frontier (D.carrier : Set (Space (m+1)))∪
      frontier (Dhat₁.carrier : Set (Space (m+1))))
    (hFront₂ : frontier E.target=frontier (D.carrier : Set (Space (m+1)))∪
      frontier (Dhat₂.carrier : Set (Space (m+1))))
    (U₁ U₂ : Set (Space (m+1))) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hΓU₁ : frontier (D.carrier : Set (Space (m+1)))⊆U₁)
    (hΓU₂ : frontier (D.carrier : Set (Space (m+1)))⊆U₂)
    (hCD₁ : ∀ x∈(D.carrier : Set (Space (m+1)))∩U₁,∀ i j,
      divergenceCoeff g₁ x i j=LinearizedLocal.coefficient p γ₁ a₁ i j x)
    (hCD₂ : ∀ x∈(D.carrier : Set (Space (m+1)))∩U₂,∀ i j,
      divergenceCoeff g₂ x i j=LinearizedLocal.coefficient p γ₂ a₂ i j x)
    (hBSym₁ : AESymmetricCoefficient A₁) (hBSym₂ : AESymmetricCoefficient A₂) :
    ∃ hB₂ : IsCoercive (exteriorMatrixForm ⟨E.target,E.open_target⟩
        (frontier (Dhat₂.carrier : Set (Space (m+1)))) A₂),
    let M₁ := actualSingularInteriorSpace D hp γ₁ a₁ hγ₁ ha₁
    let M₂ := actualSingularInteriorSpace D hp γ₂ a₂ hγ₂ ha₂
    let L₁ := actualSingularExteriorInteriorLift D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁
      ⟨E.source,E.open_source⟩ (frontier (Dhat₁.carrier : Set (Space (m+1))))
    let L₂ := actualSingularExteriorInteriorLift D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂
      ⟨E.target,E.open_target⟩ (frontier (Dhat₂.carrier : Set (Space (m+1))))
    ∃ (G₁ : partialDirichletH1 ⟨E.source,E.open_source⟩
          (frontier (Dhat₁.carrier : Set (Space (m+1)))) × M₁.toSubmodule →L[ℝ]
          HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
      (he₁ : ∀ u z,restrictCLM E.open_source.measurableSet
          (subset_univ E.source) (G₁ (u,z))=u.val)
      (G₂ : partialDirichletH1 ⟨E.target,E.open_target⟩
          (frontier (Dhat₂.carrier : Set (Space (m+1)))) × M₂.toSubmodule →L[ℝ]
          HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
      (he₂ : ∀ u z,restrictCLM E.open_target.measurableSet
          (subset_univ E.target) (G₂ (u,z))=u.val),
    let Q₁ := exteriorEnlargedH10Source Dhat₁ ⟨E.source,E.open_source⟩ hΓhat₁
      A₁ hB₁ M₁.toSubmodule L₁ G₁ he₁
    let Q₂ := exteriorEnlargedH10Source Dhat₂ ⟨E.target,E.open_target⟩ hΓhat₂
      A₂ hB₂ M₂.toSubmodule L₂ G₂ he₂
    (∀ F : DerivLp (m+1) 2 (Dhat₁.carrier : Set (Space (m+1))),
      (∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,a₁ x=0 →
        wkpGradientCLM (Q₁ F).val x=0) ∧
      Integrable (fun x => ⟪wkpGradientCLM (Q₁ F).val x,
        fluxDerivative p (γ₁ x) (a₁ x) (wkpGradientCLM (Q₁ F).val x)⟫_ℝ)
          (WeightedCalderon.WeakProblem.domainMeasure D.carrier)) ∧
    (∀ (F : DerivLp (m+1) 2 (Dhat₁.carrier : Set (Space (m+1))))
      (Φ : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat₁.carrier : Set (Space (m+1)))),
      (∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,a₁ x=0 →
        wkpGradientCLM Φ.val x=0) →
      Integrable (fun x => ⟪wkpGradientCLM Φ.val x,
        fluxDerivative p (γ₁ x) (a₁ x) (wkpGradientCLM Φ.val x)⟫_ℝ)
          (WeightedCalderon.WeakProblem.domainMeasure D.carrier) →
      Integrable (fun x => ∑ i,∑ j,A₁ i j x*(wkpGradientCLM (Q₁ F).val x) j*
        (wkpGradientCLM Φ.val x) i)
          (SobolevSpace.domainMeasure (m+1) E.source) ∧
      Integrable (fun x => ⟪wkpGradientCLM (Q₁ F).val x,
        fluxDerivative p (γ₁ x) (a₁ x) (wkpGradientCLM Φ.val x)⟫_ℝ)
          (WeightedCalderon.WeakProblem.domainMeasure D.carrier) ∧
      Integrable (fun x => F x*wkpBaseCoordinateCLM Φ.val x)
        (SobolevSpace.domainMeasure (m+1) (Dhat₁.carrier : Set (Space (m+1)))) ∧
      (∫ x,∑ i,∑ j,A₁ i j x*(wkpGradientCLM (Q₁ F).val x) j*
        (wkpGradientCLM Φ.val x) i
          ∂SobolevSpace.domainMeasure (m+1) E.source) +
      (∫ x,⟪wkpGradientCLM (Q₁ F).val x,
        fluxDerivative p (γ₁ x) (a₁ x) (wkpGradientCLM Φ.val x)⟫_ℝ
          ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier) =
      ∫ x,F x*wkpBaseCoordinateCLM Φ.val x
        ∂SobolevSpace.domainMeasure (m+1) (Dhat₁.carrier : Set (Space (m+1)))) ∧
    (∀ F : DerivLp (m+1) 2 (Dhat₂.carrier : Set (Space (m+1))),
      (∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,a₂ x=0 →
        wkpGradientCLM (Q₂ F).val x=0) ∧
      Integrable (fun x => ⟪wkpGradientCLM (Q₂ F).val x,
        fluxDerivative p (γ₂ x) (a₂ x) (wkpGradientCLM (Q₂ F).val x)⟫_ℝ)
          (WeightedCalderon.WeakProblem.domainMeasure D.carrier)) ∧
    (∀ (F : DerivLp (m+1) 2 (Dhat₂.carrier : Set (Space (m+1))))
      (Φ : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat₂.carrier : Set (Space (m+1)))),
      (∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,a₂ x=0 →
        wkpGradientCLM Φ.val x=0) →
      Integrable (fun x => ⟪wkpGradientCLM Φ.val x,
        fluxDerivative p (γ₂ x) (a₂ x) (wkpGradientCLM Φ.val x)⟫_ℝ)
          (WeightedCalderon.WeakProblem.domainMeasure D.carrier) →
      Integrable (fun x => ∑ i,∑ j,A₂ i j x*(wkpGradientCLM (Q₂ F).val x) j*
        (wkpGradientCLM Φ.val x) i)
          (SobolevSpace.domainMeasure (m+1) E.target) ∧
      Integrable (fun x => ⟪wkpGradientCLM (Q₂ F).val x,
        fluxDerivative p (γ₂ x) (a₂ x) (wkpGradientCLM Φ.val x)⟫_ℝ)
          (WeightedCalderon.WeakProblem.domainMeasure D.carrier) ∧
      Integrable (fun x => F x*wkpBaseCoordinateCLM Φ.val x)
        (SobolevSpace.domainMeasure (m+1) (Dhat₂.carrier : Set (Space (m+1)))) ∧
      (∫ x,∑ i,∑ j,A₂ i j x*(wkpGradientCLM (Q₂ F).val x) j*
        (wkpGradientCLM Φ.val x) i
          ∂SobolevSpace.domainMeasure (m+1) E.target) +
      (∫ x,⟪wkpGradientCLM (Q₂ F).val x,
        fluxDerivative p (γ₂ x) (a₂ x) (wkpGradientCLM Φ.val x)⟫_ℝ
          ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier) =
      ∫ x,F x*wkpBaseCoordinateCLM Φ.val x
        ∂SobolevSpace.domainMeasure (m+1) (Dhat₂.carrier : Set (Space (m+1)))) ∧
    ∃ (α₁ : ℝ) (hA₁ : AEUniformlyElliptic
        (w1MatrixBase (globalSmoothTensorGraph Dhat₁ (divergenceCoeff g₁)
          (smoothMetric_divergenceCoeff_global g₁ hg₁) 1)) α₁)
      (α₂ : ℝ) (hA₂ : AEUniformlyElliptic
        (w1MatrixBase (globalSmoothTensorGraph Dhat₂ (divergenceCoeff g₂)
          (smoothMetric_divergenceCoeff_global g₂ hg₂) 1)) α₂)
      (δ₁ δ₂ : ℝ) (W₁ W₂ : Set (Space (m+1))) (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂),
      0<δ₁ ∧ 0<δ₂ ∧ frontier (D.carrier : Set (Space (m+1)))⊆W₁ ∧
      frontier (D.carrier : Set (Space (m+1)))⊆W₂ ∧
      W₁⊆U₁∩(Dhat₁.carrier : Set (Space (m+1))) ∧
      W₂⊆U₂∩(Dhat₂.carrier : Set (Space (m+1))) ∧
      ActualMatchedCollarGreenConclusions D Dhat₁ (divergenceCoeff g₁)
        (smoothMetric_divergenceCoeff_global g₁ hg₁) hA₁ Q₁ W₁ ∧
      ActualMatchedCollarGreenConclusions D Dhat₂ (divergenceCoeff g₂)
        (smoothMetric_divergenceCoeff_global g₂ hg₂) hA₂ Q₂ W₂ ∧
      ActualMatchedCollarMetricGreenConclusions D Dhat₁ g₁ hg₁ hA₁ Q₁ W₁ ∧
      ActualMatchedCollarMetricGreenConclusions D Dhat₂ g₂ hg₂ hA₂ Q₂ W₂ ∧
      ∃ (w1 : ActualMatchedKernelWindow D Dhat₁ (divergenceCoeff g₁)
          (smoothMetric_divergenceCoeff_global g₁ hg₁) hA₁ Q₁ W₁)
        (w2 : ActualMatchedKernelWindow D Dhat₂ (divergenceCoeff g₂)
          (smoothMetric_divergenceCoeff_global g₂ hg₂) hA₂ Q₂ W₂)
        (T : Lp ℝ 2 (metricVolumeMeasure E.target g₂) ≃ₗᵢ[ℝ]
          Lp ℝ 2 (metricVolumeMeasure E.source g₁))
        (N₁ : Lp ℝ 2 (metricVolumeMeasure E.source g₁) →L[ℝ] DerivLp (m+1) 2 E.source)
        (N₂ : Lp ℝ 2 (metricVolumeMeasure E.target g₂) →L[ℝ] DerivLp (m+1) 2 E.target),
        (∀ f,(T f : Space (m+1)→ℝ)=ᵐ[metricVolumeMeasure E.source g₁]
          (fun x => f (E x))) ∧
        (∀ f,(T.symm f : Space (m+1)→ℝ)=ᵐ[metricVolumeMeasure E.target g₂]
          (fun y => f (E.symm y))) ∧
        (∀ f,(N₁ f : Space (m+1)→ℝ)=ᵐ[volume.restrict E.source]
          (fun x => chartVolume g₁ x*f x)) ∧
        (∀ f,(N₂ f : Space (m+1)→ℝ)=ᵐ[volume.restrict E.target]
          (fun x => chartVolume g₂ x*f x)) ∧
        (∀ f : Lp ℝ 2 (metricVolumeMeasure E.target g₂),
          restrictCLM E.open_source.measurableSet hO₁
            (Q₁ (sourceExtension (Dhat₁.carrier : Set (Space (m+1))) E.source
              E.open_source.measurableSet (N₁ (T f)))).val=
          boundedW1pPullbackCLM (hE.of_le (by simp)) (hEi.of_le (by simp)) hTarget
            (restrictCLM E.open_target.measurableSet hO₂
              (Q₂ (sourceExtension (Dhat₂.carrier : Set (Space (m+1))) E.target
                E.open_target.measurableSet (N₂ f))).val)) ∧
        ∀ x y,x∈(w1.room : Set (Space (m+1)))∩E.source →
          y∈(w1.room : Set (Space (m+1)))∩E.source →
          E x∈(w2.room : Set (Space (m+1))) → E y∈(w2.room : Set (Space (m+1))) → x≠y →
          actualMatchedKernelFunction Dhat₁ (divergenceCoeff g₁)
            (smoothMetric_divergenceCoeff_global g₁ hg₁) hA₁ w1.residual (x,y)=
          actualMatchedKernelFunction Dhat₂ (divergenceCoeff g₂)
            (smoothMetric_divergenceCoeff_global g₂ hg₂) hA₂ w2.residual (E x,E y) := by
  dsimp only
  obtain ⟨hB₂,T,N₁,N₂,hT,hTi,hN₁,hN₂,hSources⟩ :=
    actual_singular_DATA_paired_metric_L2_source_covariance D hp hp2 γ₁ γ₂ a₁ a₂
      hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ hDATA E hE hEi hTarget hΓS hΓT hFix
      (frontier (Dhat₁.carrier : Set (Space (m+1))))
      (frontier (Dhat₂.carrier : Set (Space (m+1))))
      J hJ g₁ g₂ hg₁ hg₂ hMetric A₁ A₂ hRep₁ hRep₂ hB₁
  have hCO₁ : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) E.source,
      x∈U₁ → A₁ i j x=divergenceCoeff g₁ x i j :=
    fun i j => (hRep₁ i j).mono (fun _ hx _ => hx)
  have hCO₂ : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) E.target,
      x∈U₂ → A₂ i j x=divergenceCoeff g₂ x i j :=
    fun i j => (hRep₂ i j).mono (fun _ hx _ => hx)
  obtain ⟨G₁,he₁,hAll₁⟩ :=
    exists_actual_singular_full_measured_collar_metric_green_distribution
      g₁ hg₁ D Dhat₁ ⟨E.source,E.open_source⟩ hClosure₁ hExterior₁ hFront₁
      hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁ U₁ hU₁ hΓU₁ hCD₁
  obtain ⟨G₂,he₂,hAll₂⟩ :=
    exists_actual_singular_full_measured_collar_metric_green_distribution
      g₂ hg₂ D Dhat₂ ⟨E.target,E.open_target⟩ hClosure₂ hExterior₂ hFront₂
      hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂ U₂ hU₂ hΓU₂ hCD₂
  obtain ⟨hCritical₁,hFull₁,δ₁,W₁,hW₁,hδ₁,hΓW₁,hWU₁,α₁,hA₁,
      hSym₁,hHom₁,hExt₁,hM₁,hMM₁,hOld₁⟩ := hAll₁ A₁ hB₁ hBSym₁ hCO₁
  obtain ⟨hCritical₂,hFull₂,δ₂,W₂,hW₂,hδ₂,hΓW₂,hWU₂,α₂,hA₂,
      hSym₂,hHom₂,hExt₂,hM₂,hMM₂,hOld₂⟩ := hAll₂ A₂ hB₂ hBSym₂ hCO₂
  let M₁ := actualSingularInteriorSpace D hp γ₁ a₁ hγ₁ ha₁
  let M₂ := actualSingularInteriorSpace D hp γ₂ a₂ hγ₂ ha₂
  let L₁ := actualSingularExteriorInteriorLift D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁
    ⟨E.source,E.open_source⟩ (frontier (Dhat₁.carrier : Set (Space (m+1))))
  let L₂ := actualSingularExteriorInteriorLift D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂
    ⟨E.target,E.open_target⟩ (frontier (Dhat₂.carrier : Set (Space (m+1))))
  let Q₁ := exteriorEnlargedH10Source Dhat₁ ⟨E.source,E.open_source⟩ hΓhat₁
    A₁ hB₁ M₁.toSubmodule L₁ G₁ he₁
  let Q₂ := exteriorEnlargedH10Source Dhat₂ ⟨E.target,E.open_target⟩ hΓhat₂
    A₂ hB₂ M₂.toSubmodule L₂ G₂ he₂
  have hState (f : Lp ℝ 2 (metricVolumeMeasure E.target g₂)) :
      restrictCLM E.open_source.measurableSet hO₁
        (Q₁ (sourceExtension (Dhat₁.carrier : Set (Space (m+1))) E.source
          E.open_source.measurableSet (N₁ (T f)))).val=
      boundedW1pPullbackCLM (hE.of_le (by simp)) (hEi.of_le (by simp)) hTarget
        (restrictCLM E.open_target.measurableSet hO₂
          (Q₂ (sourceExtension (Dhat₂.carrier : Set (Space (m+1))) E.target
            E.open_target.measurableSet (N₂ f))).val) := by
    exact actual_paired_enlarged_source_exterior_graph_covariance
      Dhat₁ ⟨E.source,E.open_source⟩ hΓhat₁ hO₁ A₁ hB₁ M₁.toSubmodule L₁ G₁ he₁
      Dhat₂ ⟨E.target,E.open_target⟩ hΓhat₂ hO₂ A₂ hB₂ M₂.toSubmodule L₂ G₂ he₂
      J (boundedW1pPullbackCLM (hE.of_le (by simp)) (hEi.of_le (by simp)) hTarget)
        hJ (N₁ (T f)) (N₂ f) (hSources f)
  obtain ⟨w1⟩ := exists_actual_matched_kernel_window_of_green
    D Dhat₁ (divergenceCoeff g₁) (smoothMetric_divergenceCoeff_global g₁ hg₁) hA₁ Q₁ W₁ hM₁
  obtain ⟨w2⟩ := exists_actual_matched_kernel_window_of_green
    D Dhat₂ (divergenceCoeff g₂) (smoothMetric_divergenceCoeff_global g₂ hg₂) hA₂ Q₂ W₂ hM₂
  refine ⟨hB₂,G₁,he₁,G₂,he₂,hCritical₁,hFull₁,hCritical₂,hFull₂,α₁,hA₁,α₂,hA₂,δ₁,δ₂,W₁,W₂,hW₁,hW₂,
    hδ₁,hδ₂,hΓW₁,hΓW₂,hWU₁,hWU₂,hM₁,hM₂,hMM₁,hMM₂,w1,w2,T,N₁,N₂,
    hT,hTi,hN₁,hN₂,hState,?_⟩
  exact actual_paired_selected_green_kernels_agree
    D Dhat₁ Dhat₂ E hE hEi hTarget hO₁ hO₂ g₁ g₂ hg₁ hg₂ hMetric
    T hT N₁ N₂ hN₁ hN₂ Q₁ Q₂ hState
    (divergenceCoeff g₁) (divergenceCoeff g₂)
    (smoothMetric_divergenceCoeff_global g₁ hg₁)
    (smoothMetric_divergenceCoeff_global g₂ hg₂) hA₁ hA₂ W₁ W₂ w1 w2
    hSym₁ hHom₁ hSym₂ hHom₂

end WeightedCalderon.PhysicalExterior
