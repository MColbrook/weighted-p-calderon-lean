module
public import ActualMatchedCollarMetricGreen
public import ActualSingularFullMeasuredCollarKernel

/-! SOURCE-ONLY 1<p<2 actual physical measured Green construction.
The SAME G/M/L-derived enlarged H01 Q retains its FULL GLOBAL
critical constraint, finite original tensor energy and actual constrained
variational equation, plus its real supported-exterior
WHOLE H1 DATA readout and actual matched homogeneous law are retained.
True collar cutoffs/kernel/distribution are constructed internally;
no Green/collar/residual certificate is supplied. The actual metric g is globally smooth SPD; its literal divergence
coefficient matching on U remains explicit. Metric volume laws and
smooth readings of SAME Q(rho*f) are additionally constructed. Codex AI
Codex AI; attributed completed-space, trace/gluing,
actual matrix/residual and kernel proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]

variable (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric univ g)
local notation "C" => CalderonN.divergenceCoeff g
local notation "hC" => smoothMetric_divergenceCoeff_global g hg

theorem exists_actual_singular_full_measured_collar_metric_green_distribution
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
        ActualMatchedCollarGreenConclusions D Dhat C hC hA Q W ∧
        ActualMatchedCollarMetricGreenConclusions D Dhat g hg hA Q W ∧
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
  obtain ⟨G,he,hAll⟩ :=
    exists_actual_singular_full_measured_collar_kernel
      D Dhat O hClosure hExterior hFront hp hp2 γ a hγ ha hne U hU hΓU C hC hCD
  refine ⟨G,he,?_⟩
  intro bE hB hBSym hCO
  obtain ⟨hCritical,hFull,δ,W,hW,hδ,hΓW,hWU,α,hA,hsym,hhom,hext,hOldK⟩ :=
    hAll bE hB hBSym hCO
  have hM := exists_actual_matched_whole_collar_green
    D Dhat hClosure C hC hA _ W hW hΓW hsym hhom
  exact ⟨hCritical,hFull,δ,W,hW,hδ,hΓW,hWU,α,hA,hsym,hhom,hext,hM,
    actual_matched_collar_green_metric_density D Dhat g hg hA _ W hM,hOldK⟩

end WeightedCalderon.PhysicalExterior
