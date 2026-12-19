module
public import ActualMatchedCollarMetricGreen
public import ActualSuperquadraticMatchedResidual

/-! SOURCE-ONLY p>2 actual physical measured Green construction.
The SAME G/M/L-derived enlarged H01 Q, its real supported-exterior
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

theorem exists_actual_superquadratic_measured_collar_metric_green_distribution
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
              (sourceExtension (O : Set (Space (m+1))) J hJ F)).1.val) ∧
        ActualMatchedCollarGreenConclusions D Dhat C hC hA Q W ∧
        ActualMatchedCollarMetricGreenConclusions D Dhat g hg hA Q W := by
  dsimp only
  obtain ⟨δ,W,hW,hδ,hΓW,hWU,G,he,α,hA,hsym,hhom,hext⟩ :=
    exists_actual_superquadratic_matched_collar_residual
      D Dhat O hClosure hExterior hFront hp γ a hγ ha hne U hU hΓU
        C hC hCD bE hB hBSym hCO
  have hM := exists_actual_matched_whole_collar_green
    D Dhat hClosure C hC hA _ W hW hΓW hsym hhom
  exact ⟨δ,W,hW,hδ,hΓW,hWU,G,he,α,hA,hsym,hhom,hext,hM,
    actual_matched_collar_green_metric_density D Dhat g hg hA _ W hM⟩

end WeightedCalderon.PhysicalExterior
