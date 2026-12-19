module
public import ActualSuperquadraticGreenWindowAccessors
public import ActualSuperquadraticResidualGreenWindows
public import ActualKernelCompactPotentialCoherence
/-! Construct actual compact Green-window data from the original coupled source hypotheses. Every field is a proved output of the compact source/model/native Green factory, not a caller inverse or geometry certificate. Codex AI; attributed genuine source/Green construction reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource WeightedCalderon.ExteriorHilbert
open WeightedCalderon.ConductivityMetric WeightedCalderon.Accessibility
open MeasureTheory Set Filter TopologicalSpace
open WeightedCalderon.DistributionRegularity
open scoped ENNReal Sobolev InnerProductSpace ContDiff Distributions
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
local notation "X" => Space (m+1)

theorem exists_actual_superquadratic_green_window_with_patched_potentials
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens X)
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set X)]
    (hn : 3 ≤ m+1)
    (hClosure : closure (D.carrier : Set X)⊆Dhat.carrier)
    (hExterior : (O : Set X)=(Dhat.carrier : Set X)\closure (D.carrier : Set X))
    (hFront : frontier (O : Set X)=frontier (D.carrier : Set X)∪frontier (Dhat.carrier : Set X))
    (hp : 2<p) (γ : X→ℝ) (a : X→X)
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set X)))
    (hne : ∀ x∈frontier (D.carrier : Set X),a x≠0)
    (bE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set X))
    (hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set X)) bE))
    (hBsym : ∀ u v : partialDirichletH1 O (frontier (Dhat.carrier : Set X)),
      exteriorMatrixForm O (frontier (Dhat.carrier : Set X)) bE u v=
        exteriorMatrixForm O (frontier (Dhat.carrier : Set X)) bE v u)
    (T : Set X) (hT : IsOpen T) (hTD : T⊆Dhat.carrier)
    (hTA : T⊆exteriorAccessible D.carrier a)
    (hΓT : frontier (D.carrier : Set X)⊆T)
    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric T g)
    (hMatchD : ∀ x∈(D.carrier : Set X)∩T,∀ i j,
      CalderonN.divergenceCoeff g x i j=LinearizedLocal.coefficient p γ a i j x)
    (hMatchO : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set X),
      x∈T → CalderonN.divergenceCoeff g x i j=bE i j x)
    (K : Set X) (hK : IsCompact K) (hKT : K⊆T) (H : X×X→ℝ) :
    let hΓO : frontier (Dhat.carrier : Set X)⊆frontier (O : Set X) := by
      rw [hFront]
      exact subset_union_right
    (∀ w : SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T g K,
      EqOn H w.kernel (CalderonN.OffDiagonal (w.room : Set X))) →
    ∃ w : SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T g K,
      let A := w1MatrixBase (globalSmoothTensorGraph Dhat
        (CalderonN.divergenceCoeff w.model)
        (smoothMetric_divergenceCoeff_global w.model w.smoothModel) 1)
      let R := matchedPhysicalSourceResidual (Nat.succ_pos m)
        Dhat.bounded A w.nativeElliptic w.source
      (∀ F H, ⟪baseCoordCLM (R F),H⟫_ℝ=⟪F,baseCoordCLM (R H)⟫_ℝ) ∧
      (∀ F,∀ σ : 𝓓((⊤ : Opens X),ℝ),tsupport σ.toFun⊆w.sourceRoom →
        ∀ u : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat.carrier : Set X),
          variableCoeffForm (multiplicationCoefficientOperator A) (R F)
       (cutoffH10 Dhat.carrier.isOpen σ u)=0) ∧
      (∀ f : SmoothTest Dhat.carrier,tsupport (f : X→ℝ)⊆w.room →
        ∃ v : X→ℝ,ContDiffOn ℝ ∞ v (w.room : Set X) ∧
          v=ᵐ[SobolevSpace.domainMeasure (m+1) (w.room : Set X)]
            (baseCoordCLM (w.source (nativeCompactTestSource (Dhat.carrier : Set X)
              (globalizeNativeTest f))) : X→ℝ) ∧
          ∀ x∈w.room,Integrable (fun y => H (x,y)*f y)
            (SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set X)) ∧
            (∫ y,H (x,y)*f y
              ∂SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set X))=v x) := by
  dsimp only
  intro hEq
  have hΓO : frontier (Dhat.carrier : Set X) ⊆ frontier (O : Set X) := by
    rw [hFront]; exact subset_union_right
  obtain ⟨_δ,W,hW,_hδ,_hK0W,hWc,hWA,hWT,hWD,_hBand,G,hG,hRead,
    gK,hgK,hMatch,α,hA,w,hCoverage,hGreen,hSymR,hR,hPotential⟩ :=
    exists_actual_superquadratic_compact_green_window_full_source_data
      D Dhat O hn hClosure hExterior hFront hp γ a hγ ha hne bE hB hBsym
        T hT hTD hTA hΓT g hg hMatchD hMatchO K hK hKT
  let w0 : SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T g K :=
    { sourceRoom := ⟨W,hW⟩
      compactSource := hWc
      accessibleSource := hWA
      sourceInside := hWT
      sourceInDomain := hWD
      gluing := G
      exterior := hG
      reading := hRead
      model := gK
      smoothModel := hgK
      modelMatches := hMatch
      ellipticity := α
      nativeElliptic := hA
      nativeWindow := w
      covers := hCoverage
      green := hGreen }
  letI : NeZero (m+1) := ⟨Nat.succ_ne_zero m⟩
  refine ⟨w0,hSymR,hR,?_⟩
  exact actual_kernel_compact_point_potential_transfer Dhat (w0.room : Set X)
    H w0.kernel (hEq w0) w0.source hPotential

end WeightedCalderon.PhysicalExterior
