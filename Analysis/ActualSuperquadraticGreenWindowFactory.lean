module
public import ActualSuperquadraticGreenWindowData
/-! Construct actual compact Green-window data from the original coupled source hypotheses. Every field is a proved output of the compact source/model/native Green factory, not a caller inverse or geometry certificate. Codex AI; attributed genuine source/Green construction reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource WeightedCalderon.ExteriorHilbert
open WeightedCalderon.ConductivityMetric WeightedCalderon.Accessibility
open MeasureTheory Set Filter TopologicalSpace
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

theorem exists_actual_superquadratic_green_window_data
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
    (K : Set X) (hK : IsCompact K) (hKT : K⊆T) :
    let hΓO : frontier (Dhat.carrier : Set X)⊆frontier (O : Set X) := by
      rw [hFront]
      exact subset_union_right
    Nonempty (SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T g K) := by
  dsimp only
  obtain ⟨_δ,W,hW,_hδ,_hK0W,hWc,hWA,hWT,hWD,_hBand,G,hG,hRead,
    gK,hgK,hMatch,α,hA,w,hCoverage,hGreen⟩ :=
    exists_actual_superquadratic_compact_green_window
      D Dhat O hn hClosure hExterior hFront hp γ a hγ ha hne bE hB hBsym
        T hT hTD hTA hΓT g hg hMatchD hMatchO K hK hKT
  exact ⟨{ sourceRoom := ⟨W,hW⟩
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
           green := hGreen }⟩

end WeightedCalderon.PhysicalExterior
