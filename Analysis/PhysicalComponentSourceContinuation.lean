module

public import GlobalSmoothBackgroundContinuation
public import PhysicalComponentCompletion

/-! Actual continuation through the critical-set obstruction of a second
background. The first background is globally noncritical; the second is only
C1 on the physical domain, with actual C-infinity and Green/source data on its
literal regular component. The constructed common-region continuation proves
matching on that component. Genuine C1 gradient continuity and component
closure then prove that it fills the physical domain, and second-background
noncriticality is a CONCLUSION, not a global hypothesis.

Actual Green/background/weight initialization and the displayed regular-set
smoothness/source construction remain inputs. They are to be derived from
the original nonlinear PDE and physical DN bridge separately.
Reuse: attributed actual global source/frame/gauge continuation, actual
Frechet gradients, and PhysicalComponentCompletion/TopologyContinuation.
Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Metric Set TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff Distributions Gradient InnerProductSpace Topology
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

def sourceRegularComponent
    (Ω : TopologicalSpace.Opens Y) (u : Y → ℝ) (seed : Ω) : Set Y :=
  Subtype.val '' WeightedCalderon.Continuation.physicalRegularComponent Ω u seed

theorem sourceRegularComponent_isOpen
    (Ω : TopologicalSpace.Opens Y) (u : Y → ℝ)
    (hu : ContDiffOn ℝ 1 u (Ω : Set Y)) (seed : Ω) :
    IsOpen (sourceRegularComponent Ω u seed) := by
  letI : LocallyConnectedSpace Ω := Ω.isOpen.locallyConnectedSpace
  have hc : Continuous (fun x : Ω => gradient u x) :=
    continuousOn_iff_continuous_domRestrict.mp
      (WeightedCalderon.Continuation.continuousOn_gradient_of_C1 Ω u hu)
  have hR : IsOpen {x : Ω | gradient u x ≠ 0} :=
    (isClosed_eq hc continuous_const).isOpen_compl
  exact Ω.isOpen.isOpenMap_subtype_val _ hR.connectedComponentIn

theorem sourceRegularComponent_isConnected
    (Ω : TopologicalSpace.Opens Y) (u : Y → ℝ) (seed : Ω)
    (hSeed : gradient u seed ≠ 0) :
    IsConnected (sourceRegularComponent Ω u seed) := by
  change IsConnected
    (Subtype.val '' connectedComponentIn {x : Ω | gradient u x ≠ 0} seed)
  exact (isConnected_connectedComponentIn_iff.mpr hSeed).image Subtype.val
    continuous_subtype_val.continuousOn

theorem sourceRegularComponent_subset
    (Ω : TopologicalSpace.Opens Y) (u : Y → ℝ) (seed : Ω) :
    sourceRegularComponent Ω u seed ⊆ Ω := by
  rintro x ⟨y,hy,rfl⟩
  exact y.property

theorem global_agreement_from_actual_second_regular_component
    (p : ℝ) (γ₁ γ₂ u₁ u₂ : Y → ℝ)
    (hn : 3 ≤ m+1) (Ω : TopologicalSpace.Opens Y)
    (hConn : IsConnected (Ω : Set Y)) (hp : 1 < p)
    (hγ₁ : ContDiffOn ℝ ∞ γ₁ (Ω : Set Y))
    (hγ₂ : ContDiffOn ℝ ∞ γ₂ (Ω : Set Y))
    (hu₁ : ContDiffOn ℝ ∞ u₁ (Ω : Set Y))
    (hu₂ : ContDiffOn ℝ 1 u₂ (Ω : Set Y))
    (hγ₁pos : ∀ x ∈ Ω, 0 < γ₁ x) (hγ₂pos : ∀ x ∈ Ω, 0 < γ₂ x)
    (hn₁ : ∀ x ∈ Ω, gradient u₁ x ≠ 0)
    (heq₁ : ∀ φ : SmoothTest Ω,
      (∫ x : Y, ⟪flux p (γ₁ x) (gradient u₁ x), gradient (φ : Y → ℝ) x⟫_ℝ) = 0)
    (heq₂ : ∀ φ : SmoothTest Ω,
      (∫ x : Y, ⟪flux p (γ₂ x) (gradient u₂ x), gradient (φ : Y → ℝ) x⟫_ℝ) = 0)
    (seed : Ω) (hSeed : gradient u₂ seed ≠ 0)
    (hu₂Reg : ContDiffOn ℝ ∞ u₂ (sourceRegularComponent Ω u₂ seed))
    {G₁ G₂ : Y × Y → ℝ}
    (hG₁ : CalderonN.GreenGerm (sourceRegularComponent Ω u₂ seed)
      (linearizedMetric p γ₁ (gradient u₁)) G₁)
    (hG₂ : CalderonN.GreenGerm (sourceRegularComponent Ω u₂ seed)
      (linearizedMetric p γ₂ (gradient u₂)) G₂)
    {O : Set Y} (hO : IsOpen O) (hOConn : IsConnected O)
    (hOReg : O ⊆ sourceRegularComponent Ω u₂ seed)
    (Kcap : Compacts Y) (hCapO : (Kcap : Set Y) ⊆ O)
    {V : Set Y} (hV : IsOpen V) (hVne : V.Nonempty) (hVKcap : V ⊆ (Kcap : Set Y))
    (hSmooth₁ : ∀ (K : Compacts Y), (K : Set Y) ⊆ sourceRegularComponent Ω u₂ seed →
      ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞ (compactKernelPotential K G₁ f)
        (sourceRegularComponent Ω u₂ seed))
    (hSmooth₂ : ∀ (K : Compacts Y), (K : Set Y) ⊆ sourceRegularComponent Ω u₂ seed →
      ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞ (compactKernelPotential K G₂ f)
        (sourceRegularComponent Ω u₂ seed))
    (hWeightKnown : EqOn γ₁ γ₂ O) (hBackgroundKnown : EqOn u₁ u₂ O)
    (hGreenKnown : EqOn G₁ G₂ (CalderonN.OffDiagonal O)) :
    EqOn γ₁ γ₂ (Ω : Set Y) ∧ EqOn u₁ u₂ (Ω : Set Y) ∧
      EqOn (gradient u₁) (gradient u₂) (Ω : Set Y) ∧
      (∀ x ∈ Ω, gradient u₂ x ≠ 0) ∧
      EqOn G₁ G₂ (CalderonN.OffDiagonal (Ω : Set Y)) ∧
      ∀ f : 𝓓_{Kcap}(Y,ℝ),
        EqOn (compactKernelPotential Kcap G₁ f) (compactKernelPotential Kcap G₂ f)
          (Ω : Set Y) := by
  let C := sourceRegularComponent Ω u₂ seed
  have hC : IsOpen C := sourceRegularComponent_isOpen Ω u₂ hu₂ seed
  have hCConn : IsConnected C := sourceRegularComponent_isConnected Ω u₂ seed hSeed
  have hCΩ : C ⊆ Ω := sourceRegularComponent_subset Ω u₂ seed
  have hn₂C : ∀ x ∈ C, gradient u₂ x ≠ 0 := by
    rintro x ⟨y,hy,rfl⟩
    exact (connectedComponentIn_subset {z : Ω | gradient u₂ z ≠ 0} seed) hy
  have hMatch := global_agreement_of_smooth_noncritical_backgrounds_with_green_initialization
    p γ₁ γ₂ u₁ u₂ hn hC hCConn hO hOConn hOReg hp
    (hγ₁.mono hCΩ) (hγ₂.mono hCΩ) (hu₁.mono hCΩ) hu₂Reg
    (fun x hx => hγ₁pos x (hCΩ hx)) (fun x hx => hγ₂pos x (hCΩ hx))
    (fun x hx => hn₁ x (hCΩ hx)) hn₂C
    (nonlinear_compact_test_equation_mono Ω ⟨C,hC⟩ hCΩ p γ₁ u₁ heq₁)
    (nonlinear_compact_test_equation_mono Ω ⟨C,hC⟩ hCΩ p γ₂ u₂ heq₂)
    hG₁ hG₂ Kcap hCapO hV hVne hVKcap hSmooth₁ hSmooth₂
    hWeightKnown hBackgroundKnown hGreenKnown
  obtain ⟨hFill,huGlobal,hγGlobal,hGradGlobal,hn₂Global⟩ :=
    WeightedCalderon.Continuation.physical_component_match_exhausts_domain
      Ω hConn u₁ u₂ γ₁ γ₂ (hu₁.of_le (by simp)) hu₂ hn₁ seed hSeed
      hMatch.2.1 hMatch.1
  have hCGlobal : C = (Ω : Set Y) := by
    change Subtype.val '' WeightedCalderon.Continuation.physicalRegularComponent Ω u₂ seed = _
    rw [hFill]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x,hx⟩,mem_univ _,rfl⟩
  exact ⟨hγGlobal,huGlobal,hGradGlobal,hn₂Global,
    hCGlobal ▸ hMatch.2.2.1,hCGlobal ▸ hMatch.2.2.2⟩

end WeightedCalderon.GreenSource
end
