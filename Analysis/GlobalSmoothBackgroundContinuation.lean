module

public import StrictMatchingRegionExtension
public import ConnectedMatchingCompletion

/-! Actual global physical continuation on a common connected regular region.
The maximal matching set is constructed as the connected component of the
interior of the actual background/weight equalizer. Its Green/source agreement
is DERIVED by genuine SAME-metric scalar UCP from the initial open match.
The actual touching-ball/frame/gauge extension excludes every interior frontier.
The topology theorem is applied, rather than supplied as a continuation premise.

Inputs are actual smooth positive weights, actual smooth noncritical nonlinear
solutions, true Green germs and ordinary-source smoothness, plus genuine initial
background/weight/Green agreement on a connected open region containing the
compact source cap. Deriving these regularity/initialization hypotheses from
physical nonlinear DN data is a separate application, not claimed here.
Reuse: attributed actual paired-source/Hessian/touching-ball, nonlinear gauge,
scalar Carleman UCP and maximal-component proofs. Author: Codex AI. -/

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

theorem exists_compact_observation_neighborhood
    {Ω : Set Y} (hΩ : IsOpen Ω) {P : Y} (hP : P ∈ Ω) :
    ∃ K : Compacts Y, (K : Set Y) ⊆ Ω ∧ (K : Set Y) ∈ 𝓝 P := by
  obtain ⟨r,hr,hBΩ⟩ := Metric.isOpen_iff.mp hΩ P hP
  let K : Compacts Y := ⟨closedBall P (r/2),isCompact_closedBall _ _⟩
  refine ⟨K,?_,closedBall_mem_nhds P (by positivity : 0 < r/2)⟩
  intro x hx
  apply hBΩ
  change dist x P < r
  have hd : dist x P ≤ r/2 := hx
  linarith

theorem global_agreement_of_smooth_noncritical_backgrounds_with_green_initialization
    (p : ℝ) (γ₁ γ₂ u₁ u₂ : Y → ℝ)
    (hn : 3 ≤ m+1) {Ω O : Set Y}
    (hΩ : IsOpen Ω) (hConn : IsConnected Ω)
    (hO : IsOpen O) (hOConn : IsConnected O) (hOΩ : O ⊆ Ω)
    (hp : 1 < p)
    (hγ₁ : ContDiffOn ℝ ∞ γ₁ Ω) (hγ₂ : ContDiffOn ℝ ∞ γ₂ Ω)
    (hu₁ : ContDiffOn ℝ ∞ u₁ Ω) (hu₂ : ContDiffOn ℝ ∞ u₂ Ω)
    (hγ₁pos : ∀ x ∈ Ω, 0 < γ₁ x) (hγ₂pos : ∀ x ∈ Ω, 0 < γ₂ x)
    (hn₁ : ∀ x ∈ Ω, gradient u₁ x ≠ 0)
    (hn₂ : ∀ x ∈ Ω, gradient u₂ x ≠ 0)
    (heq₁ : ∀ φ : SmoothTest ⟨Ω,hΩ⟩,
      (∫ x : Y, ⟪flux p (γ₁ x) (gradient u₁ x), gradient (φ : Y → ℝ) x⟫_ℝ) = 0)
    (heq₂ : ∀ φ : SmoothTest ⟨Ω,hΩ⟩,
      (∫ x : Y, ⟪flux p (γ₂ x) (gradient u₂ x), gradient (φ : Y → ℝ) x⟫_ℝ) = 0)
    {G₁ G₂ : Y × Y → ℝ}
    (hG₁ : CalderonN.GreenGerm Ω (linearizedMetric p γ₁ (gradient u₁)) G₁)
    (hG₂ : CalderonN.GreenGerm Ω (linearizedMetric p γ₂ (gradient u₂)) G₂)
    (Kcap : Compacts Y) (hCapO : (Kcap : Set Y) ⊆ O)
    {V : Set Y} (hV : IsOpen V) (hVne : V.Nonempty) (hVKcap : V ⊆ (Kcap : Set Y))
    (hSmooth₁ : ∀ (K : Compacts Y), (K : Set Y) ⊆ Ω →
      ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞ (compactKernelPotential K G₁ f) Ω)
    (hSmooth₂ : ∀ (K : Compacts Y), (K : Set Y) ⊆ Ω →
      ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞ (compactKernelPotential K G₂ f) Ω)
    (hWeightKnown : EqOn γ₁ γ₂ O) (hBackgroundKnown : EqOn u₁ u₂ O)
    (hGreenKnown : EqOn G₁ G₂ (CalderonN.OffDiagonal O)) :
    EqOn γ₁ γ₂ Ω ∧ EqOn u₁ u₂ Ω ∧ EqOn G₁ G₂ (CalderonN.OffDiagonal Ω) ∧
      ∀ f : 𝓓_{Kcap}(Y,ℝ),
        EqOn (compactKernelPotential Kcap G₁ f) (compactKernelPotential Kcap G₂ f) Ω := by
  obtain ⟨seed,hSeedO⟩ := hOConn.1
  let S : Set Y := {x | γ₁ x = γ₂ x ∧ u₁ x = u₂ x}
  let D : Set Y := Ω ∩ interior S
  have hD : IsOpen D := hΩ.inter isOpen_interior
  have hOD : O ⊆ D := by
    intro x hx
    refine ⟨hOΩ hx,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact Filter.mem_of_superset (hO.mem_nhds hx)
      (fun y hy => ⟨hWeightKnown hy,hBackgroundKnown hy⟩)
  have hSeedD : seed ∈ D := hOD hSeedO
  let W := connectedComponentIn D seed
  have hW : IsOpen W := hD.connectedComponentIn
  have hWConn : IsConnected W := isConnected_connectedComponentIn_iff.mpr hSeedD
  have hSeedW : seed ∈ W := mem_connectedComponentIn hSeedD
  have hWD : W ⊆ D := connectedComponentIn_subset D seed
  have hWΩ : W ⊆ Ω := fun x hx => (hWD hx).1
  have hOW : O ⊆ W := hOConn.2.subset_connectedComponentIn hSeedO hOD
  have hWeightW : EqOn γ₁ γ₂ W := fun x hx => (interior_subset (hWD hx).2).1
  have hBackgroundW : EqOn u₁ u₂ W := fun x hx => (interior_subset (hWD hx).2).2
  have hCapW : (Kcap : Set Y) ⊆ W := hCapO.trans hOW
  have hMetricW := linearizedMetric_eqOn_of_open_background_weight_agreement
    hW p γ₁ γ₂ u₁ u₂ hWeightW hBackgroundW
  have hg₁ := smoothMetric_linearized hΩ p hp γ₁ (gradient u₁) hγ₁
    (NonlinearRegularity.gradient_contDiffOn_infty Ω hΩ u₁ hu₁) hγ₁pos hn₁
  have hg₂ := smoothMetric_linearized hΩ p hp γ₂ (gradient u₂) hγ₂
    (NonlinearRegularity.gradient_contDiffOn_infty Ω hΩ u₂ hu₂) hγ₂pos hn₂
  have hg₁W : CalderonN.SmoothMetric W (linearizedMetric p γ₁ (gradient u₁)) :=
    ⟨fun i j => (hg₁.1 i j).mono hWΩ,fun x hx => hg₁.2 x (hWΩ hx)⟩
  have hg₂W : CalderonN.SmoothMetric W (linearizedMetric p γ₂ (gradient u₂)) :=
    ⟨fun i j => (hg₂.1 i j).mono hWΩ,fun x hx => hg₂.2 x (hWΩ hx)⟩
  have hGreenW := greenGerm_eqOn_offDiagonal_of_open_matching (by omega : 2 ≤ m+1)
    hW hWConn hO hOConn hOW hg₁W hg₂W
    (greenGerm_restrict_open hW hWΩ hG₁) (greenGerm_restrict_open hW hWΩ hG₂)
    hMetricW hGreenKnown
  have hExtend : ∀ P ∈ Ω, P ∈ closure W → P ∉ W →
      ∃ E : Set Y, IsPreconnected E ∧ (E ∩ W).Nonempty ∧ E ⊆ D ∧
        ∃ Q ∈ E, Q ∉ W := by
    intro P hP hPClosure hPNot
    obtain ⟨Kobs,hKobsΩ,hKobsP⟩ := exists_compact_observation_neighborhood hΩ hP
    obtain ⟨E,hE,hEConn,hWE,hEΩ,hγE,huE,hGE,hSourcesE,Q,hQE,hQNot⟩ :=
      exists_strict_matching_region_extension p γ₁ γ₂ u₁ u₂
        hn hΩ hConn hW hp hγ₁ hγ₂ hu₁ hu₂ hγ₁pos hγ₂pos hn₁ hn₂ heq₁ heq₂
        hG₁ hG₂ P hP hPClosure Kcap Kobs (hCapO.trans hOΩ) hKobsΩ hKobsP
        hV hVne hVKcap hSmooth₁ hSmooth₂ hWeightW hBackgroundW hGreenW hPNot
        hWConn hWΩ hCapW
    refine ⟨E,hEConn.2,⟨seed,hWE hSeedW,hSeedW⟩,?_,Q,hQE,hQNot⟩
    intro x hx
    refine ⟨hEΩ hx,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact Filter.mem_of_superset (hE.mem_nhds hx) (fun y hy => ⟨hγE hy,huE hy⟩)
  have hFill : W = Ω :=
    connected_matching_component_fills hD inter_subset_left hConn hSeedD hExtend
  have hγGlobal : EqOn γ₁ γ₂ Ω := hFill ▸ hWeightW
  have huGlobal : EqOn u₁ u₂ Ω := hFill ▸ hBackgroundW
  have hGGlobal : EqOn G₁ G₂ (CalderonN.OffDiagonal Ω) := hFill ▸ hGreenW
  exact ⟨hγGlobal,huGlobal,hGGlobal,fun f =>
    compact_kernel_potential_eqOn_of_green_eqOn hGGlobal Kcap (hCapO.trans hOΩ) f⟩

end WeightedCalderon.GreenSource
end
