module
public import ActualNormalDriftPhysicalPoissonFiniteExpansion
public import PhysicalMatrixPoissonResponseSmoothness
public import PhysicalParametricCanonicalLayerComparison

/-! The genuine finite conormal expansion is transferred to ONE fixed
canonical physical DN response at scaled covectors. All transport orders,
scales and ellipticity witnesses are identified by actual weak uniqueness.
The frequency cutoff and its scaling invariance are constructed explicitly;
no asymptotic response or symbol certificate is input.
Codex AI; actual Dirichlet uniqueness and layers reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.DistributionRegularity
open scoped ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩
local instance : Fact (0<n+1) := ⟨by omega⟩

theorem actual_canonical_normal_drift_physical_response_full_finite_expansion
    (D : SmoothBoundedDomain (n+1))
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (Ψ : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨi : ContDiff ℝ ∞ Ψ.symm)
    (hSide : ∀ z∈Ψ.source,Ψ z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    (hG : SmoothMetric Ψ.source (pullbackMetric (matrixPrincipalMetric A) Ψ))
    (hNorm : HasNormalMetricBlock 0
      (pullbackMetric (matrixPrincipalMetric A) Ψ) Ψ.source)
    (χ : ContDiffBump (0 : X n))
    (ζ : 𝓓((⊤ : TopologicalSpace.Opens (X n)),ℂ))
    (hζ : tsupport ζ.toFun⊆{y | signedLayerCoordinates (y,(0:ℝ))∈Ψ.source})
    (η : ContDiffBump (0:ℝ))
    (hTube : tsupport ζ.toFun ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' Ψ.source)
    {F : Set (X n)} (hF : IsCompact F) (hFShell : ∀ ν∈F,χ.rOut<‖ν‖)
    {Y : Set (X n)} (hY : IsCompact Y)
    (hYFace : ∀ y∈Y,signedLayerCoordinates (y,(0:ℝ))∈Ψ.source)
    (R N : ℕ) :
    let B := actualNormalDriftParametricLayerCoefficients Ψ.open_source
      (pullbackMetric (matrixPrincipalMetric A) Ψ) hG
      (matrixChartFirstCoefficient A Ψ)
      (matrixChartFirstCoefficient_contDiffOn A hA Ψ hΨ hΨi hG)
    let a := frequencyCutoffAmplitude χ ζ.toFun
    let τ (M : ℕ) (h : ℝ) := physicalParametricLayerTrial B Ψ a η
      (ParametricLayerCoefficients.planePhase (fun ν : X n => ν)) M h
    ∀ {α0 : ℝ}
      (hUE0 : SobolevSpace.GraphSpace.AEUniformlyElliptic
        (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α0)
      (M0 : ℕ)
      (Wr0 : PhysicalPoissonComponent D A hA hUE0 Ψ (τ M0 1) Complex.reCLM)
      (Wi0 : PhysicalPoissonComponent D A hA hUE0 Ψ (τ M0 1) Complex.imCLM),
      ∃ C : ℝ,0≤C ∧ ∀ h : ℝ,0<h → h≤1 → ∀ ν∈F,∀ y∈Y,∀ j≤N,
        ‖iteratedFDeriv ℝ j (fun q : X n × X n =>
          h • (physicalPlaneDephase h q*
            physicalPairSolutionConormal D A Ψ Wr0.solution Wi0.solution (h⁻¹ • q.1,q.2))-
          ∑ k∈Finset.range ((R+N)+2*((N+1)+(N+1)+(n+1)+1)+1+1),(h:ℂ)^k*
            physicalMatrixTraceCoefficient Ψ A B a k q) (ν,y)‖≤C*h^R := by
  dsimp only
  intro α0 hUE0 M0 Wr0 Wi0
  let B := actualNormalDriftParametricLayerCoefficients Ψ.open_source
    (pullbackMetric (matrixPrincipalMetric A) Ψ) hG
    (matrixChartFirstCoefficient A Ψ)
    (matrixChartFirstCoefficient_contDiffOn A hA Ψ hΨ hΨi hG)
  let a := frequencyCutoffAmplitude χ ζ.toFun
  let M := (R+N)+2*((N+1)+(N+1)+(n+1)+1)+1
  obtain ⟨ha,hK₀,hK₀U,ha0,hProj⟩ := frequencyCutoffAmplitude_actual_support Ψ.source χ ζ hζ
  have hF0 : ∀ ν∈F,ν≠0 := by
    intro ν hν hz
    have hs := hFShell ν hν
    rw [hz,norm_zero] at hs
    linarith [χ.rOut_pos]
  obtain ⟨α,hUE,C,hC,hAll⟩ := exists_actual_normal_drift_physical_poisson_conormal_full_finite_expansion
    D A hA Ψ hΨ hΨi hSide hG hNorm hK₀ hK₀U a ha.contDiffOn ha0
      ζ.hasCompactSupport hProj η hTube hF hF0 hY hYFace R N
  refine ⟨C,hC,?_⟩
  intro h hh hh1
  obtain ⟨Wr,Wi,hBound⟩ := hAll h hh hh1
  let U := {ν : X n | χ.rOut<‖ν‖} ×ˢ {y | signedLayerCoordinates (y,(0:ℝ))∈Ψ.source}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).prod
    (Ψ.open_source.preimage (signedLayerCoordinates.continuous.comp
      (continuous_id.prodMk continuous_const)))
  have hSideInv : ∀ x∈Ψ.symm.source,x∈(D.carrier : Set (X (n+1))) ↔ 0<Ψ.symm x 0 := by
    intro x hx
    simpa only [Ψ.right_inv hx] using hSide (Ψ.symm x) (Ψ.map_target hx)
  have hFluxEq : EqOn
      (physicalPairSolutionConormal D A Ψ Wr.solution Wi.solution)
      (fun q : X n × X n => physicalPairSolutionConormal D A Ψ Wr0.solution Wi0.solution (h⁻¹ • q.1,q.2)) U := by
    intro q hq
    have hr := actual_physical_parametric_layer_canonical_scaled_response D A hA hUE hUE0 Ψ hSide B χ ζ.toFun η
      M M0 q.1 hq.1.le h hh hh1 Complex.reCLM
      (Wr.lifting q.1) (Wr0.lifting (h⁻¹ • q.1)) (Wr.solution q.1) (Wr0.solution (h⁻¹ • q.1))
      (Wr.lifting_eq q.1) (Wr0.lifting_eq (h⁻¹ • q.1)) (Wr.canonical q.1) (Wr0.canonical (h⁻¹ • q.1))
    have hi := actual_physical_parametric_layer_canonical_scaled_response D A hA hUE hUE0 Ψ hSide B χ ζ.toFun η
      M M0 q.1 hq.1.le h hh hh1 Complex.imCLM
      (Wi.lifting q.1) (Wi0.lifting (h⁻¹ • q.1)) (Wi.solution q.1) (Wi0.solution (h⁻¹ • q.1))
      (Wi.lifting_eq q.1) (Wi0.lifting_eq (h⁻¹ • q.1)) (Wi.canonical q.1) (Wi0.canonical (h⁻¹ • q.1))
    have hFront : Ψ (signedLayerCoordinates (q.2,0))∈frontier (D.carrier : Set (X (n+1))) :=
      inverse_chart_face_mem_frontier (D.carrier : Set (X (n+1))) Ψ.symm 0 hSideInv
        (signedLayerCoordinates (q.2,0)) ⟨hq.2,signedLayerCoordinates_height (q.2,0)⟩
    exact congrArg₂ (fun r i : ℝ => (r:ℂ)+Complex.I*(i:ℂ)) (hr.2 hFront) (hi.2 hFront)
  let f := fun q : X n × X n =>
    h • (physicalPlaneDephase h q*physicalPairSolutionConormal D A Ψ Wr.solution Wi.solution q)-
      ∑ k∈Finset.range (M+1),(h:ℂ)^k*
        physicalMatrixTraceCoefficient Ψ A B a k q
  let g := fun q : X n × X n =>
    h • (physicalPlaneDephase h q*
      physicalPairSolutionConormal D A Ψ Wr0.solution Wi0.solution (h⁻¹ • q.1,q.2))-
      ∑ k∈Finset.range (M+1),(h:ℂ)^k*
        physicalMatrixTraceCoefficient Ψ A B a k q
  have hEq : EqOn f g U := by
    intro q hq
    dsimp only [f,g]
    rw [hFluxEq hq]
  intro ν hν y hy j hj
  have hGerm : f=ᶠ[nhds (ν,y)] g :=
    Filter.mem_of_superset (hU.mem_nhds ⟨hFShell ν hν,hYFace y hy⟩) hEq
  change ‖iteratedFDeriv ℝ j g (ν,y)‖≤C*h^R
  rw [←(hGerm.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hBound ν hν y hy j hj

end WeightedCalderon.GreenSource
