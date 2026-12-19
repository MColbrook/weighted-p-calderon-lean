module
public import PhysicalComplexTrialComponents

/-! Genuine GLOBAL physical metric residual of compact finite-layer trials.
The physical chart and actual normal block are explicit geometric inputs
here, supplied by the source-only factory. All physical tests, global
support, exact boundary phase and Laplacian estimates are derived from
the real coefficient/profile construction. Zero outside the TRUE compact
support and the physical inward-side identity discharge all off-collar
points. No residual, smooth-extension or unknown solution certificate.
New Codex AI; attributed pinned residual/locality
and accepted physical test/covariance foundations are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set TopologicalSpace SobolevSpace
open WeightedCalderon.WeakProblem
open CalderonPatch.BoundaryLayer
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance physicalFiniteLayerResidualDim : NeZero (m+1) := ⟨by omega⟩

theorem exists_physical_finite_layer_residual
    {Ω : Set (Space (m+1))}
    (Ψ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hΨ : ContDiffOn ℝ ∞ Ψ Ψ.source) (hΨi : ContDiffOn ℝ ∞ Ψ.symm Ψ.target)
    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric univ g)
    (hG : CalderonN.SmoothMetric Ψ.source (CalderonN.pullbackMetric g Ψ))
    (hN : CalderonPatch.HasNormalMetricBlock 0 (CalderonN.pullbackMetric g Ψ) Ψ.source)
    (hside : ∀ z∈Ψ.source,Ψ z∈Ω ↔ 0 < z 0)
    {U : Set (Space m)} (hU : IsOpen U)
    (hFace : MapsTo (fun y : Space m => signedLayerCoordinates (y,(0 : ℝ))) U Ψ.source)
    (ξ : Fin m → ℝ) (hξ : ξ≠0) {K : Set (Space m)} (hK : IsCompact K) (hKU : K⊆U)
    (a : Space m → ℂ) (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y∉K,a y=0)
    (η : ContDiffBump (0 : ℝ))
    (hTube : K ×ˢ Icc (-η.rOut) η.rOut ⊆ signedLayerCoordinates ⁻¹' Ψ.source) (M : ℕ) :
    let B := boundaryLayerCoefficientsOfMetric Ψ.open_source (CalderonN.pullbackMetric g Ψ) hG hFace ξ hξ
    ∃ C : ℝ,0 ≤ C ∧ ∀ h : ℝ,0 < h → h≤1 →
      ∃ φ : 𝓓((⊤ : Opens (Space (m+1))),ℂ),
        φ.toFun=physicalChartZeroExtension Ψ (B.finiteWave a η M h ∘ signedLayerCoordinates.symm) ∧
        tsupport φ.toFun ⊆ Ψ '' (signedLayerCoordinates '' (K ×ˢ Icc (-η.rOut) η.rOut)) ∧
        (∀ z∈Ψ.source,φ.toFun (Ψ z)=B.finiteWave a η M h (signedLayerCoordinates.symm z)) ∧
        (∀ y : Space m,signedLayerCoordinates (y,0)∈Ψ.source →
          φ.toFun (Ψ (signedLayerCoordinates (y,0)))=tangentialWave ξ h y*a y) ∧
        ∀ x∈Ω,‖(h : ℂ)^2 *
          (⟨-CalderonN.laplace g (physicalComplexTrialComponent φ Complex.reCLM).toFun x,
            -CalderonN.laplace g (physicalComplexTrialComponent φ Complex.imCLM).toFun x⟩ : ℂ)‖ ≤ C*h^(M+1) := by
  let B := boundaryLayerCoefficientsOfMetric Ψ.open_source (CalderonN.pullbackMetric g Ψ) hG hFace ξ hξ
  have hRect : K ×ˢ Icc 0 η.rOut ⊆ signedLayerCoordinates ⁻¹' Ψ.source := by
    intro z hz
    exact hTube ⟨hz.1,⟨(neg_nonpos.mpr η.rOut_pos.le).trans hz.2.1,hz.2.2⟩⟩
  obtain ⟨C,hC,hRes⟩ := exists_signed_finiteWave_laplace_bound Ψ.open_source
    (CalderonN.pullbackMetric g Ψ) hG hN hU hFace ξ hξ hK hKU a ha ha0 η hRect M
  refine ⟨C,hC,?_⟩
  intro h hh hh1
  obtain ⟨φ,hφ,hSupp,hRead,hBoundary⟩ := exists_physical_finite_layer_test hU B hK hKU Ψ hΨi a ha ha0 η hTube M h
  refine ⟨φ,hφ,hSupp,hRead,hBoundary,?_⟩
  have hRead' : EqOn (φ.toFun ∘ Ψ) (B.finiteWave a η M h ∘ signedLayerCoordinates.symm) Ψ.source :=
    fun z hz => hRead z hz
  have hLap (L : ℂ →L[ℝ] ℝ) (z : Space (m+1)) (hz : z∈Ψ.source) :
      CalderonN.laplace g (physicalComplexTrialComponent φ L).toFun (Ψ z)=
        CalderonN.laplace (CalderonN.pullbackMetric g Ψ)
          (L ∘ B.finiteWave a η M h ∘ signedLayerCoordinates.symm) z :=
    physicalComplexTrialComponent_laplace_chart Ψ hΨ hΨi g (And.intro (fun i j => (hg.1 i j).mono (subset_univ _)) (fun x _ => hg.2 x (mem_univ x)))
      φ (B.finiteWave a η M h ∘ signedLayerCoordinates.symm) hRead' L hz
  intro x hx
  by_cases hxL : x∈Ψ '' (signedLayerCoordinates '' (K ×ˢ Icc (-η.rOut) η.rOut))
  · obtain ⟨z,hz,rfl⟩ := hxL
    obtain ⟨⟨y,t⟩,⟨hy,ht⟩,rfl⟩ := hz
    have hs : signedLayerCoordinates (y,t)∈Ψ.source := hTube ⟨hy,ht⟩
    have ht0 : 0 < t := by
      simpa only [signedLayerCoordinates_height] using (hside _ hs).mp hx
    rw [hLap Complex.reCLM _ hs,hLap Complex.imCLM _ hs]
    exact hRes y hy t ⟨ht0.le,ht.2⟩ h hh hh1
  · have hZero (L : ℂ →L[ℝ] ℝ) :
        CalderonN.laplace g (physicalComplexTrialComponent φ L).toFun x=0 :=
      image_eq_zero_of_notMem_tsupport (fun hL => hxL (hSupp
        (physicalComplexTrialComponent_tsupport φ L (CalderonN.tsupport_laplace_subset g _ hL))))
    rw [hZero Complex.reCLM,hZero Complex.imCLM]
    have hz : (⟨-0,-0⟩ : ℂ)=0 := by simp [Complex.ext_iff]
    rw [hz,mul_zero,norm_zero]
    exact mul_nonneg hC (pow_nonneg hh.le _)

end WeightedCalderon.GreenSource
