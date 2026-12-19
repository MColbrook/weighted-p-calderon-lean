module
public import ActualMatrixNormalDriftClassicalAnnulus
public import NormalizedAnnulusExteriorCongruence
public import PhysicalAngularMixedJetReadout

/-! A true classical order-one symbol for ONE genuine canonical smooth-SPD
comparison DN plane response on the ACTUAL physical face. Every homogeneous
coefficient and every remainder seminorm is constructed from actual metric
transport, the real Poisson solve, and true conormal derivatives. The generic
pinned angular criterion is applied to ordinary mixed Frechet jets, not wave
energy. Codex AI; OpenAICalderon 606ebcb3 classical
angular expansion proof reused with its BSD-3-Clause attribution.
This uncut response is the one used in the genuine Schwartz operator reconstruction. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer CalderonPaper
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.DistributionRegularity
open scoped ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem actual_uncut_matrix_normal_drift_DN_classical_symbol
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
    (hχsmall : χ.rOut<(1/2:ℝ))
    {Y : Set (X n)} (hY : IsCompact Y)
    (hYFace : ∀ y∈Y,signedLayerCoordinates (y,(0:ℝ))∈Ψ.source) :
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
      (Wi0 : PhysicalPoissonComponent D A hA hUE0 Ψ (τ M0 1) Complex.imCLM)
      {β : ℝ}
      (hUER : SobolevSpace.GraphSpace.AEUniformlyElliptic
        (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) β)
      (Wr : PhysicalPoissonComponent D A hA hUER Ψ
        (physicalSimplePlaneLift Ψ (fun q : X n × X n => ζ.toFun q.2) η 1) Complex.reCLM)
      (Wi : PhysicalPoissonComponent D A hA hUER Ψ
        (physicalSimplePlaneLift Ψ (fun q : X n × X n => ζ.toFun q.2) η 1) Complex.imCLM),
      let s := physicalCanonicalDNPlaneSymbol D A Ψ Wr.solution Wi.solution
      let b (k : ℕ) (y ν : X n) :=
        physicalMatrixTraceCoefficient Ψ A B a k (ν,y)
      ∃ H : CompactClassicalAngularSymbol
        {y | signedLayerCoordinates (y,(0:ℝ))∈Ψ.source} Y 1 s,
        H.coefficient=homogeneousAngularCoefficient b := by
  dsimp only
  intro α0 hUE0 M0 Wr0 Wi0 β hUER Wr Wi
  let V := {y : X n | signedLayerCoordinates (y,(0:ℝ))∈Ψ.source}
  have hV : IsOpen V := Ψ.open_source.preimage
    (signedLayerCoordinates.continuous.comp (continuous_id.prodMk continuous_const))
  let B := actualNormalDriftParametricLayerCoefficients Ψ.open_source
    (pullbackMetric (matrixPrincipalMetric A) Ψ) hG
    (matrixChartFirstCoefficient A Ψ)
    (matrixChartFirstCoefficient_contDiffOn A hA Ψ hΨ hΨi hG)
  let a := frequencyCutoffAmplitude χ ζ.toFun
  let b (k : ℕ) (y ν : X n) :=
    physicalMatrixTraceCoefficient Ψ A B a k (ν,y)
  let s := physicalCanonicalDNPlaneSymbol D A Ψ Wr.solution Wi.solution
  have hs := physicalCanonicalDNPlaneSymbol_matrix_contDiffOn D A hA Ψ hΨ hΨi hSide hG hNorm hUER _ Wr Wi
  obtain ⟨ha,hK₀,hK₀U,ha0,hProj⟩ := frequencyCutoffAmplitude_actual_support Ψ.source χ ζ hζ
  have hBase := actualMetricLayerBase_open Ψ.open_source
  have hb (k : ℕ) : ContDiffOn ℝ ∞
      (physicalMatrixTraceCoefficient Ψ A B a k)
      (actualMetricLayerBase Ψ.source) :=
    physicalMatrixTraceCoefficient_contDiffOn Ψ hΨ hΨi A hA hG B
      hK₀ a ha.contDiffOn ha0 k
  have hsa (p : X n) (hp : p∈V) (ξ : X n) :
      ContDiffAt ℝ ∞ (Function.uncurry s) (p,ξ) :=
    hs.contDiffAt ((hV.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩)
  have hba (p : X n) (hp : p∈V) (k : ℕ) (ν : X n) (hν : ‖ν‖=1) :
      ContDiffAt ℝ ∞ (Function.uncurry (b k)) (p,ν) := by
    have hnz : ν≠0 := by intro hz; simpa [hz] using hν
    exact ((hb k).comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      (fun q hq => ⟨hq.2,hq.1⟩)).contDiffAt
        ((hV.prod isOpen_compl_singleton).mem_nhds ⟨hp,hnz⟩)
  let sCut := physicalCanonicalDNPlaneSymbol D A Ψ Wr0.solution Wi0.solution
  have hEq : EqOn (Function.uncurry s) (Function.uncurry sCut)
      (V ×ˢ {ξ | χ.rOut≤‖ξ‖}) :=
    physical_uncut_DN_plane_symbol_eq_cut_trial_on_exterior
      D A hA hUER hUE0 Ψ hSide B χ ζ.toFun η M0 Wr Wi Wr0 Wi0
  have hFullJets (Y' : Set (X n)) (hY' : IsCompact Y')
      (hYF' : ∀ p∈Y',signedLayerCoordinates (p,(0:ℝ))∈Ψ.source)
      (L N : ℕ) :
      ∃ C : ℝ,0≤C ∧ ∀ h : ℝ,0<h → h≤1 →
        ∀ ν : X n,ν∈unitAnnulus (X n) → ∀ p∈Y',∀ j≤N,
          ‖iteratedFDeriv ℝ j (fun q : X n × X n =>
            normalizedAnnulusRemainder s b L h q.2 q.1) (ν,p)‖≤C*h^L := by
    obtain ⟨C,hC,hBd⟩ := actual_canonical_normal_drift_physical_normalized_remainder_jets
      D A hA Ψ hΨ hΨi hSide hG hNorm χ ζ hζ η hTube hχsmall hY' hYF'
        L N hUE0 M0 Wr0 Wi0
    refine ⟨C,hC,?_⟩
    intro h hh hh1 ν hν p hp j hj
    rw [normalizedAnnulusRemainder_full_jets_eq_of_exterior_eq V hV s sCut b
      χ.rOut hχsmall hEq L j h hh hh1 ν p hν.1 (hYF' p hp)]
    exact hBd h hh hh1 ν hν p hp j hj
  have hpoint (p : X n) (hp : p∈V) (ν : X n) (hνl : (1/2:ℝ)≤‖ν‖) (hνu : ‖ν‖≤2)
      (L : ℕ) : ∃ C : ℝ,∀ h∈Ioc (0:ℝ) 1,‖normalizedAnnulusRemainder s b L h p ν‖≤C*h^L := by
    obtain ⟨C,hC,hBd⟩ := hFullJets {p} isCompact_singleton
      (by intro y hy;simpa only [mem_singleton_iff.mp hy,V,mem_setOf_eq] using hp) L 0
    refine ⟨C,fun h hh => ?_⟩
    simpa only [norm_iteratedFDeriv_zero,Prod.eta] using
      hBd h hh.1 hh.2 ν ⟨hνl,hνu⟩ p (mem_singleton _) 0 le_rfl
  have hjets (L j l : ℕ) : ∃ C : ℝ,0<C ∧ ∀ p∈Y,
      ∀ h∈Ioc (0:ℝ) 1,∀ ν : X n,‖ν‖=1 →
        ‖angularMixedJet j l (normalizedAnnulusRemainder s b L h) p ν‖≤C*h^L := by
    obtain ⟨C,hC,hBd⟩ := hFullJets Y hY hYFace L (j+l)
    refine ⟨C+1,by linarith,?_⟩
    intro p hp h hh ν hν
    let F := fun q : X n × X n => normalizedAnnulusRemainder s b L h q.2 q.1
    have hEval : ContDiffOn ℝ ∞ (fun q : X n × X n => s q.2 (h⁻¹ • q.1))
        (actualMetricLayerBase Ψ.source) :=
      hs.comp (contDiff_snd.prodMk ((contDiff_const (c := h⁻¹)).smul contDiff_fst)).contDiffOn
        (fun q hq => ⟨hq.2,mem_univ _⟩)
    have hSmooth : ContDiffOn ℝ ∞ F (actualMetricLayerBase Ψ.source) := by
      change ContDiffOn ℝ ∞ (fun q : X n × X n => h • s q.2 (h⁻¹ • q.1)-
        ∑ k∈Finset.range L,h^k • b k q.2 q.1) (actualMetricLayerBase Ψ.source)
      exact (hEval.const_smul h).sub
        (ContDiffOn.sum (fun k _ => (hb k).const_smul (h^k)))
    have hν0 : ν≠0 := by intro hz;simpa [hz] using hν
    have hMix := norm_angularMixedJet_le_swapped_joint hBase hSmooth p ν
      ⟨hν0,hYFace p hp⟩ j l
    exact (hMix.trans (hBd h hh.1 hh.2 ν (unitDirection_mem_unitAnnulus ν hν) p hp (j+l) le_rfl)).trans
      (mul_le_mul_of_nonneg_right (by linarith : C≤C+1) (pow_nonneg hh.1.le _))
  obtain ⟨cut,hCut,hCut0,hCut1,hCoeff,hHom,hRem⟩ :=
    classicalAngularExpansion_on_compact s b hV hY hYFace hsa hba hpoint hjets
  let H : CompactClassicalAngularSymbol V Y 1 s :=
    ⟨hs,cut,hCut,hCut0,hCut1,homogeneousAngularCoefficient b,
      fun k z hz => (hCoeff k z.1 hz.1 z.2 hz.2).contDiffWithinAt,
      fun k p _ ξ _ r hr => by simpa only [Int.cast_one] using hHom k p ξ hr,
      fun L j l => by
        obtain ⟨C,hC,hBound⟩ := hRem L j l
        refine ⟨C,hC,fun p hp ξ => ?_⟩
        have h := hBound p hp ξ
        unfold cutoffAngularRemainder at h
        simpa only [Int.cast_one] using h⟩
  exact ⟨H,rfl⟩

end WeightedCalderon.GreenSource
