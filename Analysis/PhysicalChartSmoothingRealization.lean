module
public import PhysicalChartCoordinateKernel
public import PhysicalChartSchwartzLift

/-! Exact physical-surface realization of the boundary coordinate symbol.
The actual area formula and a constructed compact physical lift identify
the Fourier quantization on EVERY Schwartz input. The genuine input surface
Jacobian is retained, with no Lebesgue substitution for surface measure.
Codex AI; attributed pinned area, cutoff and Fourier
proofs are reused. This is a physical kernel theorem, not yet a DN premise. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff SchwartzMap FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {Ω : Set (Space (m+1))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]

theorem exists_physical_chart_smoothing_realization (i : Fin A.N)
    (he : ContDiff ℝ ∞ (A.chart i))
    (hs : ContDiff ℝ ∞ (A.chart i).symm)
    (K : Space (m+1) × Space (m+1) → ℂ) (hK : ContDiff ℝ ∞ K)
    (ρ σ : Space m → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρU : tsupport ρ ⊆ chartBoundaryParameterDomain (m := m) (Ω := Ω) i)
    (hσ : ContDiff ℝ ∞ σ) (hσc : HasCompactSupport σ)
    (hσU : tsupport σ ⊆ chartBoundaryParameterDomain (m := m) (Ω := Ω) i) :
    ∃ (κ : Space (m+1) → ℝ) (a : Space m × Space m → ℂ),
      ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧ tsupport κ ⊆ (A.chart i).source ∧
      OscillatoryKernel.IsSmoothingSymbol a ∧
      (∀ x ξ : Space m, a (x,ξ) =
        ∫ y : Space m,
          Complex.exp (((-2 * Real.pi * inner ℝ y ξ : ℝ) : ℂ) * Complex.I) *
            chartCoordinateKernel i K ρ σ (x,x-y)) ∧
      ∀ (u : 𝓢(Space m,ℂ)) (x : Space m),
        ContDiff ℝ ∞ (chartSchwartzPhysicalLift i κ σ u) ∧
        HasCompactSupport (chartSchwartzPhysicalLift i κ σ u) ∧
        tsupport (chartSchwartzPhysicalLift i κ σ u) ⊆ (A.chart i).source ∧
        (∀ v ∈ chartBoundaryParameterDomain (m := m) (Ω := Ω) i,
          chartSchwartzPhysicalLift i κ σ u
            (chartBoundaryParametrization (m := m) (Ω := Ω) i v) =
              (σ v : ℂ) * u v) ∧
        Integrable (fun y =>
          K (chartBoundaryParametrization (m := m) (Ω := Ω) i x,y) *
            chartSchwartzPhysicalLift i κ σ u y) (surfaceMeasure Ω) ∧
        (ρ x : ℂ) * (∫ y,
          K (chartBoundaryParametrization (m := m) (Ω := Ω) i x,y) *
            chartSchwartzPhysicalLift i κ σ u y ∂surfaceMeasure Ω) =
              OscillatoryKernel.quantization a u x := by
  obtain ⟨κ,hκ,hκc,hκsource,hLift⟩ :=
    exists_chartSchwartzPhysicalLift i he hs σ hσ hσc hσU
  obtain ⟨a,ha,haFormula,haQuantization⟩ :=
    exists_chartCoordinateKernel_smoothing_symbol i hs K hK ρ σ hρ hρc hσ hσc hσU
  refine ⟨κ,a,hκ,hκc,hκsource,ha,haFormula,?_⟩
  intro u x
  have hB := hLift u
  let p := chartBoundaryParametrization (m := m) (Ω := Ω) i
  let f : Space (m+1) → ℂ := fun y => K (p x,y) * chartSchwartzPhysicalLift i κ σ u y
  have hf : Continuous f :=
    (hK.continuous.comp (continuous_const.prodMk continuous_id)).mul hB.1.continuous
  have hfc : HasCompactSupport f := hB.2.1.mul_left
  have hfs : tsupport f ⊆ (A.chart i).source :=
    tsupport_mul_subset_right.trans hB.2.2.1
  have hArea := physical_chart_surface_integral_of_compact_support i f hf hfc hfs
  refine ⟨hB.1,hB.2.1,hB.2.2.1,hB.2.2.2,hArea.1,?_⟩
  change (ρ x : ℂ) * (∫ y,f y ∂surfaceMeasure Ω) = _
  rw [hArea.2.2,← integral_const_mul]
  calc
    (∫ v in chartBoundaryParameterDomain (m := m) (Ω := Ω) i,
        (ρ x : ℂ) *
          (chartBoundaryJacobian (m := m) (Ω := Ω) i v • f (p v))) =
      ∫ v in chartBoundaryParameterDomain (m := m) (Ω := Ω) i,
        chartCoordinateKernel i K ρ σ (x,v) * u v := by
      apply setIntegral_congr_fun (isOpen_chartBoundaryParameterDomain i).measurableSet
      intro v hv
      dsimp only [f]
      rw [RCLike.real_smul_eq_coe_mul,hB.2.2.2 v hv]
      simp only [chartCoordinateKernel,Complex.ofReal_mul]
      dsimp only [p]
      ac_rfl
    _ = ∫ v : Space m, chartCoordinateKernel i K ρ σ (x,v) * u v := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro v hv
      have hσv : σ v = 0 := by
        by_contra h
        exact hv (hσU (subset_tsupport σ h))
      simp [chartCoordinateKernel,hσv]
    _ = OscillatoryKernel.quantization a u x := haQuantization u x

end WeightedCalderon.GreenSource
