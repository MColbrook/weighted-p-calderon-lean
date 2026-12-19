module
public import SmoothPhysicalAtlas
public import SmoothKernelSmoothingSymbol

/-! A genuine physical boundary kernel in local coordinates has an actual
smoothing symbol. The input surface-density factor is the normDet Jacobian
appearing in the exact area formula. Compact coordinate cutoffs derive all
global smoothness and support properties, including at the chart edge.
No coordinate kernel, symbol or derivative certificate is supplied.
Codex AI; reuses the attributed Mathlib Fourier and
PDEAtlas physical area/Jacobian proofs and earlier project support gluing. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff SchwartzMap FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {Ω : Set (Space (m+1))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]

def chartCoordinateKernel (i : Fin A.N)
    (K : Space (m+1) × Space (m+1) → ℂ) (ρ σ : Space m → ℝ)
    (q : Space m × Space m) : ℂ :=
  (ρ q.1 : ℂ) * (σ q.2 * chartBoundaryJacobian (m := m) (Ω := Ω) i q.2 : ℝ) *
    K (chartBoundaryParametrization (m := m) (Ω := Ω) i q.1,
      chartBoundaryParametrization (m := m) (Ω := Ω) i q.2)

theorem chartCoordinateKernel_smooth_compact (i : Fin A.N)
    (hs : ContDiff ℝ ∞ (A.chart i).symm)
    (K : Space (m+1) × Space (m+1) → ℂ) (hK : ContDiff ℝ ∞ K)
    (ρ σ : Space m → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hσ : ContDiff ℝ ∞ σ) (hσc : HasCompactSupport σ)
    (hσU : tsupport σ ⊆ chartBoundaryParameterDomain (m := m) (Ω := Ω) i) :
    ContDiff ℝ ∞ (chartCoordinateKernel i K ρ σ) ∧
      HasCompactSupport (chartCoordinateKernel i K ρ σ) ∧
      tsupport (chartCoordinateKernel i K ρ σ) ⊆ tsupport ρ ×ˢ tsupport σ := by
  have hJ := smooth_compact_localized_chartBoundaryJacobian i hs σ hσ hσc hσU
  have hp := smooth_chartBoundaryParametrization i hs
  have hleft : ContDiff ℝ ∞ (fun q : Space m × Space m => (ρ q.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hρ.comp contDiff_fst)
  have hright : ContDiff ℝ ∞ (fun q : Space m × Space m =>
      ((σ q.2 * chartBoundaryJacobian (m := m) (Ω := Ω) i q.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hJ.1.comp contDiff_snd)
  have hkernel := hK.comp ((hp.comp contDiff_fst).prodMk (hp.comp contDiff_snd))
  have hz : ∀ q ∉ tsupport ρ ×ˢ tsupport σ, chartCoordinateKernel i K ρ σ q = 0 := by
    intro q hq
    by_cases hqρ : q.1 ∈ tsupport ρ
    · have hqσ : q.2 ∉ tsupport σ := fun h => hq ⟨hqρ,h⟩
      simp [chartCoordinateKernel,image_eq_zero_of_notMem_tsupport hqσ]
    · simp [chartCoordinateKernel,image_eq_zero_of_notMem_tsupport hqρ]
  have hc := BoundaryRapid.hasCompactSupport_of_zero_off_compact
    (tsupport ρ ×ˢ tsupport σ) (hρc.prod hσc) (chartCoordinateKernel i K ρ σ) hz
  refine ⟨hleft.mul hright |>.mul hkernel,hc,?_⟩
  exact closure_minimal (fun q hq => by
    by_contra h
    exact hq (hz q h)) (hρc.prod hσc).isClosed

theorem exists_chartCoordinateKernel_smoothing_symbol (i : Fin A.N)
    (hs : ContDiff ℝ ∞ (A.chart i).symm)
    (K : Space (m+1) × Space (m+1) → ℂ) (hK : ContDiff ℝ ∞ K)
    (ρ σ : Space m → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hσ : ContDiff ℝ ∞ σ) (hσc : HasCompactSupport σ)
    (hσU : tsupport σ ⊆ chartBoundaryParameterDomain (m := m) (Ω := Ω) i) :
    ∃ a : Space m × Space m → ℂ, OscillatoryKernel.IsSmoothingSymbol a ∧
      (∀ x ξ : Space m, a (x,ξ) =
        ∫ y : Space m,
          Complex.exp (((-2 * Real.pi * inner ℝ y ξ : ℝ) : ℂ) * Complex.I) *
            chartCoordinateKernel i K ρ σ (x,x-y)) ∧
      ∀ (u : 𝓢(Space m,ℂ)) (x : Space m),
        (∫ z : Space m, chartCoordinateKernel i K ρ σ (x,z) * u z) =
          OscillatoryKernel.quantization a u x := by
  have h := chartCoordinateKernel_smooth_compact i hs K hK ρ σ hρ hρc hσ hσc hσU
  exact OscillatoryKernel.exists_smoothing_symbol_kernel_realization
    (chartCoordinateKernel i K ρ σ) h.2.1 h.1

end WeightedCalderon.GreenSource
