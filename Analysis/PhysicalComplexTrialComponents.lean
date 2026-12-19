module
public import PhysicalChartLaplacianCovariance

/-! Actual real trial tests and their true metric Laplacian readout.
These are genuine compact ambient tests obtained from the already
constructed complex trial, not assumed boundary/DirichletData states.
The local scalar covariance is proved for each actual linear component.
New Codex AI; prior source attribution retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set TopologicalSpace SobolevSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

def physicalComplexTrialComponent
    (φ : 𝓓((⊤ : Opens (Space n)),ℂ)) (L : ℂ →L[ℝ] ℝ) : 𝓓((⊤ : Opens (Space n)),ℝ) :=
  ⟨L ∘ φ.toFun,L.contDiff.comp φ.contDiff,φ.hasCompactSupport.comp_left (map_zero L),subset_univ _⟩

theorem physicalComplexTrialComponent_tsupport
    (φ : 𝓓((⊤ : Opens (Space n)),ℂ)) (L : ℂ →L[ℝ] ℝ) :
    tsupport (physicalComplexTrialComponent φ L).toFun ⊆ tsupport φ.toFun := by
  apply closure_mono
  intro x hx hz
  apply hx
  change L (φ.toFun x)=0
  rw [hz,map_zero]

theorem physicalComplexTrialComponent_laplace_chart [NeZero n]
    (Ψ : OpenPartialHomeomorph (Space n) (Space n))
    (hΨ : ContDiffOn ℝ ∞ Ψ Ψ.source) (hΨi : ContDiffOn ℝ ∞ Ψ.symm Ψ.target)
    (g : CalderonN.MetricField n) (hg : CalderonN.SmoothMetric Ψ.target g)
    (φ : 𝓓((⊤ : Opens (Space n)),ℂ)) (V : Space n → ℂ)
    (hRead : EqOn (φ.toFun ∘ Ψ) V Ψ.source)
    (L : ℂ →L[ℝ] ℝ) {z : Space n} (hz : z∈Ψ.source) :
    CalderonN.laplace g (physicalComplexTrialComponent φ L).toFun (Ψ z)=
      CalderonN.laplace (CalderonN.pullbackMetric g Ψ) (L ∘ V) z := by
  have hCov := physical_laplace_pullback_local_chart Ψ hΨ hΨi g hg
    (physicalComplexTrialComponent φ L).toFun (physicalComplexTrialComponent φ L).contDiff.contDiffOn hz
  rw [← hCov]
  apply CalderonN.laplace_congrOn Ψ.open_source (fun _ _ => rfl) ?_ hz
  intro x hx
  exact congrArg L (hRead hx)

end WeightedCalderon.GreenSource
