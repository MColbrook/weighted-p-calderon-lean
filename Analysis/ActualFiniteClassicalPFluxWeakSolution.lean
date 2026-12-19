module
public import ActualC1DivergenceCompactTests
public import ActualC1BoundaryDatum
public import CompactWeakDensity
public import ClassicalNoncriticalEquation
/-! A literal classical noncritical p-flux equation for a C1 coefficient
and C2 scalar is the ORIGINAL weak equation against EVERY W01p test.
The true flux lies in the conjugate Lp space by compact bounds, and
the actual compact-test IBP is extended by the genuine closure.
No infinite smoothness or weak-equation certificate is input. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
open Set MeasureTheory
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Gradient ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_C1_weighted_pflux_classical_isWeakSolution {n : ℕ} [NeZero n]
    (D : SmoothBoundedDomain n) (p : ℝ) (hp : 1<p)
    (Gamma F : Space n → ℝ)
    (hGamma : ContDiff ℝ 1 Gamma) (hF : ContDiff ℝ 2 F)
    (hNonzero : ∀ x∈(D.carrier : Set (Space n)),gradient F x≠0)
    (hDiv : ∀ x∈(D.carrier : Set (Space n)),
      PDE.divergence (fun y => flux p (Gamma y) (gradient F y)) x=0) :
    IsWeakSolution D.carrier p Gamma F (gradient F) := by
  have hGrad : ContDiff ℝ 1 (gradient F) :=
    (InnerProductSpace.toDual ℝ (Space n)).symm.toContinuousLinearEquiv.contDiff.comp
      (hF.fderiv_right (m := 1) (by norm_num))
  have hFluxC : Continuous (fun y => flux p (Gamma y) (gradient F y)) :=
    continuous_weighted_flux p hp Gamma (gradient F) hGamma.continuous hGrad.continuous
  have hFlux1 : ContDiffOn ℝ 1 (fun y => flux p (Gamma y) (gradient F y))
      (D.carrier : Set (Space n)) := by
    intro x hx
    have hq : ContDiffAt ℝ 1
        (fun y => Gamma y • flux p 1 (gradient F y)) x :=
      hGamma.contDiffAt.smul
        ((contDiffAt_flux p 1 (gradient F x) (hNonzero x hx) (n := 1)).comp x
          hGrad.contDiffAt)
    convert hq.contDiffWithinAt using 1
    ext y
    simp only [flux,one_mul,smul_smul]
  exact isWeakSolution_of_compact_tests_and_flux_memLp p hp Gamma F (gradient F)
    (actual_global_C1_memW1p D p F (hF.of_le (by norm_num)))
    (continuousOn_closure_gradient_memLp D _ hFluxC.continuousOn _)
    (actual_C1_divergence_zero_compact_tests D.carrier _ hFlux1 hDiv)

end WeightedCalderon.Nonlinear
end
