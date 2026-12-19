module

public import OriginalFluxLp
public import CompactWeakDensity
public import PDEAtlasRepresentatives
public import GeometricTrace
public import WeakDirichletWellposed

/-!
# Actual original-p native compact equations give the full original weak solution

The literal original nonlinear flux is proved to belong to the true dual
Lp space. Genuine compact-test density then gives the equation for every
actual W0,1,p test. The native affine trace is identified with the source's
simultaneous smooth value/gradient closure, including a.e. datum matching.
All graph/weak-model and density bridges are proved in the cited imports.
No C1 gradient regularity is assumed or concluded.
Author of this assembly: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace WeakProblem
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem original_weak_solution_of_native_compact_tests {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ)
    (P V : WkpSpaceOn n 1 (ENNReal.ofReal p) (D.carrier : Set (Space n)))
    (hPbase : (wkpBaseCoordinateCLM P : Space n → ℝ) =ᵐ[domainMeasure n D.carrier] f)
    (hPgrad : (wkpGradientCLM P : Space n → Space n) =ᵐ[domainMeasure n D.carrier] gradient f)
    (hV0 : V-P ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := ENNReal.ofReal p)
      (Ω := (D.carrier : Set (Space n))))
    (hcompact : ∀ ψ : TestFunctionOn n (D.carrier : Set (Space n)),
      (∫ x, ⟪(γ x * ‖wkpGradientCLM V x‖ ^ (p - 2)) • wkpGradientCLM V x, gradient ψ.1.toFun x⟫_ℝ
        ∂domainMeasure n D.carrier) = 0) :
    IsWeakSolution D.carrier p γ (atlasValue V) (atlasGradient V) ∧
      SameTrace D.carrier p (atlasValue V) f (atlasGradient V) (gradient f) := by
  letI : NeZero n := ⟨by omega⟩
  have hVmem := atlasSobolev_memW1p V
  have hPmem := atlasSobolev_memW1p P
  have hflux := original_flux_memLp_dual_of_smooth_weight D p hp γ hγ
    (atlasGradient V) hVmem.gradient_memLp
  have hzero (ψ : SmoothTest D.carrier) :
      (∫ x : Space n, ⟪flux p (γ x) (atlasGradient V x), gradient (ψ : Space n → ℝ) x⟫_ℝ) = 0 := by
    have hz := hcompact (atlasTestOfSmooth ψ)
    change (∫ x, ⟪flux p (γ x) (atlasGradient V x), gradient (ψ : Space n → ℝ) x⟫_ℝ
      ∂volume.restrict (D.carrier : Set (Space n))) = 0 at hz
    have heq : (∫ x, ⟪flux p (γ x) (atlasGradient V x), gradient (ψ : Space n → ℝ) x⟫_ℝ
        ∂volume.restrict (D.carrier : Set (Space n))) =
        ∫ x, ⟪flux p (γ x) (atlasGradient V x), gradient (ψ : Space n → ℝ) x⟫_ℝ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hs : x ∉ tsupport (ψ : Space n → ℝ) := fun h => hx (ψ.tsupport_subset h)
      simp only [gradient, fderiv_of_notMem_tsupport ℝ hs, map_zero, inner_zero_right]
    exact heq.symm.trans hz
  have hsolution := Nonlinear.isWeakSolution_of_compact_tests_and_flux_memLp p hp γ
    (atlasValue V) (atlasGradient V) hVmem hflux hzero
  have htrace : SameTrace D.carrier p (atlasValue V) (atlasValue P) (atlasGradient V) (atlasGradient P) := by
    apply (hasZeroTrace_iff_atlasW0 (hVmem.sub hPmem)).mpr
    rw [MemW1p.toAtlasSobolev_sub hVmem hPmem, atlasSobolev_roundTrip, atlasSobolev_roundTrip]
    exact hV0
  refine ⟨hsolution, ?_⟩
  apply hasZeroTrace_congr_ae (g := fun x => atlasGradient V x - atlasGradient P x)
    (h := fun x => atlasGradient V x - gradient f x)
    (u := fun x => atlasValue V x - atlasValue P x)
    (v := fun x => atlasValue V x - f x) ?_ ?_ htrace
  · filter_upwards [hPbase] with x hx
    exact congrArg (fun z => atlasValue V x - z) hx
  · filter_upwards [hPgrad] with x hx
    exact congrArg (fun z => atlasGradient V x - z) hx


end WeightedCalderon.CriticalRegularity
