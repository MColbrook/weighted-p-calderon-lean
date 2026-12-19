module
public import NativeScalarMatrixAction
public import ScalarMatrixLocalAdjoint
public import NewtonianResidualMass
import Mathlib.Tactic

/-! The actual Newtonian divergence defect is supported at the pole.
True local compact adjointness on the punctured room proves this statement;
no source law or point-supported certificate is supplied.
Codex AI; attributed native and compact-germ tools reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace PotentialTheory
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)

def newtonianMatrixDefect
    (hn : 0<n) (Ω : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j,ContDiff ℝ ∞ (a i j)) : 𝓓'(Ω,ℝ) :=
  let P : 𝓓'(Ω,ℝ) := Distribution.ofFun Ω (fundamentalSolution n)
    (volume.restrict (Ω : Set E)) ⊤
  let L : 𝓓(Ω,ℝ) →L[ℝ] 𝓓(Ω,ℝ) :=
    nativeLocalMatrixOperatorCLM hn Ω a (fun i j => (ha i j).contDiffOn)
  let F : 𝓓'(Ω,ℝ) := P.comp L
  let Q : 𝓓'(Ω,ℝ) := Distribution.ofFun Ω (newtonianCoefficientResidual a)
    (volume.restrict (Ω : Set E)) ⊤
  F-Q

theorem newtonianMatrixDefect_point_supported
    (hn : 0<n) (Ω : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j,ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x,a i j x=a j i x)
    (hR : LocallyIntegrableOn (newtonianCoefficientResidual a) (Ω : Set E)) :
    ∀ phi : 𝓓(Ω,ℝ),(phi : E → ℝ)=ᶠ[𝓝 (0 : E)] 0 →
      newtonianMatrixDefect hn Ω a ha phi=0 := by
  intro phi hzero
  have hPhi : LocallyIntegrableOn (fundamentalSolution n) (Ω : Set E) :=
    (locallyIntegrable_fundamentalSolution n).locallyIntegrableOn _
  let S : Set E := ({(0 : E)} : Set E)ᶜ
  have hS : IsOpen S := isClosed_singleton.isOpen_compl
  have hFun : ContDiffOn ℝ ∞ (fundamentalSolution n) S := by
    intro x hx
    exact (contDiffAt_fundamentalSolution n x
      (by simpa only [S,mem_compl_iff,mem_singleton_iff] using hx)).contDiffWithinAt
  have hSupp : tsupport (phi : E → ℝ)⊆S := by
    intro x hx
    change x∉({(0 : E)} : Set E)
    intro he
    have hx0 : x=0 := mem_singleton_iff.mp he
    subst x
    exact (notMem_tsupport_iff_eventuallyEq.mpr hzero) hx
  have hAdj := (local_scalarMatrixNegativeDivergence_compact_adjoint
    S hS a (fun i j => (ha i j).contDiffOn) (fundamentalSolution n) hFun
    phi phi.contDiff phi.hasCompactSupport hSupp).2.2
  have hTranspose : (fun i j => a j i)=a := by
    funext i j x
    exact (hs i j x).symm
  rw [hTranspose] at hAdj
  change Distribution.ofFun Ω (fundamentalSolution n)
      (volume.restrict (Ω : Set E)) ⊤
      (nativeLocalMatrixOperatorCLM hn Ω a (fun i j => (ha i j).contDiffOn) phi)-
    Distribution.ofFun Ω (newtonianCoefficientResidual a)
      (volume.restrict (Ω : Set E)) ⊤ phi=0
  rw [native_global_matrix_function_action hn Ω a ha (fundamentalSolution n) hPhi,
    native_ofFun_action_eq_global_integral Ω (newtonianCoefficientResidual a) hR]
  apply sub_eq_zero.mpr
  exact hAdj.trans (integral_congr_ae (ae_of_all _ fun x => by
    change phi x*newtonianCoefficientResidual a x=newtonianCoefficientResidual a x*phi x
    ring))

end WeightedCalderon.DistributionRegularity
