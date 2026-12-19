module

public import LocalWeakFlux
public import NativeWeakFluxAE
public import RadialPowerHomeomorph

/-!
# Actual original continuous weak-gradient representatives retain the PDE

Every genuine original weak Dirichlet solution satisfies the actual local
weighted distributional flux equation for any continuous representative of
its weak gradient. The true compact W0p tests supply the equation; genuine
AE gradient agreement and vanishing test gradients outside the window
transfer it. Continuity of the original radial power flux holds for every
p>1, including critical gradients. No C2 or smooth-window premise is used.
Author: Codex AI, reusing actual compact original
weak tests and the pinned Mathlib/PDEAtlas radial and integral identities.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace WeakProblem
open PDE.Elliptic.Regularity.Quasilinear.Bootstrap
open scoped ENNReal InnerProductSpace ContDiff Topology Gradient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem original_continuous_weak_gradient_has_local_flux_equation {n : ℕ}
    (D : SmoothBoundedDomain n) (p : ℝ) (hp : 1 < p)
    (γ u : Space n → ℝ) (g : Space n → Space n)
    (hu : IsWeakSolution D.carrier p γ u g)
    (O : TopologicalSpace.Opens (Space n)) (hOΩ : (O : Set (Space n)) ⊆ D.carrier)
    (hγ : ContinuousOn γ (O : Set (Space n)))
    (a : Space n → Space n) (ha : ContinuousOn a (O : Set (Space n)))
    (hRep : a =ᵐ[volume.restrict (O : Set (Space n))] g) :
    HasZeroWeakDivergenceOn (O : Set (Space n)) (fun i x => flux p (γ x) (a x) i) := by
  have hF : ContinuousOn (fun x => flux p (γ x) (a x)) (O : Set (Space n)) := by
    have ht := hγ.smul ((radialPowerMap_continuous (p-1) (by linarith)).comp_continuousOn ha)
    change ContinuousOn (fun x => γ x • radialPowerMap (p-1) (a x)) (O : Set (Space n)) at ht
    simpa only [radialPowerMap,show p-1-1=p-2 by ring,flux,smul_smul] using! ht
  apply Nonlinear.hasZeroWeakDivergenceOn_of_continuousOn_inner_tests O _ hF
  intro φ
  let ψ : SmoothTest D.carrier :=
    ⟨φ,φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset.trans hOΩ⟩
  have heq := hu.compact_test_flux_eq_zero D ψ
  have hRepVolume : ∀ᵐ x ∂volume,x∈(O : Set (Space n)) → a x=g x :=
    (ae_restrict_iff' O.isOpen.measurableSet).mp hRep
  calc
    _ = ∫ x : Space n,⟪flux p (γ x) (g x),gradient (φ : Space n → ℝ) x⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [hRepVolume] with x hx
      by_cases hmem : x ∈ (O : Set (Space n))
      · rw [hx hmem]
      · have hout : x ∉ tsupport (φ : Space n → ℝ) := fun hs => hmem (φ.tsupport_subset hs)
        have hz : gradient (φ : Space n → ℝ) x=0 := by
          change (InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ (φ : Space n → ℝ) x)=0
          rw [fderiv_of_notMem_tsupport ℝ hout,map_zero]
        rw [hz,inner_zero_right,inner_zero_right]
    _ = 0 := heq


end WeightedCalderon.CriticalRegularity
