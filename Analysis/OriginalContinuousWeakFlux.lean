module

public import ContinuousWeakBoundaryNormal
public import GeometricTraceDatum
public import IntrinsicBoundaryGauge

/-! Equality of the actual nonlinear DN functionals at the same actual
fractional trace determines the original nonlinear normal flux pointwise
on the ENTIRE original boundary, assuming only closure-continuous actual
weak-gradient representatives. Boundary critical gradients are allowed,
including 1<p<2. The actual continuous original flux, genuine weak pairing,
constructed smooth graphs, boundary layers and intrinsic normal identify
the boundary flux; no C1 flux extension or noncritical collar is assumed.
The original PDE boundary regularity supplying those continuous weak-gradient
representatives is still a separate obligation. The final specialization
uses the actual classical gradient as the weak-gradient representative.
Author: Codex AI, retaining all pinned attribution. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open SobolevSpace.Trace.C1
open scoped InnerProductSpace ContDiff Topology Gradient ENNReal

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem fderiv_apply_original_flux_eq_fluxPairDensity
    {n : ℕ} (p : ℝ) (γ H : Space n → ℝ) (g : Space n → Space n) (x : Space n) :
    fderiv ℝ H x (flux p (γ x) (g x)) = fluxPairDensity p γ g (gradient H) x := by
  have hd : inner ℝ (g x) (gradient H x) = fderiv ℝ H x (g x) := by
    change inner ℝ (g x) ((InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ H x)) = _
    rw [real_inner_comm,InnerProductSpace.toDual_symm_apply]
  simp only [flux,fluxPairDensity,map_smul,smul_eq_mul,hd]

 theorem originalWeakNonlinearNormalFlux_eq_of_nonlinearDN_eq
    {m : ℕ} (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {γs γt us ut : Space (m+1) → ℝ} {gs gt : Space (m+1) → Space (m+1)}
    (hγs : SmoothPositiveWeight D.carrier γs) (hγt : SmoothPositiveWeight D.carrier γt)
    (hus : IsWeakSolution D.carrier p γs us gs)
    (hut : IsWeakSolution D.carrier p γt ut gt)
    (hgs : ContinuousOn gs (closure (D.carrier : Set (Space (m+1)))))
    (hgt : ContinuousOn gt (closure (D.carrier : Set (Space (m+1)))))
    (F : BoundaryData D p)
    (htraceS : geometricTrace D hus.2.1 = boundaryValue D F)
    (htraceT : geometricTrace D hut.2.1 = boundaryValue D F)
    (hDN : nonlinearDN D hn hp γs hγs F = nonlinearDN D hn hp γt hγt F) :
    letI := D.geometricAtlas
    EqOn (normalFlux (Ω := (D.carrier : Set (Space (m+1)))) (fun x ↦ flux p (γs x) (gs x)))
      (normalFlux (Ω := (D.carrier : Set (Space (m+1)))) (fun x ↦ flux p (γt x) (gt x)))
      (frontier (D.carrier : Set (Space (m+1)))) := by
  letI := D.geometricAtlas
  obtain ⟨Us,hcls,hγsUs⟩ := hγs.1
  obtain ⟨Ut,hclt,hγtUt⟩ := hγt.1
  let Fs : Space (m+1) → Space (m+1) := fun x ↦ flux p (γs x) (gs x)
  let Ft : Space (m+1) → Space (m+1) := fun x ↦ flux p (γt x) (gt x)
  have hFs : ContinuousOn Fs (closure (D.carrier : Set (Space (m+1)))) :=
    continuousOn_original_flux p hp γs gs (hγsUs.continuousOn.mono hcls) hgs
  have hFt : ContinuousOn Ft (closure (D.carrier : Set (Space (m+1)))) :=
    continuousOn_original_flux p hp γt gt (hγtUt.continuousOn.mono hclt) hgt
  have hw : ∀ H : Space (m+1) → ℝ, ContDiff ℝ ∞ H → HasCompactSupport H →
      (∫ x, fderiv ℝ H x (Fs x-Ft x) ∂domainMeasure D.carrier) = 0 := by
    intro H hH hHc
    have his := integrable_continuousOn_closure_smooth_fderiv D Fs hFs H hH hHc
    have hit := integrable_continuousOn_closure_smooth_fderiv D Ft hFt H hH hHc
    have hs : (∫ x, fderiv ℝ H x (Fs x) ∂domainMeasure D.carrier) =
        dnPairing D.carrier p γs gs (gradient H) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fderiv_apply_original_flux_eq_fluxPairDensity p γs H gs)
    have ht : (∫ x, fderiv ℝ H x (Ft x) ∂domainMeasure D.carrier) =
        dnPairing D.carrier p γt gt (gradient H) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fderiv_apply_original_flux_eq_fluxPairDensity p γt H gt)
    simp_rw [map_sub]
    rw [integral_sub his hit,hs,ht,
      dnPairing_smooth_eq_of_nonlinearDN_eq D hn hp hγs hγt hus hut F htraceS htraceT hDN H hH,
      sub_self]
  have hz := normalFlux_eq_zero_of_continuousOn_closure_weak_flux D (fun x ↦ Fs x-Ft x) (hFs.sub hFt) hw
  intro x hx
  have h := hz hx
  rw [normalFlux_eq_inner (fun y ↦ Fs y-Ft y) hx,inner_sub_left] at h
  rw [normalFlux_eq_inner _ hx,normalFlux_eq_inner _ hx]
  exact sub_eq_zero.mp h

end WeightedCalderon.WeakProblem

namespace WeightedCalderon.ConductivityMetric

open Set WeightedCalderon.WeakProblem
open scoped ENNReal Gradient

 theorem originalNonlinearNormalFlux_eq_of_continuous_gradient_and_nonlinearDN_eq
    {m : ℕ} (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {γs γt us ut : Space (m+1) → ℝ}
    (hγs : SmoothPositiveWeight D.carrier γs) (hγt : SmoothPositiveWeight D.carrier γt)
    (hus : IsWeakSolution D.carrier p γs us (gradient us))
    (hut : IsWeakSolution D.carrier p γt ut (gradient ut))
    (hgs : ContinuousOn (gradient us) (closure (D.carrier : Set (Space (m+1)))))
    (hgt : ContinuousOn (gradient ut) (closure (D.carrier : Set (Space (m+1)))))
    (F : BoundaryData D p)
    (htraceS : geometricTrace D hus.2.1 = boundaryValue D F)
    (htraceT : geometricTrace D hut.2.1 = boundaryValue D F)
    (hDN : nonlinearDN D hn hp γs hγs F = nonlinearDN D hn hp γt hγt F) :
    EqOn (originalNonlinearNormalFlux D p γs us) (originalNonlinearNormalFlux D p γt ut)
      (frontier (D.carrier : Set (Space (m+1)))) :=
  originalWeakNonlinearNormalFlux_eq_of_nonlinearDN_eq D hn hp hγs hγt hus hut hgs hgt F htraceS htraceT hDN

end WeightedCalderon.ConductivityMetric
