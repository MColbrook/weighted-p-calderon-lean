module

public import GraphBoundarySeparation
public import SmoothGlobalBoundaryGraph
public import GeometricTrace
public import ClosedVectorExtension
public import PDE.Spaces.Sobolev.Boundary.Flux.Graph.Normal

/-! A continuous ambient vector field whose genuine original-domain weak
pairing vanishes for all compact ambient smooth probes has zero intrinsic
outward normal component on the actual original smooth boundary. The
boundary graphs are constructed from the domain's defining functions;
the conormal conclusion follows from true boundary layers and compact
bump separation, and the original atlas supplies its intrinsic normal.
No differentiability of the vector field or normal-trace formula is assumed.
Author: Codex AI, retaining PDEAtlas/Mathlib attribution. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open SobolevSpace.Boundary.Flux.Graph SobolevSpace.Trace.HalfSpace SobolevSpace.Trace.C1
open scoped InnerProductSpace ContDiff Topology

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem normalFlux_eq_zero_of_continuous_ambient_weak_flux
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (F : Space (m+1) → Space (m+1)) (hF : Continuous F)
    (hweak : ∀ H : Space (m+1) → ℝ, ContDiff ℝ ∞ H → HasCompactSupport H →
      (∫ x, fderiv ℝ H x (F x) ∂domainMeasure D.carrier) = 0) :
    letI := D.geometricAtlas
    EqOn (normalFlux (Ω := (D.carrier : Set (Space (m+1)))) F) (fun _ ↦ 0)
      (frontier (D.carrier : Set (Space (m+1)))) := by
  letI := D.geometricAtlas
  intro x hx
  obtain ⟨R,A,g,hxR,hg,hside,hheight⟩ := D.exists_global_smooth_graph_patch x hx
  have hcon := graph_conormal_eq_zero_of_continuous_weak_flux D.carrier R A g hg F hF hside
    (fun φ ↦ hweak φ φ.contDiff φ.hasCompactSupport) x hxR hheight
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hn := outwardUnitNormal_eq_linearGraph R.isOpen A hg1 hside hxR hx
  have hc : inner ℝ (F x) (linearGraphConormal A g (splitTangentialNormal (A x)).1) =
      fderiv ℝ (linearGraphHeight A g) x (F x) := by
    rw [real_inner_comm,linearGraphConormal,InnerProductSpace.toDual_symm_apply,
      (hasFDerivAt_linearGraphHeight A hg1 x).fderiv]
  rw [normalFlux_eq_inner F hx,hn,linearGraphOutwardNormal,inner_smul_right,hc,hcon,mul_zero]


 theorem integrable_continuousOn_closure_smooth_fderiv
    {n : ℕ} (D : SmoothBoundedDomain n) (F : Space n → Space n)
    (hF : ContinuousOn F (closure (D.carrier : Set (Space n))))
    (H : Space n → ℝ) (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) :
    Integrable (fun x ↦ fderiv ℝ H x (F x)) (domainMeasure D.carrier) := by
  obtain ⟨E,hE,hEF⟩ := exists_continuous_euclidean_extension _ isClosed_closure F hF
  let η : SmoothTest (⊤ : TopologicalSpace.Opens (Space n)) := ⟨H,hH,hHc,subset_univ _⟩
  have hi : Integrable (fun x ↦ fderiv ℝ H x (E x)) (domainMeasure D.carrier) :=
    (integrable_smoothTest_fderiv_continuous ⊤ η E hE).integrableOn
  apply hi.congr
  filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
  rw [hEF (subset_closure hx)]

 theorem normalFlux_eq_zero_of_continuousOn_closure_weak_flux
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (F : Space (m+1) → Space (m+1))
    (hF : ContinuousOn F (closure (D.carrier : Set (Space (m+1)))))
    (hweak : ∀ H : Space (m+1) → ℝ, ContDiff ℝ ∞ H → HasCompactSupport H →
      (∫ x, fderiv ℝ H x (F x) ∂domainMeasure D.carrier) = 0) :
    letI := D.geometricAtlas
    EqOn (normalFlux (Ω := (D.carrier : Set (Space (m+1)))) F) (fun _ ↦ 0)
      (frontier (D.carrier : Set (Space (m+1)))) := by
  letI := D.geometricAtlas
  obtain ⟨E,hE,hEF⟩ := exists_continuous_euclidean_extension _ isClosed_closure F hF
  have hw : ∀ H : Space (m+1) → ℝ, ContDiff ℝ ∞ H → HasCompactSupport H →
      (∫ x, fderiv ℝ H x (E x) ∂domainMeasure D.carrier) = 0 := by
    intro H hH hHc
    calc
      _ = ∫ x, fderiv ℝ H x (F x) ∂domainMeasure D.carrier := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
        rw [hEF (subset_closure hx)]
      _ = 0 := hweak H hH hHc
  have hz := normalFlux_eq_zero_of_continuous_ambient_weak_flux D E hE hw
  intro x hx
  have h := hz hx
  rw [normalFlux_eq_inner E hx,hEF (frontier_subset_closure hx)] at h
  rw [normalFlux_eq_inner F hx]
  exact h

end WeightedCalderon.WeakProblem
