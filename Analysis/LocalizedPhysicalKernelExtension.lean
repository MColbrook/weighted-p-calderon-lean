module
public import SupportedBoundaryKernelExtension
public import BoundaryLiftCutoffProduct

/-! A genuinely constructed ONE compact ambient smooth kernel represents
the localized physical boundary form on all smooth ambient boundary
tests. Real physical cutoff/product trace compatibility and equality on
the ENTIRE frontier product justify the integrals, including points
outside the chosen charts. The generic Q/test-kernel identity is supplied
by the separately proved canonical DN theorem at application; no such
identity is assumed in the raw source wrappers. New Codex AI
Codex AI assembly with attributed actual physical trace,
surface measure and true face-retraction extension proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+1) := ⟨by omega⟩

 theorem actual_localized_physical_kernel_exists_smooth_ambient_representation
    (D : SmoothBoundedDomain (m+1)) (N0 : Set (Space (m+1)))
    (e f : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm) (k l : Fin (m+1))
    (heside : ∀ x∈e.source,x∈(D.carrier : Set (Space (m+1))) ↔ 0<e x k)
    (hfside : ∀ y∈f.source,y∈(D.carrier : Set (Space (m+1))) ↔ 0<f y l)
    (K : Space (m+1) × Space (m+1) → ℝ)
    (hK : ContDiffOn ℝ ∞ K ((closure (D.carrier : Set (Space (m+1)))∩e.source) ×ˢ
      (closure (D.carrier : Set (Space (m+1)))∩f.source)))
    (Q : BoundaryData D 2 → BoundaryData D 2 → ℝ)
    (hQ : ∀ atest btest : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      tsupport atest.toFun ⊆ N0∩e.source → tsupport btest.toFun ⊆ N0∩f.source →
      let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
      (∀ x,Integrable (fun y => btest.toFun y*K (x,y)) ν) ∧
      Integrable (fun x => atest.toFun x*(∫ y,btest.toFun y*K (x,y) ∂ν)) ν ∧
      Q (physicalFractionalTraceTwo D (compactBoundaryLift D atest))
        (physicalFractionalTraceTwo D (compactBoundaryLift D btest))=
        ∫ x,atest.toFun x*(∫ y,btest.toFun y*K (x,y) ∂ν) ∂ν)
    (localizer ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hloc : tsupport localizer.toFun ⊆ N0∩actualBoundaryFaceWindow e k)
    (hρ : tsupport ρ.toFun ⊆ N0∩actualBoundaryFaceWindow f l) :
    ∃ H : Space (m+1) × Space (m+1) → ℝ,ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      (∀ z∉(tsupport localizer.toFun ×ˢ tsupport ρ.toFun),H z=0) ∧
      ∀ a b : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
        let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
        (∀ x∈frontier (D.carrier : Set (Space (m+1))),Integrable (fun y => b.toFun y*H (x,y)) ν) ∧
        Integrable (fun x => a.toFun x*(∫ y,b.toFun y*H (x,y) ∂ν)) ν ∧
        Q (physicalBoundaryCutoff D localizer.toFun localizer.contDiff localizer.hasCompactSupport
            (physicalFractionalTraceTwo D (compactBoundaryLift D a)))
          (physicalBoundaryCutoff D ρ.toFun ρ.contDiff ρ.hasCompactSupport
            (physicalFractionalTraceTwo D (compactBoundaryLift D b)))=
          ∫ x,a.toFun x*(∫ y,b.toFun y*H (x,y) ∂ν) ∂ν := by
  obtain ⟨H,hH,hHc,hHzero,hHboundary⟩ := actualBoundaryKernel_exists_supported_compact_smooth_extension
    (D.carrier : Set (Space (m+1))) e f he hei hf hfi k l heside hfside K hK localizer ρ
      (hloc.trans inter_subset_right) (hρ.trans inter_subset_right)
  refine ⟨H,hH,hHc,hHzero,?_⟩
  intro a b
  let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
  let atest := TestFunction.mul localizer a
  let btest := TestFunction.mul ρ b
  have ha : tsupport atest.toFun ⊆ N0∩e.source :=
    tsupport_mul_subset_left.trans (fun x hx => ⟨(hloc hx).1,(hloc hx).2.1⟩)
  have hb : tsupport btest.toFun ⊆ N0∩f.source :=
    tsupport_mul_subset_left.trans (fun x hx => ⟨(hρ hx).1,(hρ hx).2.1⟩)
  have hpair := hQ atest btest ha hb
  have hboundary : ∀ᵐ x ∂ν,x∈frontier (D.carrier : Set (Space (m+1))) :=
    ae_restrict_mem isClosed_frontier.measurableSet
  have hcol (x : Space (m+1)) (hx : x∈frontier (D.carrier : Set (Space (m+1)))) :
      Integrable (fun y => b.toFun y*H (x,y)) ν ∧
      (∫ y,b.toFun y*H (x,y) ∂ν)=localizer.toFun x*(∫ y,btest.toFun y*K (x,y) ∂ν) := by
    have heq : (fun y => b.toFun y*H (x,y)) =ᵐ[ν]
        fun y => localizer.toFun x*(btest.toFun y*K (x,y)) := by
      filter_upwards [hboundary] with y hy
      rw [hHboundary x hx y hy]
      change b.toFun y*(localizer.toFun x*ρ.toFun y*K (x,y))=
        localizer.toFun x*((ρ.toFun y*b.toFun y)*K (x,y))
      ring
    exact ⟨((hpair.1 x).const_mul (localizer.toFun x)).congr heq.symm,
      (integral_congr_ae heq).trans (integral_const_mul _ _)⟩
  have houter : (fun x => atest.toFun x*(∫ y,btest.toFun y*K (x,y) ∂ν)) =ᵐ[ν]
      fun x => a.toFun x*(∫ y,b.toFun y*H (x,y) ∂ν) := by
    filter_upwards [hboundary] with x hx
    rw [(hcol x hx).2]
    change (localizer.toFun x*a.toFun x)*(∫ y,btest.toFun y*K (x,y) ∂ν)=
      a.toFun x*(localizer.toFun x*(∫ y,btest.toFun y*K (x,y) ∂ν))
    ring
  refine ⟨fun x hx => (hcol x hx).1,hpair.2.1.congr houter,?_⟩
  rw [physicalBoundaryCutoff_fractional_lift_product D localizer a,
    physicalBoundaryCutoff_fractional_lift_product D ρ b]
  exact hpair.2.2.trans (integral_congr_ae houter)

end WeightedCalderon.GreenSource
