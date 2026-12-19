module

public import NonlinearDN
public import SmoothClosureW1p

/-! Actual fractional boundary datum of any genuine weak Sobolev extension.
The boundary space is the independently defined Gagliardo graph; the proved
trace-range theorem supplies membership before choice constructs the datum.
Equality of the actual nonlinear DN functionals at one common physical
datum then gives equality of the literal coefficient integrals against
EVERY actual weak Sobolev extension. No trace/flux representation or
boundary regularity conclusion is an assumed certificate.
Author: Codex AI. Reuses pinned Mathlib choice only
after proved existence, the attributed actual PDEAtlas trace-range theorem,
and this project's independently reviewed physical weak-DN construction. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace Sobolev ContDiff Gradient

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem geometricTrace_hasFractionalBoundaryRegularity
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    {u : Space (m+1) → ℝ} {g : Space (m+1) → Space (m+1)}
    (hu : MemW1p D.carrier p u g) :
    HasFractionalBoundaryRegularity D (geometricTrace D hu) := by
  letI := D.geometricAtlas
  exact (SobolevSpace.Trace.C1.Fractional.FiniteExponent.mem_range_traceLp_iff p hp _).mp
    ⟨hu.toAtlasSobolev,rfl⟩

/-- The actual Gagliardo datum of a specified genuine weak extension. -/
 def boundaryDatumOfWeakExtension (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    {u : Space (m+1) → ℝ} {g : Space (m+1) → Space (m+1)}
    (hu : MemW1p D.carrier p u g) : BoundaryData D p :=
  ((mem_range_boundaryValue_iff D (geometricTrace D hu)).mpr
    (geometricTrace_hasFractionalBoundaryRegularity D hp hu)).choose

 theorem geometricTrace_boundaryDatumOfWeakExtension
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    {u : Space (m+1) → ℝ} {g : Space (m+1) → Space (m+1)}
    (hu : MemW1p D.carrier p u g) :
    geometricTrace D hu = boundaryValue D (boundaryDatumOfWeakExtension D hp hu) :=
  ((mem_range_boundaryValue_iff D (geometricTrace D hu)).mpr
    (geometricTrace_hasFractionalBoundaryRegularity D hp hu)).choose_spec.symm

 theorem nonlinearDN_apply_weakExtension
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1 < p)
    {γ u H : Space (m+1) → ℝ} {g h : Space (m+1) → Space (m+1)}
    (hγ : SmoothPositiveWeight D.carrier γ) (hu : IsWeakSolution D.carrier p γ u g)
    (F : BoundaryData D p) (htrace : geometricTrace D hu.2.1 = boundaryValue D F)
    (hH : MemW1p D.carrier p H h) :
    nonlinearDN D hn hp γ hγ F (boundaryDatumOfWeakExtension D hp hH) =
      dnPairing D.carrier p γ g h :=
  nonlinearDN_apply D hn hp hγ hu F htrace (boundaryDatumOfWeakExtension D hp hH) hH
    (geometricTrace_boundaryDatumOfWeakExtension D hp hH)

 theorem dnPairing_eq_of_nonlinearDN_eq
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1 < p)
    {γs γt us ut : Space (m+1) → ℝ} {gs gt : Space (m+1) → Space (m+1)}
    (hγs : SmoothPositiveWeight D.carrier γs) (hγt : SmoothPositiveWeight D.carrier γt)
    (hus : IsWeakSolution D.carrier p γs us gs) (hut : IsWeakSolution D.carrier p γt ut gt)
    (F : BoundaryData D p) (htraceS : geometricTrace D hus.2.1 = boundaryValue D F)
    (htraceT : geometricTrace D hut.2.1 = boundaryValue D F)
    (hDN : nonlinearDN D hn hp γs hγs F = nonlinearDN D hn hp γt hγt F)
    (H : Space (m+1) → ℝ) (h : Space (m+1) → Space (m+1))
    (hH : MemW1p D.carrier p H h) :
    dnPairing D.carrier p γs gs h = dnPairing D.carrier p γt gt h := by
  rw [← nonlinearDN_apply_weakExtension D hn hp hγs hus F htraceS hH,
    ← nonlinearDN_apply_weakExtension D hn hp hγt hut F htraceT hH,hDN]

 theorem dnPairing_smooth_eq_of_nonlinearDN_eq
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1 < p)
    {γs γt us ut : Space (m+1) → ℝ} {gs gt : Space (m+1) → Space (m+1)}
    (hγs : SmoothPositiveWeight D.carrier γs) (hγt : SmoothPositiveWeight D.carrier γt)
    (hus : IsWeakSolution D.carrier p γs us gs) (hut : IsWeakSolution D.carrier p γt ut gt)
    (F : BoundaryData D p) (htraceS : geometricTrace D hus.2.1 = boundaryValue D F)
    (htraceT : geometricTrace D hut.2.1 = boundaryValue D F)
    (hDN : nonlinearDN D hn hp γs hγs F = nonlinearDN D hn hp γt hγt F)
    (H : Space (m+1) → ℝ) (hH : ContDiff ℝ ∞ H) :
    dnPairing D.carrier p γs gs (gradient H) = dnPairing D.carrier p γt gt (gradient H) :=
  dnPairing_eq_of_nonlinearDN_eq D hn hp hγs hγt hus hut F htraceS htraceT hDN H (gradient H)
    (Nonlinear.memW1p_of_smooth_near_closure D p ⊤ (subset_univ _) H hH.contDiffOn)

end WeightedCalderon.WeakProblem
