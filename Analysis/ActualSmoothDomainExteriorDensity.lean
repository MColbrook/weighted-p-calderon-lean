module
public import SmoothPhysicalAtlas
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.Geometry
import Mathlib.Tactic
/-! Every point of the genuine smooth-domain frontier is approached by
the OPEN exterior of its closure. This follows from the actual chart
image, complement and closure laws; no exterior-density certificate is
assumed. Mathlib partial-homeomorphism topology and pinned PDEAtlas
real boundary chart coverage are reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set SobolevSpace
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_flat_boundary_mem_closure_exterior
    {n : ℕ} [Fact (0<n)] (P : EuclideanSpace ℝ (Fin n))
    (hP : P∈HalfSpace.boundary n) :
    P∈closure ((closure (HalfSpace.upper n))ᶜ) := by
  have hMaps : MapsTo (fun x : EuclideanSpace ℝ (Fin n) => -x)
      (HalfSpace.upper n) ((closure (HalfSpace.upper n))ᶜ) := by
    intro x hx
    change -x∉closure (PDE.Common.coordinateUpperHalfSpace
      (PDE.Common.lastIndex (n := n)))
    rw [PDE.Common.closure_coordinateUpperHalfSpace]
    change ¬0≤(-x) (PDE.Common.lastIndex (n := n))
    have hh : 0<x (PDE.Common.lastIndex (n := n)) := hx
    simpa only [PiLp.neg_apply,not_le,neg_lt_zero] using hh
  have hNeg : -P∈closure (HalfSpace.upper n) := by
    change -P∈closure (PDE.Common.coordinateUpperHalfSpace
      (PDE.Common.lastIndex (n := n)))
    rw [PDE.Common.closure_coordinateUpperHalfSpace]
    change 0≤(-P) (PDE.Common.lastIndex (n := n))
    have hh : P (PDE.Common.lastIndex (n := n))=0 := hP
    rw [PiLp.neg_apply,hh,neg_zero]
  simpa only [neg_neg] using (hMaps.closure continuous_neg) hNeg

theorem actual_C1_domain_frontier_subset_closure_exterior
    {n : ℕ} [Fact (0<n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Boundary.C1ExtensionAtlas n Ω) :
    frontier Ω⊆closure ((closure Ω)ᶜ) := by
  letI : Boundary.C1ExtensionAtlas n Ω := A
  intro P hP
  obtain ⟨i,hPi⟩ := Trace.C1.exists_chart_source_of_mem_frontier hP
  have hFlat : A.chart i P∈HalfSpace.boundary n :=
    (Trace.C1.chart_mem_boundary_iff i hPi).mpr hP
  have hImage := (Trace.C1.chart_isImage_domain (n := n) (Ω := Ω) i).closure.compl.closure
  exact (hImage.apply_mem_iff hPi).mp
    (actual_flat_boundary_mem_closure_exterior (A.chart i P) hFlat)

end WeightedCalderon.CriticalRegularity
