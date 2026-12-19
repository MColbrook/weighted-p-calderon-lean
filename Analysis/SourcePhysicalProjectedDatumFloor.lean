module
public import PhysicalProjectedDatumFloor
public import ProjectedDatumCoreGeometry
import Mathlib.Tactic

/-! Source-cutoff fidelity for the genuine physical projected datum floor.
The source large-datum alternative uses eta*(f0 composed inverse chart).
Its actual cutoff-one germ at the face centre gives EXACT equality with the
uncut tangent datum. The zero-normal flat distance is exactly the tangential
distance. This discharges those representation/geometry interfaces without a
reference-to-unknown-gradient promotion. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric TopologicalSpace
open SobolevSpace.Trace.HalfSpace
open scoped ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_source_physical_projected_datum_derivative_floor
    {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1)))
      (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun y => E y))
    (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (Kphys Kdatum : Set (EuclideanSpace ℝ (Fin (m+1))))
    (hKphys : IsCompact Kphys) (hKsource : Kphys⊆E.source)
    (hKdatum : IsCompact Kdatum)
    (a : ℝ) (ha : 0<a) :
    ∃ aPhysical Cscale : ℝ,0<aPhysical ∧ 0<Cscale ∧
      ∀ (η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤),
      ∀ (amp : ℝ),0<amp →
      ∀ (z : EuclideanSpace ℝ (Fin m)) (r : ℝ),
      let P := joinTangentialNormal (z,0)
      P∈Kdatum → 0<r → r≤1 → Cscale*r≤amp →
      η.toFun=ᶠ[nhds P] 1 →
      a*amp≤‖smoothTangentDatumField (fun y => η y*f0 (E.symm y)) (Fin.last m) P‖ →
      ∀ x∈Kphys,
      dist (splitTangentialNormal (E x)).1 z≤r →
      ∀ F : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
      F=ᶠ[nhds x] (fun y =>
        f0 (E.symm (joinTangentialNormal ((splitTangentialNormal (E y)).1,0)))) →
      aPhysical*amp≤‖fderiv ℝ F x‖ := by
  let f := fun y => f0 (E.symm y)
  have hf : ContDiff ℝ ∞ f := hf0.comp hEi
  obtain ⟨aPhysical,Cscale,haPhysical,hCscale,hFloor⟩ :=
    exists_uniform_actual_physical_projected_datum_derivative_floor
      E hE hEi f hf Kphys Kdatum hKphys hKsource hKdatum a ha
  refine ⟨aPhysical,Cscale,haPhysical,hCscale,?_⟩
  intro η amp hamp z r P hP hr hr1 hScale hη hLarge x hx hNear F hF
  have hDatum := actual_cutoff_tangent_datum_eq f η.toFun (Fin.last m) P hη
  have hLargeRaw : a*amp≤‖smoothTangentDatumField f (Fin.last m) P‖ := by
    rw [←hDatum]
    exact hLarge
  have hNearRaw : dist (joinTangentialNormal ((splitTangentialNormal (E x)).1,0)) P≤r := by
    dsimp only [P]
    rw [dist_join_tangential_zero]
    exact hNear
  exact hFloor amp hamp P hP r hr hr1 hScale hLargeRaw x hx hNearRaw F hF

end WeightedCalderon.CriticalRegularity
