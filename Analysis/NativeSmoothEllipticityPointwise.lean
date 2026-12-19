module
public import JointSmoothTensorEllipticity
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Recover the literal pointwise lower bound with the EXACT ellipticity
constant already attached to a native smooth-tensor inverse. Actual
native graph representatives, continuous quadratic energies and full
support on the open physical domain turn the AE inequality into a
pointwise one. No change of inverse or ellipticity witness is needed.
Codex AI; attributed native graph representation
and Mathlib open-volume/full-support continuity are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open MeasureTheory Set Filter
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem native_smooth_tensor_pointwise_elliptic_of_ae
    (D : SmoothBoundedDomain (m+1))
    (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
    {α : ℝ} (hA : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α) :
    ∀ x∈(D.carrier : Set (Space (m+1))),MatrixEllipticLowerBound (C x) α := by
  have hrows : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))),∀ i j : Fin (m+1),
      w1MatrixBase (globalSmoothTensorGraph D C hC 1) i j x=C x i j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      globalSmoothTensorGraph_base_ae D C hC 1 i j
  intro x hx ξ
  let e : Space (m+1) → ℝ := fun y => ∑ i,∑ j,C y i j*ξ j*ξ i
  have he : Continuous e := by
    apply continuous_finsetSum
    intro i hi
    apply continuous_finsetSum
    intro j hj
    exact ((contDiffOn_univ.mp (hC.1 i j)).continuous.mul continuous_const).mul continuous_const
  have hLower : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))),α*(∑ i,ξ i*ξ i) ≤ e y := by
    filter_upwards [hA.2,hrows] with y hy hr
    have hb := hy ξ
    simp_rw [hr] at hb
    exact hb
  let f : Space (m+1) → ℝ := fun y => max (α*(∑ i,ξ i*ξ i)-e y) 0
  have hf : Continuous f := (continuous_const.sub he).max continuous_const
  have hz : f =ᵐ[SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1)))] (fun _ => 0) := by
    filter_upwards [hLower] with y hy
    exact max_eq_right (sub_nonpos.mpr hy)
  have hzx : f x=0 := (Measure.eqOn_open_of_ae_eq hz D.carrier.isOpen
    hf.continuousOn continuous_const.continuousOn) hx
  have hle : α*(∑ i,ξ i*ξ i)-e x ≤ 0 := (le_max_left _ _).trans_eq hzx
  have heq : principalEnergy (C x) ξ=e x := by
    unfold principalEnergy e
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  change α*(∑ i,ξ i*ξ i) ≤ principalEnergy (C x) ξ
  rw [heq]
  exact sub_nonpos.mp hle

end WeightedCalderon.PhysicalExterior
