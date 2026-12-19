module
public import ActualSuperquadraticDataForm
public import SuperquadraticPhysicalDNVariation
public import PhysicalBoundaryFormNumericalIndependence
public import HigherBoundaryDensity
public import DensePhysicalPolarization
public import LocalNonlinearDNEnergyVariation
/-! Actual nonlinear quadratic values determine the SAME physical DATA form.
The true physical trace embedding has proved dense range; symmetry and real
polarization identify the whole operator. No DATA equality or density
certificate is supplied. The final root derives all quadratic values from
actual equality of the original nonlinear DN maps.
The intermediate all-native-direction premise is explicit, not claimed to
be the paper's smooth-only premise. The separate smooth-density bridge
supplies the latter. Codex AI; attributed true higher-trace density,
Hilbert physical form/minimum and actual two-sided DN limit proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SuperquadraticSource
open Set Filter MeasureTheory
open WeightedCalderon.WeakProblem WeightedCalderon.HilbertBoundary
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem actualSuperquadraticDataForm_self_higher
    (D : SmoothBoundedDomain (m+1)) (hp : 2 < p)
    {γ u : Space (m+1) → ℝ} {a : Space (m+1) → Space (m+1)}
    (hγ : SmoothPositiveWeight D.carrier γ)
    (hu : IsWeakSolution D.carrier p γ u a)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (H : BoundaryData D p) :
    actualSuperquadraticDataForm D hp γ a hγ ha
      (physicalHigherBoundaryEmbedding D hp H) (physicalHigherBoundaryEmbedding D hp H) =
      superquadraticBoundaryQ D hp hγ hu H := by
  let b := actualContinuousSourceBounds D p γ a hγ ha
  exact superquadraticPhysicalBoundaryForm_self_higher D hp hγ hu
    b.radius b.radius_pos.le b.field_upper_ae H

theorem actualSuperquadraticDataForm_eq_of_all_boundaryQ_eq
    (D : SmoothBoundedDomain (m+1)) (hp : 2 < p)
    {γ1 γ2 u1 u2 : Space (m+1) → ℝ}
    {a1 a2 : Space (m+1) → Space (m+1)}
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (hu1 : IsWeakSolution D.carrier p γ1 u1 a1)
    (hu2 : IsWeakSolution D.carrier p γ2 u2 a2)
    (ha1 : ContinuousOn a1 (closure (D.carrier : Set (Space (m+1)))))
    (ha2 : ContinuousOn a2 (closure (D.carrier : Set (Space (m+1)))))
    (hQ : ∀ H : BoundaryData D p,
      superquadraticBoundaryQ D hp hγ1 hu1 H = superquadraticBoundaryQ D hp hγ2 hu2 H) :
    actualSuperquadraticDataForm D hp γ1 a1 hγ1 ha1 =
      actualSuperquadraticDataForm D hp γ2 a2 hγ2 ha2 := by
  let b1 := actualContinuousSourceBounds D p γ1 a1 hγ1 ha1
  let b2 := actualContinuousSourceBounds D p γ2 a2 hγ2 ha2
  apply eq_of_symmetric_diagonal_eq_on_denseRange
    (actualSuperquadraticDataForm D hp γ1 a1 hγ1 ha1)
    (actualSuperquadraticDataForm D hp γ2 a2 hγ2 ha2)
    (superquadraticPhysicalBoundaryForm_symmetric D hp b1.upper b1.radius
      b1.upper_nonneg b1.radius_pos.le γ1 a1 b1.weight_measurable b1.weight_nonneg
      b1.weight_upper b1.field_memLp b1.field_upper_ae)
    (superquadraticPhysicalBoundaryForm_symmetric D hp b2.upper b2.radius
      b2.upper_nonneg b2.radius_pos.le γ2 a2 b2.weight_measurable b2.weight_nonneg
      b2.weight_upper b2.field_memLp b2.field_upper_ae)
    (physicalHigherBoundaryEmbedding D hp) (denseRange_physicalHigherBoundaryEmbedding D hp)
  intro H
  exact (actualSuperquadraticDataForm_self_higher D hp hγ1 hu1 ha1 H).trans
    ((hQ H).trans (actualSuperquadraticDataForm_self_higher D hp hγ2 hu2 ha2 H).symm)

theorem actualSuperquadraticDataForm_eq_of_nonlinearDN_map_eq
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 2 < p)
    {γ1 γ2 u1 u2 : Space (m+1) → ℝ}
    {a1 a2 : Space (m+1) → Space (m+1)}
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (hu1 : IsWeakSolution D.carrier p γ1 u1 a1)
    (hu2 : IsWeakSolution D.carrier p γ2 u2 a2)
    (ha1 : ContinuousOn a1 (closure (D.carrier : Set (Space (m+1)))))
    (ha2 : ContinuousOn a2 (closure (D.carrier : Set (Space (m+1)))))
    (F : BoundaryData D p)
    (hTrace1 : geometricTrace D hu1.2.1=boundaryValue D F)
    (hTrace2 : geometricTrace D hu2.2.1=boundaryValue D F)
    (hDN : nonlinearDN D hn hu1.1 γ1 hγ1 = nonlinearDN D hn hu2.1 γ2 hγ2) :
    actualSuperquadraticDataForm D hp γ1 a1 hγ1 ha1 =
      actualSuperquadraticDataForm D hp γ2 a2 hγ2 ha2 := by
  apply actualSuperquadraticDataForm_eq_of_all_boundaryQ_eq D hp
    hγ1 hγ2 hu1 hu2 ha1 ha2
  intro H
  exact superquadraticBoundaryQ_eq_of_eventual_affine_line_nonlinearDN_eq
    D hn hp hγ1 hγ2 hu1 hu2 F H hTrace1 hTrace2
      (Filter.Eventually.of_forall (fun t => congrFun hDN (F+t • H)))

end WeightedCalderon.SuperquadraticSource
