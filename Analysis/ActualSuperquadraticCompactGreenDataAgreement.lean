module
public import ActualSuperquadraticGreenWindowCoherence
public import ActualSuperquadraticDataKernelAgreement
/-! Actual DATA compares ANY constructed compact superquadratic Green windows.
The same true exterior B is used, while the actual original M/L/gluing and
the compact comparison metric may differ. Actual DATA gives WHOLE exterior
H1 source equality for every supported rough load; genuine tensor readout
uniqueness gives pointwise kernel equality on the common exterior room.
No desired response/kernel equality or replaceable inverse is supplied.
Codex AI; attributed actual DATA/source and LF
tensor uniqueness proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior.SuperquadraticCompactGreenWindow
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource WeightedCalderon.ConductivityMetric
open WeightedCalderon.PhysicalExterior
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem kernel_agree_exterior_of_actual_DATA
    {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (hExterior : (O : Set (Space (m+1)))=(Dhat.carrier : Set (Space (m+1)))\closure (D.carrier : Set (Space (m+1))))
    (hFront : frontier (O : Set (Space (m+1)))=
      frontier (D.carrier : Set (Space (m+1)))∪frontier (Dhat.carrier : Set (Space (m+1))))
    (hp : 2<p) (γ1 γ2 : Space (m+1)→ℝ)
    (a1 a2 : Space (m+1)→Space (m+1))
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (ha1 : ContinuousOn a1 (closure (D.carrier : Set (Space (m+1)))))
    (ha2 : ContinuousOn a2 (closure (D.carrier : Set (Space (m+1)))))
    (hData : actualSuperquadraticDataForm D hp γ1 a1 hγ1 ha1=
      actualSuperquadraticDataForm D hp γ2 a2 hγ2 ha2)
    (bE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set (Space (m+1))))
    (hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) bE))
    (hΓO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1))))
    {T1 T2 K1 K2 : Set (Space (m+1))}
    {g1 g2 : CalderonN.MetricField (m+1)}
    (w1 : SuperquadraticCompactGreenWindow D Dhat O hp γ1 a1 hγ1 ha1 bE hB hΓO T1 g1 K1)
    (w2 : SuperquadraticCompactGreenWindow D Dhat O hp γ2 a2 hγ2 ha2 bE hB hΓO T2 g2 K2) :
    EqOn w1.kernel w2.kernel (CalderonN.OffDiagonal
      (((w1.room⊓w2.room⊓O : Opens (Space (m+1)))) : Set (Space (m+1)))) := by
  have hOD : (O : Set (Space (m+1)))⊆Dhat.carrier := by
    rw [hExterior]
    exact sdiff_subset
  apply ActualMatchedKernelWindow.agree_exterior D Dhat
    (CalderonN.divergenceCoeff w1.model) (CalderonN.divergenceCoeff w2.model)
    (smoothMetric_divergenceCoeff_global w1.model w1.smoothModel)
    (smoothMetric_divergenceCoeff_global w2.model w2.smoothModel)
    w1.nativeElliptic w2.nativeElliptic w1.source w2.source
    (w1.sourceRoom : Set (Space (m+1))) (w2.sourceRoom : Set (Space (m+1)))
    w1.nativeWindow w2.nativeWindow O (w1.room⊓w2.room⊓O) hOD
    (fun _ hx => hx.1.1) (fun _ hx => hx.1.2) (fun _ hx => hx.2)
  intro F
  exact actual_superquadratic_data_enlarged_source_exterior_eq D Dhat hp
    γ1 γ2 a1 a2 hγ1 hγ2 ha1 ha2 hData O hExterior hFront bE hB
    w1.gluing w2.gluing w1.exterior w2.exterior
    ((w1.room⊓w2.room⊓O : Opens (Space (m+1))) : Set (Space (m+1)))
    (w1.room⊓w2.room⊓O).isOpen.measurableSet (fun _ hx => hx.2) F

end WeightedCalderon.PhysicalExterior.SuperquadraticCompactGreenWindow
