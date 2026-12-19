module
public import PDE.Elliptic.Regularity.Interior.Schauder.Variable.Restriction
import Mathlib.Tactic

/-! A genuinely LOCAL all-H10 divergence law gives the equation on a smaller
open domain contained in the stated room. The genuine zero-extended test has
base row zero outside that room, as derived from its actual indicator formula.
No global equation is inferred. Reuse: PDEAtlas form restriction and actual
H10 extension by zero (Apache-2.0); Codex AI local support assembly. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_zero_extended_H10_base_zero_off_room
    {n : ℕ} {Ω V B : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hV : IsOpen V) (hsub : V ⊆ Ω) (hVB : V ⊆ B)
    (v : H10SpaceOn n V) :
    ∀ᵐ x ∂domainMeasure n Ω,x ∉ B →
      wkpBaseCoordinateCLM
        (ZeroTrace.zeroExtendH10ToSuperset hV hΩ hsub v :
          WkpSpaceOn n 1 2 Ω) x=0 := by
  have hz := ZeroTrace.zeroExtendH10ToSuperset_coordinate_apply_ae
    hV hΩ hsub v (baseIndex n 1)
  filter_upwards [hz] with x hx hnot
  have hxV : x ∉ V := fun h => hnot (hVB h)
  change wkpBaseCoordinateCLM
    (ZeroTrace.zeroExtendH10ToSuperset hV hΩ hsub v : WkpSpaceOn n 1 2 Ω) x =
      V.indicator (fun x => wkpBaseCoordinateCLM (v : WkpSpaceOn n 1 2 V) x) x at hx
  rw [hx,indicator_of_notMem hxV]

theorem actual_local_divergence_equation_restrict
    {n : ℕ} {Ω V B : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hV : IsOpen V) (hsub : V ⊆ Ω) (hVB : V ⊆ B)
    (a : Fin n → Fin n → DerivLp n ∞ Ω)
    (u : H1SpaceOn n Ω) (F : Fin n → DerivLp n 2 Ω)
    (hu : ∀ v : H10SpaceOn n Ω,
      (∀ᵐ x ∂domainMeasure n Ω,x ∉ B →
        wkpBaseCoordinateCLM (v : WkpSpaceOn n 1 2 Ω) x=0) →
      interiorVariableCoeffForm (multiplicationCoefficientOperator a) u v =
        ∑ i,⟪F i,derivCoordCLM i v⟫_ℝ) :
    ∀ v : H10SpaceOn n V,
      interiorVariableCoeffForm
        (multiplicationCoefficientOperator (fun i j => restrictDerivLp hsub (a i j)))
        (restrictCLM hV.measurableSet hsub u) v =
        ∑ i,⟪restrictDerivLp hsub (F i),derivCoordCLM i v⟫_ℝ := by
  intro v
  rw [interiorVariableCoeffForm_restrict hV hΩ hsub,
    hu _ (actual_zero_extended_H10_base_zero_off_room hΩ hV hsub hVB v)]
  exact Finset.sum_congr rfl fun i _ =>
    ZeroTrace.inner_zeroExtendH10ToSuperset_coordinate_eq_inner_restrict
      hV hΩ hsub (F i) v (singleDerivIndex n i)

end WeightedCalderon.CriticalRegularity
