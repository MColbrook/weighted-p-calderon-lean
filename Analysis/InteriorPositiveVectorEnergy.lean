module
public import NativeSuperlevelCoefficient
public import VectorDivergenceCutoffEnergy

/-! Actual INTERIOR compact positive-part tests for vector divergence loads.
No boundary trace hypothesis is needed: the genuine compact cutoff supplies H10.
The load restriction is only a true one-test identity, not a changed all-test
PDE. The constitutive matrix may be changed only on the inactive set.
Codex AI; attributed pinned PDEAtlas actual positive-part/cutoff proofs and
HalfspaceSuperlevelLoad/VectorDivergenceCutoffEnergy Hilbert energy reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def interiorPositiveLoad {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (U : WkpSpaceOn n 1 2 Ω) (F : DerivLp n 2 Ω) : DerivLp n 2 Ω := by
  let E := {x | (0:ℝ) < wkpBaseCoordinateCLM U x}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable
  exact ((Lp.memLp F).indicator hE.nullMeasurableSet).toLp _

theorem interiorPositiveLoad_ae {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (U : WkpSpaceOn n 1 2 Ω) (F : DerivLp n 2 Ω) :
    (interiorPositiveLoad U F : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => if 0 < wkpBaseCoordinateCLM U x then F x else 0 := by
  unfold interiorPositiveLoad
  exact MemLp.coeFn_toLp _

theorem actual_interior_positive_cutoff_derivative_zero_off
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (U : WkpSpaceOn n 1 2 Ω)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (v : H10SpaceOn n Ω)
    (hv : v.val=cutoffCLM ψ
      (lipschitzCompositionOn hΩ.isOpen Lp.lipschitzWith_pos_part U))
    (i : Fin n) :
    ∀ᵐ x ∂domainMeasure n Ω,
      ¬0 < wkpBaseCoordinateCLM U x → derivCoordCLM i v x=0 := by
  let T := lipschitzCompositionOn hΩ.isOpen Lp.lipschitzWith_pos_part U
  have hd : (derivCoordCLM i v : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => ψ x*
        wkpCoordinateCLM (singleDerivIndex n i) T x+
        PDE.iteratedPartialDeriv [i] ψ.toFun x*wkpBaseCoordinateCLM T x := by
    change (wkpCoordinateCLM (singleDerivIndex n i) v.val :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[_] _
    rw [hv]
    exact cutoffCLM_singleDeriv_apply_ae ψ T i
  filter_upwards [hd,lipschitzCompositionOn_posPart_derivative_ae U i,
    lipschitzCompositionOn_posPart_coordinate_ae U (baseIndex n 1)]
    with x hx hdx hbase hnot
  change wkpCoordinateCLM (singleDerivIndex n i) T x=
    (if 0 < wkpBaseCoordinateCLM U x then
      wkpCoordinateCLM (singleDerivIndex n i) U x else 0) at hdx
  change wkpBaseCoordinateCLM T x=
    (if 0 < wkpBaseCoordinateCLM U x then wkpBaseCoordinateCLM U x else 0) at hbase
  simp only [ite_eq_right hnot] at hdx hbase
  simp only [hx,hdx,hbase,mul_zero,add_zero]

theorem actual_interior_positive_cutoff_load_pairing
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (U : WkpSpaceOn n 1 2 Ω) (F : DerivLp n 2 Ω)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (v : H10SpaceOn n Ω)
    (hv : v.val=cutoffCLM ψ
      (lipschitzCompositionOn hΩ.isOpen Lp.lipschitzWith_pos_part U))
    (i : Fin n) :
    ⟪F,derivCoordCLM i v⟫_ℝ =
      ⟪interiorPositiveLoad U F,derivCoordCLM i v⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [interiorPositiveLoad_ae U F,
    actual_interior_positive_cutoff_derivative_zero_off U ψ v hv i] with x hx hz
  by_cases h : 0 < wkpBaseCoordinateCLM U x
  · rw [hx,ite_eq_left h]
  · simp only [hz h,inner_zero_right]

theorem actual_interior_positive_vector_energy
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (A D : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ}
    (hD : AEUniformlyElliptic D α) (hSym : AESymmetricCoefficient D)
    (F : Fin n → DerivLp n 2 Ω) (U : WkpSpaceOn n 1 2 Ω)
    (hEq : ∀ v : H10SpaceOn n Ω,
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) U v =
        -(∑ j,⟪F j,derivCoordCLM j v⟫_ℝ))
    (hMatch : ∀ i j,∀ᵐ x ∂domainMeasure n Ω,
      0 < wkpBaseCoordinateCLM U x → A i j x=D i j x)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hη : tsupport η.toFun ⊆ Ω) :
    let T := lipschitzCompositionOn hΩ.isOpen Lp.lipschitzWith_pos_part U
    let q : DerivLp n ∞ Ω := testFunctionLpTop η
    let X := fun i : Fin n => q • wkpCoordinateCLM (singleDerivIndex n i) T
    let Y := fun i : Fin n => partialTestFunctionLpTop (Ω := Ω) η i •
      wkpBaseCoordinateCLM T
    α^2*∑ i,‖X i‖^2 ≤ 8*α*nativeMatrixBilinear D Y Y+
      12*(∑ j,‖(q • interiorPositiveLoad U (F j) : DerivLp n 2 Ω)‖^2)+
      2*α^2*(∑ j,‖Y j‖^2) := by
  let T := lipschitzCompositionOn hΩ.isOpen Lp.lipschitzWith_pos_part U
  let v := cutoffH1ToH10 hΩ.isOpen (squaredCutoff η)
    ((tsupport_squaredCutoff_subset η).trans hη) T
  have hPair : (∑ j,⟪F j,derivCoordCLM j v⟫_ℝ)=
      ∑ j,⟪interiorPositiveLoad U (F j),derivCoordCLM j v⟫_ℝ :=
    Finset.sum_congr rfl fun j _ =>
      actual_interior_positive_cutoff_load_pairing U (F j) (squaredCutoff η) v rfl j
  have hTest :
      interiorVariableCoeffForm (multiplicationCoefficientOperator D) T v=
        -(∑ j,⟪interiorPositiveLoad U (F j),derivCoordCLM j v⟫_ℝ) := by
    rw [←native_posPart_form_eq_of_superlevel_coefficient_eq A D U hMatch v]
    rw [←interiorVariableCoeffForm_posPart_cutoff A U (squaredCutoff η)
      ((tsupport_squaredCutoff_subset η).trans hη),hEq v,hPair]
  exact WeightedCalderon.Extension.atlasFree_cutoff_vector_divergence_energy
    D hD hSym (fun j => interiorPositiveLoad U (F j)) T η v rfl hTest

end WeightedCalderon.CriticalRegularity
