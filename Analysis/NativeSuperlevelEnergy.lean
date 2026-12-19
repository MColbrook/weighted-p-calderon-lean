module

public import NativeSuperlevelCoefficient
public import NativeSingleTestEnergy

/-!
# Actual superlevel Caccioppoli after coefficient change

A genuine full weak equation and genuine coefficient agreement on the
positive level set supply the actual squared-cutoff equation. The true
native superlevel-restricted scalar forcing is constructed, and the
single-test energy algebra gives Caccioppoli with only the changed
coefficient bounds. No full weak equation for the truncation is assumed.
Reuse: PDEAtlas Team Apache-2.0 superlevel forcing localization, immutable
commit 5667695a5658fd715b2b0066e961f33fe056b258, DeGiorgi/Energy.lean.
New coefficient-changed assembly: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem native_superlevel_gradient_sq_le_of_coefficient_change {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    [IsFiniteMeasure (domainMeasure n Ω)]
    (a B : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ} (hB : AEUniformlyElliptic B α)
    (f : DerivLp n 2 Ω) (u : WkpSpaceOn n 1 2 Ω)
    (hu : IsInteriorWeakDivergenceSolution a f u) (k : ℝ)
    (hmatch : ∀ i j, ∀ᵐ x ∂domainMeasure n Ω,
      0 < wkpBaseCoordinateCLM (u-wkpConstant k) x → a i j x=B i j x)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ Ω) :
    let U := u-wkpConstant k
    let T := lipschitzCompositionOn hΩ.isOpen Lp.lipschitzWith_pos_part U
    let q : DerivLp n ∞ Ω := testFunctionLpTop η
    ∃ g : DerivLp n 2 Ω,
      (g : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
        (fun x => if 0 < wkpBaseCoordinateCLM U x then f x else 0) ∧
      α^2 * ∑ i : Fin n, ‖(q • wkpCoordinateCLM (singleDerivIndex n i) T : DerivLp n 2 Ω)‖^2 ≤
        4 * (∑ i : Fin n,∑ j : Fin n,‖B i j‖*‖partialTestFunctionLpTop (Ω := Ω) η i‖)^2 *
          ‖wkpBaseCoordinateCLM T‖^2 +
        2*α*‖q‖^2*‖g‖*‖wkpBaseCoordinateCLM T‖ := by
  classical
  let U := u-wkpConstant k
  let T := lipschitzCompositionOn hΩ.isOpen Lp.lipschitzWith_pos_part U
  let q : DerivLp n ∞ Ω := testFunctionLpTop η
  let d (i : Fin n) : DerivLp n ∞ Ω := partialTestFunctionLpTop η i
  let t : DerivLp n 2 Ω := wkpBaseCoordinateCLM T
  let dt (i : Fin n) : DerivLp n 2 Ω := wkpCoordinateCLM (singleDerivIndex n i) T
  let E := {x | 0 < wkpBaseCoordinateCLM U x}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable
  let g : DerivLp n 2 Ω := (MemLp.indicator hE.nullMeasurableSet (Lp.memLp f)).toLp _
  have hg : (g : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω]
      fun x ↦ if 0 < wkpBaseCoordinateCLM U x then f x else 0 :=
    MemLp.coeFn_toLp _
  refine ⟨g, hg, ?_⟩
  let v := cutoffH1ToH10 hΩ.isOpen (squaredCutoff η)
    ((tsupport_squaredCutoff_subset η).trans hη) T
  have hload : loadFunctional f v = loadFunctional g v := by
    rw [loadFunctional_apply, loadFunctional_apply, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    have hv : (baseCoordCLM v : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω]
        fun x ↦ (squaredCutoff η).toFun x * t x :=
      cutoffCLM_base_apply_ae (squaredCutoff η) T
    filter_upwards [hg, hv,
      lipschitzCompositionOn_posPart_coordinate_ae U (baseIndex n 1)]
        with x hx hvx htx
    change t x = if 0 < wkpBaseCoordinateCLM U x then
      wkpBaseCoordinateCLM U x else 0 at htx
    by_cases h : 0 < wkpBaseCoordinateCLM U x
    · rw [hx, ite_eq_left h]
    · rw [ite_eq_right h] at htx
      simp only [hvx, htx, mul_zero, inner_zero_right]
  have heq := native_superlevel_cutoff_equation_of_coefficient_change a B f u hu k hmatch
    (squaredCutoff η) ((tsupport_squaredCutoff_subset η).trans hη)
  change interiorVariableCoeffForm (multiplicationCoefficientOperator B) T v = loadFunctional f v at heq
  exact native_cutoff_gradient_sq_le_of_single_equation B hB g T η hη (heq.trans hload)


end WeightedCalderon.CriticalRegularity
