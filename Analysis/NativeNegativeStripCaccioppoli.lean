module

public import NativeNegativeStripEnergy
public import NativeNegativeMeasure
public import NativePositiveSingleTestEnergy

/-!
# Actual negative-strip Caccioppoli with only a global upper matrix budget

The true negative-part squared-cutoff equation and actual restricted load
are constructed from the full native weak PDE. Positive symmetric metric
energy absorbs the cross term without a global lower eigenvalue. The
actual derivative strip is controlled by relative comparison ellipticity
only above theta. Actual lower-tail and restricted-load measure bounds
give the complete quantitative inequality with its true forcing term.
Author: Codex AI; reuse the separately authored
root positive-matrix energy adapter and genuine native truncation proofs.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

theorem native_negative_strip_gradient_energy_le_measure {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (θ ν μ : ℝ) (hθν : θ < ν) (hνμ : ν ≤ μ) (hμ : -1 ≤ μ)
    (A D : Fin n → Fin n → DerivLp n ∞ V) {α : ℝ} (hD : AEUniformlyElliptic D α)
    (hs : AESymmetricCoefficient A) (hApos : AEPositiveSemidefiniteCoefficient A)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (hA : ∀ i j, ‖A i j‖ ≤ Λ)
    (hmatch : ∀ i j, ∀ᵐ x ∂domainMeasure n V,
      0 < wkpBaseCoordinateCLM (u-wkpConstant θ) x → A i j x=D i j x)
    (f : DerivLp n 2 V) (hu : IsInteriorWeakDivergenceSolution A f u)
    (M : ℝ) (hM : 0 ≤ M) (hf : ∀ᵐ x ∂domainMeasure n V, ‖f x‖ ≤ M)
    (hlower : ∀ᵐ x ∂domainMeasure n V, -1 ≤ wkpBaseCoordinateCLM u x)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ V) :
    α*(∑ i : Fin n,‖(testFunctionLpTop (Ω := V) η •
      wkpCoordinateCLM (singleDerivIndex n i) (nativeNegativeStrip u ν μ) : DerivLp n 2 V)‖^2) ≤
      (4*Λ*(∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖)^2*(μ+1)^2+
        2*M*‖testFunctionLpTop (Ω := V) η‖^2*(μ+1))*
          (domainMeasure n V).real {x | wkpBaseCoordinateCLM u x < μ} := by
  obtain ⟨g,hg,heq⟩ := native_negative_part_actual_single_equation A f u hu μ η hη
  let q : DerivLp n ∞ V := testFunctionLpTop η
  let d (i : Fin n) : DerivLp n ∞ V := partialTestFunctionLpTop η i
  let t : DerivLp n 2 V := wkpBaseCoordinateCLM (nativeLowerTruncation u μ)
  let e := (domainMeasure n V).real {x | wkpBaseCoordinateCLM u x < μ}
  have he : 0 ≤ e := measureReal_nonneg
  have hHeight : 0 ≤ μ+1 := by linarith
  have hTail := native_lower_tail_norm_of_lower_bound u μ hμ hlower
  have hgBound := native_negative_restricted_load_norm_le u f g μ M hM hf hg
  have hMetric := native_cutoff_matrix_energy_le_of_single_equation A hs hApos g
    (nativeLowerTruncation u μ) η hη heq
  have hStrip := native_negative_strip_energy_le u θ ν μ hθν hνμ A D hD hApos hmatch q
  have hBY := native_matrix_derivative_tail_energy_upper A Λ hΛ hA d t
  have hCore := (hStrip.trans hMetric).trans (add_le_add (mul_le_mul_of_nonneg_left hBY (by norm_num : (0 : ℝ) ≤ 4)) le_rfl)
  have hhalf : e^(1/2 : ℝ)*e^(1/2 : ℝ)=e := by rw [← sq,← Real.sqrt_eq_rpow,Real.sq_sqrt he]
  have hForce : 2*‖g‖*‖q‖^2*‖t‖ ≤ 2*M*‖q‖^2*(μ+1)*e := by
    calc
      _ ≤ 2*(M*e^(1/2 : ℝ))*‖q‖^2*((μ+1)*e^(1/2 : ℝ)) := by
        gcongr <;> first | exact hgBound | exact hTail.1
      _ = 2*M*‖q‖^2*(μ+1)*(e^(1/2 : ℝ)*e^(1/2 : ℝ)) := by ring
      _ = _ := by rw [hhalf]
  have hFirst := mul_le_mul_of_nonneg_left hTail.2
    (by positivity : 0 ≤ 4*Λ*(∑ i : Fin n,‖d i‖)^2)
  have hFinal := add_le_add hFirst hForce
  calc
    _ ≤ 4*(Λ*(∑ i : Fin n,‖d i‖)^2*‖t‖^2)+2*‖g‖*‖q‖^2*‖t‖ := hCore
    _ = (4*Λ*(∑ i : Fin n,‖d i‖)^2)*‖t‖^2+2*‖g‖*‖q‖^2*‖t‖ := by ring
    _ ≤ (4*Λ*(∑ i : Fin n,‖d i‖)^2)*((μ+1)^2*e)+2*M*‖q‖^2*(μ+1)*e := hFinal
    _ = _ := by dsimp only [d,q,e]; ring


end WeightedCalderon.CriticalRegularity
