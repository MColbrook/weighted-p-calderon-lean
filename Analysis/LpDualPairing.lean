module

public import Mathlib.MeasureTheory.Function.Holder
public import WeakLpDuality

/-!
# Actual strong/weak Holder pairings

The continuous bilinear map is Mathlib's `ContinuousLinearMap.lpPairing`.
Its coefficient-integral formula and integrability are reused with attribution.
The moving-dual argument follows the checked `WeakLpDuality` proof, adapted
to its explicit scalar-evaluation formulation. No sequential weak metrizability
or countable-generation assumption is imposed on the filter.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.LpDualPairing

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem tendsto_dual_apply_of_scalar_weak
    {ι : Type*} {l : Filter ι} {ell : ι → StrongDual ℝ H} {ellLimit : StrongDual ℝ H}
    (hell : Tendsto ell l (𝓝 ellLimit)) {u : ι → H} {v : H}
    (hu : ∀ L : StrongDual ℝ H, Tendsto (fun i => L (u i)) l (𝓝 (L v)))
    (R : ℝ) (hR : ∀ᶠ i in l, ‖u i‖ ≤ R) :
    Tendsto (fun i => ell i (u i)) l (𝓝 (ellLimit v)) := by
  have herror : Tendsto (fun i => (ell i - ellLimit) (u i)) l (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun i => R * ‖ell i - ellLimit‖)
    · filter_upwards [hR] with i hi
      calc
        ‖(ell i - ellLimit) (u i)‖ ≤ ‖ell i - ellLimit‖ * ‖u i‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖ell i - ellLimit‖ * R := mul_le_mul_of_nonneg_left hi (norm_nonneg _)
        _ = R * ‖ell i - ellLimit‖ := mul_comm _ _
    · have hzero : Tendsto (fun i => ‖ell i - ellLimit‖) l (𝓝 0) := by
        have hconst : Tendsto (fun _ : ι => ellLimit) l (𝓝 ellLimit) := tendsto_const_nhds
        simpa using (hell.sub hconst).norm
      simpa using hzero.const_mul R
  have hsum := herror.add (hu ellLimit)
  convert hsum using 1
  · funext i
    simp
  · simp

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P Q : ENNReal} [Fact (1 ≤ P)] [Fact (1 ≤ Q)] [ENNReal.HolderConjugate Q P]

/-- The actual Holder integral as a continuous linear map into the dual. -/
def innerLpPairing : Lp E Q μ →L[ℝ] StrongDual ℝ (Lp E P μ) :=
  (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).lpPairing μ Q P

theorem innerLpPairing_apply (A : Lp E Q μ) (b : Lp E P μ) :
    innerLpPairing A b = ∫ x, ⟪A x, b x⟫_ℝ ∂μ := by
  rw [innerLpPairing, ContinuousLinearMap.lpPairing_eq_integral]
  rfl

theorem integrable_inner (A : Lp E Q μ) (b : Lp E P μ) :
    Integrable (fun x => ⟪A x, b x⟫_ℝ) μ := by
  exact memLp_one_iff_integrable.mp
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).memLp_of_bilin 1 (Lp.memLp A) (Lp.memLp b))

/-- Actual strong dual-exponent convergence and norm-bounded actual weak
Lp convergence imply convergence of the actual coefficient integrals. -/
theorem tendsto_integral_inner_of_strong_scalar_weak
    {ι : Type*} {l : Filter ι} {A : ι → Lp E Q μ} {A₀ : Lp E Q μ}
    (hA : Tendsto A l (𝓝 A₀)) {b : ι → Lp E P μ} {b₀ : Lp E P μ}
    (hb : ∀ L : StrongDual ℝ (Lp E P μ), Tendsto (fun i => L (b i)) l (𝓝 (L b₀)))
    (R : ℝ) (hR : ∀ᶠ i in l, ‖b i‖ ≤ R) :
    Tendsto (fun i => ∫ x, ⟪A i x, b i x⟫_ℝ ∂μ) l
      (𝓝 (∫ x, ⟪A₀ x, b₀ x⟫_ℝ ∂μ)) := by
  have hdual := (innerLpPairing (μ := μ) (E := E) (P := P) (Q := Q)).continuous.tendsto A₀ |>.comp hA
  simpa only [Function.comp_apply, innerLpPairing_apply] using
    tendsto_dual_apply_of_scalar_weak hdual hb R hR

end WeightedCalderon.LpDualPairing

end
