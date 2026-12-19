module

public import WeightedGradientCompletion

/-!
# Actual critical-set support of the weighted completion

The actual restriction map between L2 spaces is a bounded linear identity
on a.e. classes. Its closed kernel consists of fields vanishing on the
critical set. The explicit square-root tensor vanishes at critical
backgrounds when p>2, so the actual weighted-gradient closure and every
actual admissible affine limit vanish there. No support conclusion is
assumed as a field.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon

open EllipticPdes Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- The critical-set restriction really is concentrated where the actual
background vanishes, even for an a.e. measurable representative. -/
theorem ae_zero_on_criticalSet [MeasurableSpace E] [BorelSpace E]
    (a : X → E) (ha : AEStronglyMeasurable a μ) :
    ∀ᵐ x ∂μ.restrict {x | a x = 0}, a x = 0 := by
  have hZ : NullMeasurableSet {x | a x = 0} μ :=
    ha.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton (0 : E))
  exact ae_restrict_mem₀ hZ

def restrictLpTwo (Z : Set X) : Lp E 2 μ →L[ℝ] Lp E 2 (μ.restrict Z) :=
  Lp.LpToLpOfMeasureLeSMul (c := (1 : ℝ≥0∞)) (by simp)
    (by simpa only [one_smul] using (Measure.restrict_le_self (μ := μ) (s := Z)))

theorem coeFn_restrictLpTwo (Z : Set X) (G : Lp E 2 μ) :
    restrictLpTwo Z G =ᵐ[μ.restrict Z] G :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (c := (1 : ℝ≥0∞)) (by simp)
    (by simpa only [one_smul] using (Measure.restrict_le_self (μ := μ) (s := Z))) G

def criticalZeroSubspace (Z : Set X) : ClosedSubmodule ℝ (Lp E 2 μ) :=
  { toSubmodule := (restrictLpTwo (E := E) (μ := μ) Z).ker
    isClosed' := (restrictLpTwo (E := E) (μ := μ) Z).isClosed_ker }

theorem tensorSqrt_at_zero (p γ : ℝ) (hp : 2 < p) (b : E) :
    tensorSqrt p γ (0 : E) b = 0 := by
  rw [tensorSqrt_apply]
  simp only [tensorSqrtAction, norm_zero, Real.zero_rpow (sub_pos.mpr hp).ne',
    mul_zero, Real.sqrt_zero, zero_smul]

theorem restrict_tensorSqrtLp_zero {p : ℝ} (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : X → ℝ) (a : X → E) (hγm : AEStronglyMeasurable γ μ)
    (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x) (hγC : ∀ᵐ x ∂μ, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) μ) (Z : Set X)
    (hcritical : ∀ᵐ x ∂μ.restrict Z, a x = 0) (G : Lp E (ENNReal.ofReal p) μ) :
    restrictLpTwo Z (tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha G) = 0 := by
  have hzero : (0 : Lp E 2 (μ.restrict Z)) =ᵐ[μ.restrict Z] (fun _ => (0 : E)) :=
    Lp.coeFn_zero E 2 (μ.restrict Z)
  apply Lp.ext
  filter_upwards [coeFn_restrictLpTwo Z (tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha G),
    ae_restrict_of_ae (coeFn_tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha G),
    hcritical, hzero] with x hR hT hax h0
  rw [hR, hT, hax, tensorSqrt_at_zero p (γ x) hp]
  exact h0.symm

theorem mem_criticalZero_iff (Z : Set X) (G : Lp E 2 μ) :
    G ∈ criticalZeroSubspace Z ↔ G =ᵐ[μ.restrict Z] (fun _ => (0 : E)) := by
  have hzero : (0 : Lp E 2 (μ.restrict Z)) =ᵐ[μ.restrict Z] (fun _ => (0 : E)) :=
    Lp.coeFn_zero E 2 (μ.restrict Z)
  constructor
  · intro hmem
    change restrictLpTwo Z G = 0 at hmem
    have hR := coeFn_restrictLpTwo Z G
    rw [hmem] at hR
    exact hR.symm.trans hzero
  · intro hz
    change restrictLpTwo Z G = 0
    apply Lp.ext
    exact (coeFn_restrictLpTwo Z G).trans (hz.trans hzero.symm)

namespace WeightedCompletion

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} [ν.IsAddHaarMeasure] {Ω : Set E}
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem weightedGradientClosure_le_criticalZero (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : E → ℝ) (a : E → E) (hγm : AEStronglyMeasurable γ (ν.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂ν.restrict Ω, 0 ≤ γ x) (hγC : ∀ᵐ x ∂ν.restrict Ω, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (ν.restrict Ω)) (Z : Set E)
    (hcritical : ∀ᵐ x ∂(ν.restrict Ω).restrict Z, a x = 0) :
    (weightedGradientClosure C hp hC γ a hγm hγnonneg hγC ha).toSubmodule ≤
      (criticalZeroSubspace (E := E) (μ := ν.restrict Ω) Z).toSubmodule := by
  intro ξ hξ
  have hclosure : ξ ∈ closure (LinearMap.range
      (zeroWeightedGradient C hp hC γ a hγm hγnonneg hγC ha) : Set (Lp E 2 (ν.restrict Ω))) := hξ
  apply closure_minimal ?_ (criticalZeroSubspace (E := E) (μ := ν.restrict Ω) Z).isClosed' hclosure
  rintro _ ⟨U, rfl⟩
  change restrictLpTwo Z (zeroWeightedGradient C hp hC γ a hγm hγnonneg hγC ha U) = 0
  exact restrict_tensorSqrtLp_zero C hp hC γ a hγm hγnonneg hγC ha Z hcritical
    (DirichletGraph.vectorGradient U)

/-- Every actual affine weighted limit vanishes on the critical set,
including the selected affine minimiser. -/
theorem affine_weighted_vanishes_critical (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : E → ℝ) (a : E → E) (hγm : AEStronglyMeasurable γ (ν.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂ν.restrict Ω, 0 ≤ γ x) (hγC : ∀ᵐ x ∂ν.restrict Ω, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (ν.restrict Ω)) (Z : Set E)
    (hcritical : ∀ᵐ x ∂(ν.restrict Ω).restrict Z, a x = 0)
    (G : Lp E (ENNReal.ofReal p) (ν.restrict Ω)) (ξ : Lp E 2 (ν.restrict Ω))
    (hξ : ξ - tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha G ∈
      weightedGradientClosure C hp hC γ a hγm hγnonneg hγC ha) :
    ξ =ᵐ[(ν.restrict Ω).restrict Z] (fun _ => (0 : E)) := by
  apply (mem_criticalZero_iff Z ξ).mp
  have hd := weightedGradientClosure_le_criticalZero C hp hC γ a hγm hγnonneg hγC ha Z hcritical hξ
  have hG : tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha G ∈
      criticalZeroSubspace (E := E) (μ := ν.restrict Ω) Z :=
    restrict_tensorSqrtLp_zero C hp hC γ a hγm hγnonneg hγC ha Z hcritical G
  have h := (criticalZeroSubspace (E := E) (μ := ν.restrict Ω) Z).toSubmodule.add_mem hd hG
  convert! h using 1
  abel

end WeightedCompletion

end WeightedCalderon

end
