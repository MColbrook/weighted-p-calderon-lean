module

public import SingularSupportingPlane
public import NonnegativeIntegralLimit

/-!
# Sharp actual singular quadratic lower bound

Bounded regular truncations of the actual weak Lp limit are genuine Lp
tests. Their tangent inequalities and the actual Fatou theorem prove
integrability of the literal quadratic density and the sharp integral
lower bound. No weighted form membership or liminf conclusion is an input.
The critical-set constraint is explicit and is derived from bounded costs
in `SingularCriticalCompactness`.
-/

@[expose] public section

set_option maxHeartbeats 1500000

noncomputable section

namespace WeightedCalderon

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem quadratic_nonneg_on_critical_zero (p γ : ℝ) (hp : 1 < p) (hγ : 0 ≤ γ)
    (a b : E) (hcritical : a = 0 → b = 0) :
    0 ≤ ⟪b, fluxDerivative p γ a b⟫_ℝ := by
  by_cases ha : a = 0
  · rw [hcritical ha, inner_zero_left]
  · have hmin : 0 ≤ min 1 (p - 1) := le_min (by norm_num) (by linarith)
    exact le_trans (by positivity) (fluxDerivative_bounds p γ hγ a b ha).1

theorem quadratic_integrable_of_weighted_density (p : ℝ) (hp : 1 < p)
    (γ : X → ℝ) (a b : X → E)
    (hγm : AEStronglyMeasurable γ μ) (ham : AEStronglyMeasurable a μ)
    (hbm : AEStronglyMeasurable b μ) (hγ : ∀ᵐ x ∂μ, 0 ≤ γ x)
    (hcritical : ∀ᵐ x ∂μ, a x = 0 → b x = 0)
    (hweighted : Integrable (fun x => γ x * ‖a x‖ ^ (p - 2) * ‖b x‖ ^ 2) μ) :
    Integrable (fun x => ⟪b x, fluxDerivative p (γ x) (a x) (b x)⟫_ℝ) μ := by
  apply (hweighted.const_mul (max 1 (p - 1))).mono'
    (hbm.inner (fluxDerivative_aestronglyMeasurable p γ a b hγm ham hbm))
  filter_upwards [hγ, hcritical] with x hγx hcx
  rw [Real.norm_eq_abs, abs_of_nonneg (quadratic_nonneg_on_critical_zero p (γ x) hp hγx _ _ hcx)]
  by_cases hax : a x = 0
  · rw [hcx hax, map_zero, inner_zero_left, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, mul_zero]
  · have hu := (fluxDerivative_bounds p (γ x) hγx (a x) (b x) hax).2
    calc
      _ ≤ (γ x * ‖a x‖ ^ (p - 2)) * max 1 (p - 1) * ‖b x‖ ^ 2 := hu
      _ = _ := by ring

variable [IsFiniteMeasure μ]

theorem singular_quadratic_le_cost_limit
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {l : Filter ℕ} [NeBot l] (hl : l ≤ atTop)
    (C R ℓ : ℝ) (hp : 1 < p) (hp2 : p < 2) (hC : 0 ≤ C)
    (γ : X → ℝ) (a : X → E)
    (hγm : AEStronglyMeasurable γ μ) (ham : AEStronglyMeasurable a μ)
    (hγpos : ∀ᵐ x ∂μ, 0 < γ x) (hγhi : ∀ᵐ x ∂μ, γ x ≤ C)
    (τ : ℕ → ℝ) (hτne : ∀ n, τ n ≠ 0) (hτ : Tendsto τ atTop (𝓝 0))
    (b : ℕ → Lp E (ENNReal.ofReal p) μ) (b₀ : Lp E (ENNReal.ofReal p) μ)
    (hbound : ∀ n, ‖b n‖ ≤ R)
    (hweak : ∀ L : StrongDual ℝ (Lp E (ENNReal.ofReal p) μ),
      Tendsto (fun n => L (b n)) l (𝓝 (L b₀)))
    (hcritical : ∀ᵐ x ∂μ, a x = 0 → b₀ x = 0)
    (hFi : ∀ n, Integrable (fun x => secondRemainder p (γ x) (τ n) (a x) (b n x)) μ)
    (hcost : Tendsto (fun n => ∫ x, secondRemainder p (γ x) (τ n) (a x) (b n x) ∂μ) l (𝓝 ℓ)) :
    Integrable (fun x => ⟪b₀ x, fluxDerivative p (γ x) (a x) (b₀ x)⟫_ℝ) μ ∧
      (∫ x, ⟪b₀ x, fluxDerivative p (γ x) (a x) (b₀ x)⟫_ℝ ∂μ) ≤ ℓ := by
  classical
  let q := Real.conjExponent p
  have hconj : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq : 1 < q := hconj.symm.lt
  letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  letI : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p) := hconj.symm.ennrealOfReal
  let S : ℕ → ℝ := fun j => (j : ℝ) + 1
  let δ : ℕ → ℝ := fun j => (S j)⁻¹
  let W : ℕ → Set X := fun j => {x | δ j ≤ ‖a x‖ ∧ ‖b₀ x‖ ≤ S j}
  have hS (j : ℕ) : 0 < S j := by dsimp [S]; positivity
  have hδ (j : ℕ) : 0 < δ j := inv_pos.mpr (hS j)
  have hWM (j : ℕ) : NullMeasurableSet (W j) μ :=
    (nullMeasurableSet_le aemeasurable_const ham.norm.aemeasurable).inter
      (nullMeasurableSet_le (Lp.memLp b₀).aestronglyMeasurable.norm.aemeasurable aemeasurable_const)
  let vmem (j : ℕ) : MemLp ((W j).indicator (b₀ : X → E)) (ENNReal.ofReal p) μ :=
    MemLp.indicator (hWM j) (Lp.memLp b₀)
  let v : ℕ → Lp E (ENNReal.ofReal p) μ := fun j => (vmem j).toLp ((W j).indicator b₀)
  have hvae (j : ℕ) : v j =ᵐ[μ] (W j).indicator (b₀ : X → E) := (vmem j).coeFn_toLp
  have hv (j : ℕ) : ∀ᵐ x ∂μ, ‖v j x‖ ≤ S j := by
    filter_upwards [hvae j] with x hx
    rw [hx]
    by_cases hw : x ∈ W j
    · rw [indicator_of_mem hw]
      exact hw.2
    · rw [indicator_of_notMem hw, norm_zero]
      exact (hS j).le
  have hwindow (j : ℕ) : ∀ᵐ x ∂μ, v j x = 0 ∨ δ j ≤ ‖a x‖ := by
    filter_upwards [hvae j] with x hx
    rw [hx]
    by_cases hw : x ∈ W j
    · exact Or.inr hw.1
    · exact Or.inl (indicator_of_notMem hw _)
  have hvcritical (j : ℕ) : ∀ᵐ x ∂μ, a x = 0 → v j x = 0 := by
    filter_upwards [hwindow j] with x hx hax
    rcases hx with hv0 | halo
    · exact hv0
    · rw [hax, norm_zero] at halo
      linarith [hδ j]
  let Q : X → ℝ := fun x => ⟪b₀ x, fluxDerivative p (γ x) (a x) (b₀ x)⟫_ℝ
  let Qj : ℕ → X → ℝ := fun j x => ⟪v j x, fluxDerivative p (γ x) (a x) (v j x)⟫_ℝ
  have hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x := hγpos.mono fun _ hx => hx.le
  have hQi (j : ℕ) : Integrable (Qj j) μ :=
    quadratic_integrable_of_weighted_density p hp γ a (v j) hγm ham (Lp.memLp (v j)).aestronglyMeasurable
      hγnonneg (hvcritical j) (integrable_singular_regular_test_weight p C (δ j) (S j) hp2 hC
        (hδ j) (hS j) γ a (v j) hγm ham (Lp.memLp (v j)).aestronglyMeasurable hγnonneg hγhi (hv j) (hwindow j))
  have hQpos : ∀ᵐ x ∂μ, 0 ≤ Q x := by
    filter_upwards [hγnonneg, hcritical] with x hx hcx
    exact quadratic_nonneg_on_critical_zero p (γ x) hp hx _ _ hcx
  have hQjpos (j : ℕ) : ∀ᵐ x ∂μ, 0 ≤ Qj j x := by
    filter_upwards [hγnonneg, hvcritical j] with x hx hcx
    exact quadratic_nonneg_on_critical_zero p (γ x) hp hx _ _ hcx
  have htest (j : ℕ) : (∫ x, Qj j x ∂μ) ≤ ℓ := by
    have ht := singular_regular_test_le_cost_limit (q := q) hl C (δ j) (S j) R ℓ hp hp2 hq hC
      (hδ j) (hS j) γ a hγm ham hγpos hγhi τ hτne hτ b b₀ hbound hweak hFi hcost (v j) (hv j) (hwindow j)
    have hcross : (∫ x, ⟪b₀ x, fluxDerivative p (γ x) (a x) (v j x)⟫_ℝ ∂μ) = ∫ x, Qj j x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hvae j] with x hx
      dsimp [Qj]
      rw [hx]
      by_cases hw : x ∈ W j
      · rw [indicator_of_mem hw]
      · rw [indicator_of_notMem hw, map_zero, inner_zero_right, inner_zero_left]
    rw [hcross] at ht
    dsimp [Qj] at *
    linarith
  have hStop : Tendsto S atTop atTop :=
    tendsto_atTop_mono (fun j => by dsimp [S]; linarith)
      (tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop)
  have hδzero : Tendsto δ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hStop
  have hvae_all : ∀ᵐ x ∂μ, ∀ j, v j x = (W j).indicator (b₀ : X → E) x := ae_all_iff.2 hvae
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun j => Qj j x) atTop (𝓝 (Q x)) := by
    filter_upwards [hcritical, hvae_all] with x hcx hvx
    by_cases hax : a x = 0
    · have hbx := hcx hax
      have heq : (fun j => Qj j x) = fun _ => (0 : ℝ) := by
        funext j
        simp only [Qj, hvx j, indicator_apply, hbx, ite_self, inner_zero_left]
      rw [heq]
      simpa only [Q, hbx, inner_zero_left] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · have hapos := norm_pos_iff.mpr hax
      have hsmall := hδzero.eventually (eventually_lt_nhds hapos)
      have hlarge := hStop.eventually (eventually_ge_atTop ‖b₀ x‖)
      apply tendsto_const_nhds.congr'
      filter_upwards [hsmall, hlarge] with j hj hjb
      dsimp [Qj, Q]
      rw [hvx j, indicator_of_mem (show x ∈ W j from ⟨hj.le, hjb⟩)]
  exact integrable_limit_of_nonnegative_integral_bound Q Qj ℓ
    ((Lp.memLp b₀).aestronglyMeasurable.inner
      (fluxDerivative_aestronglyMeasurable p γ a b₀ hγm ham (Lp.memLp b₀).aestronglyMeasurable))
    hQpos hQi hQjpos hpoint htest

end WeightedCalderon

end
