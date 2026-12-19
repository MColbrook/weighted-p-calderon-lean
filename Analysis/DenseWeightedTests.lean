module

public import WeightedRemainderGradient
public import BoundedL2Convergence

/-!
# Actual density of bounded regular tests in the weighted L2 space

The tests are explicitly obtained by truncating the actual inverse tensor
applied to the target vector. The regular windows exhaust every positive
weight/noncritical point; on the critical set the target is zero. Actual
L2 convergence follows from dominated convergence. Thus test density is a
proved conclusion rather than an assumed analytic bridge.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem tensorInverseSqrt_norm_le_window (p c δ γ : ℝ) (hp : 2 ≤ p)
    (hc : 0 < c) (hδ : 0 < δ) (a v : E) (hγ : c ≤ γ) (ha : δ ≤ ‖a‖) :
    ‖tensorInverseSqrt p γ a v‖ ≤ (Real.sqrt (c * δ ^ (p - 2)))⁻¹ * ‖v‖ := by
  have hγpos := lt_of_lt_of_le hc hγ
  have hapos := lt_of_lt_of_le hδ ha
  have hpow : δ ^ (p - 2) ≤ ‖a‖ ^ (p - 2) :=
    Real.rpow_le_rpow hδ.le ha (sub_nonneg.mpr hp)
  have hweight : c * δ ^ (p - 2) ≤ γ * ‖a‖ ^ (p - 2) :=
    mul_le_mul hγ hpow (Real.rpow_nonneg hδ.le _) hγpos.le
  have hrootlo : 0 < Real.sqrt (c * δ ^ (p - 2)) :=
    Real.sqrt_pos.2 (mul_pos hc (Real.rpow_pos_of_pos hδ _))
  have hroot := Real.sqrt_le_sqrt hweight
  have hinv := (inv_le_inv₀ (lt_of_lt_of_le hrootlo hroot) hrootlo).mpr hroot
  exact (tensorInverseSqrt_norm_le p γ hp hγpos a v (norm_ne_zero_iff.mp hapos.ne')).trans
    (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))

theorem exists_dense_regular_tests [IsFiniteMeasure μ]
    {p : ℝ} (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : X → ℝ) (a : X → E) (hγm : AEStronglyMeasurable γ μ)
    (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x) (hγhi : ∀ᵐ x ∂μ, γ x ≤ C)
    (hγpos : ∀ᵐ x ∂μ, 0 < γ x) (ha : MemLp a (ENNReal.ofReal p) μ)
    (ξ : Lp E 2 μ) (hcritical : ∀ᵐ x ∂μ, a x = 0 → ξ x = 0) :
    ∃ (b : ℕ → Lp E (ENNReal.ofReal p) μ) (δ M : ℕ → ℝ),
      (∀ j, 0 < δ j ∧ 0 < M j) ∧
      (∀ j, ∀ᵐ x ∂μ, ‖b j x‖ ≤ M j) ∧
      (∀ j, ∀ᵐ x ∂μ, b j x = 0 ∨ δ j ≤ γ x ∧ δ j ≤ ‖a x‖ ∧ ‖a x‖ ≤ M j) ∧
      Tendsto (fun j => tensorSqrtLp C hp hC γ a hγm hγnonneg hγhi ha (b j)) atTop (𝓝 ξ) := by
  classical
  let R : ℕ → ℝ := fun j => (j : ℝ) + 1
  let δ : ℕ → ℝ := fun j => (R j)⁻¹
  let W : ℕ → Set X := fun j => {x | δ j ≤ γ x ∧ δ j ≤ ‖a x‖ ∧ ‖a x‖ ≤ R j ∧ ‖ξ x‖ ≤ R j}
  let K : ℕ → ℝ := fun j => (Real.sqrt (δ j * (δ j) ^ (p - 2)))⁻¹ * R j
  let M : ℕ → ℝ := fun j => R j + K j
  have hRpos (j : ℕ) : 0 < R j := by dsimp [R]; positivity
  have hδpos (j : ℕ) : 0 < δ j := inv_pos.mpr (hRpos j)
  have hK (j : ℕ) : 0 ≤ K j := by dsimp [K]; positivity
  have hMpos (j : ℕ) : 0 < M j := by dsimp [M]; exact add_pos_of_pos_of_nonneg (hRpos j) (hK j)
  have hRM (j : ℕ) : R j ≤ M j := by dsimp [M]; linarith [hK j]
  have hWM (j : ℕ) : NullMeasurableSet (W j) μ := by
    change NullMeasurableSet ({x | δ j ≤ γ x} ∩ ({x | δ j ≤ ‖a x‖} ∩
      ({x | ‖a x‖ ≤ R j} ∩ {x | ‖ξ x‖ ≤ R j}))) μ
    exact (nullMeasurableSet_le aemeasurable_const hγm.aemeasurable).inter
      ((nullMeasurableSet_le aemeasurable_const ha.aestronglyMeasurable.norm.aemeasurable).inter
        ((nullMeasurableSet_le ha.aestronglyMeasurable.norm.aemeasurable aemeasurable_const).inter
          (nullMeasurableSet_le (Lp.memLp ξ).aestronglyMeasurable.norm.aemeasurable aemeasurable_const)))
  let c : ℕ → X → E := fun j => (W j).indicator (fun x => tensorInverseSqrt p (γ x) (a x) (ξ x))
  have hcm (j : ℕ) : AEStronglyMeasurable (c j) μ :=
    (tensorInverseSqrt_aestronglyMeasurable p γ a ξ hγm ha.aestronglyMeasurable
      (Lp.memLp ξ).aestronglyMeasurable).indicator₀ (hWM j)
  have hcbound (j : ℕ) (x : X) : ‖c j x‖ ≤ M j := by
    by_cases hx : x ∈ W j
    · have hdat : δ j ≤ γ x ∧ δ j ≤ ‖a x‖ ∧ ‖a x‖ ≤ R j ∧ ‖ξ x‖ ≤ R j := hx
      change ‖(W j).indicator (fun y => tensorInverseSqrt p (γ y) (a y) (ξ y)) x‖ ≤ M j
      rw [indicator_of_mem hx]
      have hnorm := tensorInverseSqrt_norm_le_window p (δ j) (δ j) (γ x) hp.le
        (hδpos j) (hδpos j) (a x) (ξ x) hdat.1 hdat.2.1
      have hupper : ‖tensorInverseSqrt p (γ x) (a x) (ξ x)‖ ≤ K j :=
        hnorm.trans (mul_le_mul_of_nonneg_left hdat.2.2.2 (by positivity))
      exact hupper.trans (by dsimp [M]; linarith [hRpos j])
    · simpa only [c, indicator_of_notMem hx, norm_zero] using (hMpos j).le
  have hcLp (j : ℕ) : MemLp (c j) (ENNReal.ofReal p) μ :=
    MemLp.of_bound (hcm j) (M j) (Eventually.of_forall (hcbound j))
  let b : ℕ → Lp E (ENNReal.ofReal p) μ := fun j => (hcLp j).toLp (c j)
  have hbae (j : ℕ) : b j =ᵐ[μ] c j := (hcLp j).coeFn_toLp
  have hχLp (j : ℕ) : MemLp ((W j).indicator (ξ : X → E)) 2 μ :=
    MemLp.indicator (hWM j) (Lp.memLp ξ)
  let χ : ℕ → Lp E 2 μ := fun j => (hχLp j).toLp ((W j).indicator ξ)
  have hχae (j : ℕ) : χ j =ᵐ[μ] (W j).indicator (ξ : X → E) := (hχLp j).coeFn_toLp
  have hTχ (j : ℕ) : tensorSqrtLp C hp hC γ a hγm hγnonneg hγhi ha (b j) = χ j := by
    apply Lp.ext
    filter_upwards [coeFn_tensorSqrtLp C hp hC γ a hγm hγnonneg hγhi ha (b j), hbae j, hχae j]
      with x hTx hbx hχx
    rw [hTx, hbx, hχx]
    by_cases hx : x ∈ W j
    · have hdat : δ j ≤ γ x ∧ δ j ≤ ‖a x‖ ∧ ‖a x‖ ≤ R j ∧ ‖ξ x‖ ≤ R j := hx
      change tensorSqrt p (γ x) (a x) ((W j).indicator (fun y => tensorInverseSqrt p (γ y) (a y) (ξ y)) x) =
        (W j).indicator (ξ : X → E) x
      rw [indicator_of_mem hx, indicator_of_mem hx]
      exact tensorSqrt_inverseSqrt p (γ x) (by linarith) (lt_of_lt_of_le (hδpos j) hdat.1)
        (a x) (ξ x) (norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (hδpos j) hdat.2.1)))
    · simp only [c, indicator_of_notMem hx, map_zero]
  have hRtop : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun j => by dsimp [R]; linarith) (tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop)
  have hδzero : Tendsto δ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hRtop
  have hχall : ∀ᵐ x ∂μ, ∀ j, χ j x = (W j).indicator (ξ : X → E) x := ae_all_iff.2 hχae
  have hχpoint : ∀ᵐ x ∂μ, Tendsto (fun j => χ j x) atTop (𝓝 (ξ x)) := by
    filter_upwards [hγpos, hcritical, hχall] with x hγx hcritx hχx
    by_cases hax : a x = 0
    · have hξx := hcritx hax
      have hconst : (fun j => χ j x) = fun _ => (0 : E) := by
        funext j
        rw [hχx j]
        simp only [indicator_apply, hξx, ite_self]
      rw [hconst, hξx]
      exact tendsto_const_nhds
    · have hapos := norm_pos_iff.mpr hax
      have hγsmall := hδzero.eventually (eventually_lt_nhds hγx)
      have hasmall := hδzero.eventually (eventually_lt_nhds hapos)
      have halarge := hRtop.eventually (eventually_ge_atTop ‖a x‖)
      have hξlarge := hRtop.eventually (eventually_ge_atTop ‖ξ x‖)
      have hmem : ∀ᶠ j in atTop, x ∈ W j := by
        filter_upwards [hγsmall, hasmall, halarge, hξlarge] with j hγj haj haR hξR
        exact ⟨hγj.le, haj.le, haR, hξR⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [hmem] with j hj
      rw [hχx j, indicator_of_mem hj]
  have hχbound : ∀ j, ∀ᵐ x ∂μ, ‖χ j x‖ ≤ ‖ξ x‖ := by
    intro j
    filter_upwards [hχae j] with x hx
    rw [hx]
    by_cases hmem : x ∈ W j
    · rw [indicator_of_mem hmem]
    · rw [indicator_of_notMem hmem, norm_zero]; exact norm_nonneg _
  have hξi : Integrable (fun x => ‖ξ x‖ ^ 2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) ξ ξ
  have hχlim : Tendsto χ atTop (𝓝 ξ) :=
    tendsto_L2_of_ae_tendsto_dominated χ ξ (fun x => ‖ξ x‖)
      (Eventually.of_forall (fun x => norm_nonneg _)) hξi
      (Eventually.of_forall hχbound) (Eventually.of_forall (fun _ => le_rfl)) hχpoint
  refine ⟨b, δ, M, (fun j => ⟨hδpos j, hMpos j⟩), ?_, ?_, ?_⟩
  · intro j
    filter_upwards [hbae j] with x hx
    rw [hx]
    exact hcbound j x
  · intro j
    filter_upwards [hbae j] with x hx
    rw [hx]
    by_cases hmem : x ∈ W j
    · have hdat : δ j ≤ γ x ∧ δ j ≤ ‖a x‖ ∧ ‖a x‖ ≤ R j ∧ ‖ξ x‖ ≤ R j := hmem
      exact Or.inr ⟨hdat.1, hdat.2.1, hdat.2.2.1.trans (hRM j)⟩
    · exact Or.inl (indicator_of_notMem hmem _)
  · have hfun : (fun j => tensorSqrtLp C hp hC γ a hγm hγnonneg hγhi ha (b j)) = χ := funext hTχ
    rw [hfun]
    exact hχlim

end WeightedCalderon

end
