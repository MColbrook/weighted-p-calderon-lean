module

public import WeightedRemainderGradient
public import BoundedL2Convergence

/-!
# Actual strong L2 convergence of localised supporting-plane coefficients

Tests are actual vector fields, bounded and supported where the actual
background and positive coefficient have explicit regular bounds. These
are restrictions on tests, not premises asserting a compactness or liminf
conclusion. The L2 coefficient is the actual inverse-square-root flux
quotient for all sufficiently small nonzero parameters; its strong limit
is twice the actual square-root tensor applied to the test.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def smallParameter (δ M t : ℝ) : Prop := t ≠ 0 ∧ |t| ≤ 1 ∧ |t| * M < δ

theorem eventually_smallParameter (δ M : ℝ) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, smallParameter δ M t := by
  have hprod : Tendsto (fun t : ℝ => |t| * M) (𝓝[≠] 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => |t| * M) 0 := by fun_prop
    simpa only [abs_zero, zero_mul] using h.tendsto.mono_left nhdsWithin_le_nhds
  have hprodsmall := hprod.eventually (eventually_lt_nhds hδ)
  have habssmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| ≤ 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with t ht
    have hd : dist t 0 < 1 := ht
    have ha : |t| < 1 := by simpa only [Real.dist_eq, sub_zero] using hd
    exact ha.le
  filter_upwards [self_mem_nhdsWithin, habssmall, hprodsmall] with t ht ht1 htm
  exact ⟨ht, ht1, htm⟩

def regularTestBound (p c C δ M : ℝ) : ℝ :=
  (Real.sqrt (c * δ ^ (p - 2)))⁻¹ *
    (2 * C * (1 + |p - 2|) * (2 * M) ^ (p - 2) * M)

theorem regularTestBound_nonneg (p c C δ M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) :
    0 ≤ regularTestBound p c C δ M := by
  unfold regularTestBound
  positivity

theorem weightedRemainderGradient_norm_le_test_point (p c C δ M : ℝ)
    (hp : 2 ≤ p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hM : 0 < M)
    (γ t : ℝ) (a b : E) (hγhi : γ ≤ C) (hb : ‖b‖ ≤ M)
    (hwindow : b = 0 ∨ c ≤ γ ∧ δ ≤ ‖a‖ ∧ ‖a‖ ≤ M)
    (ht : smallParameter δ M t) :
    ‖weightedRemainderGradient p γ t a b‖ ≤ regularTestBound p c C δ M := by
  rcases hwindow with hzero | ⟨hγlo, halo, hahi⟩
  · rw [hzero, weightedRemainderGradient, secondRemainderGradient_zero, map_zero, norm_zero]
    exact regularTestBound_nonneg p c C δ M hC hM.le
  · exact weightedRemainderGradient_norm_le_local p γ t c C δ M hp hc hδ hM hγlo hγhi
      ht.1 ht.2.1 a b halo hahi hb ht.2.2

theorem tendsto_weightedRemainderGradient_test_point (p c δ M γ : ℝ)
    (hp : 1 < p) (hc : 0 < c) (hδ : 0 < δ) (a b : E)
    (hwindow : b = 0 ∨ c ≤ γ ∧ δ ≤ ‖a‖ ∧ ‖a‖ ≤ M) :
    Tendsto (fun t : ℝ => weightedRemainderGradient p γ t a b)
      (𝓝[≠] 0) (𝓝 ((2 : ℝ) • tensorSqrt p γ a b)) := by
  rcases hwindow with hzero | ⟨hγlo, halo, _⟩
  · simp only [hzero, weightedRemainderGradient, secondRemainderGradient_zero, map_zero, smul_zero]
    exact tendsto_const_nhds
  · exact tendsto_weightedRemainderGradient p γ hp (lt_of_lt_of_le hc hγlo) a b
      (norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hδ halo)))

/-- Actual strong L2 Taylor convergence for every bounded regular test.
The sequence agrees with the literal supporting-plane coefficient
eventually; no convergence or L2 membership is supplied as a premise. -/
theorem exists_L2_supporting_coefficients [IsFiniteMeasure μ]
    (p c C δ M : ℝ) (hp : 2 < p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hM : 0 < M)
    (γ : X → ℝ) (a b : X → E)
    (hγm : AEStronglyMeasurable γ μ) (ham : AEStronglyMeasurable a μ)
    (hbm : AEStronglyMeasurable b μ) (hγhi : ∀ᵐ x ∂μ, γ x ≤ C)
    (hb : ∀ᵐ x ∂μ, ‖b x‖ ≤ M)
    (hwindow : ∀ᵐ x ∂μ, b x = 0 ∨ c ≤ γ x ∧ δ ≤ ‖a x‖ ∧ ‖a x‖ ≤ M)
    (τ : ℕ → ℝ) (hτne : ∀ n, τ n ≠ 0) (hτ : Tendsto τ atTop (𝓝 0)) :
    ∃ (F : ℕ → Lp E 2 μ) (G : Lp E 2 μ),
      (∀ᶠ n in atTop, F n =ᵐ[μ] (fun x => weightedRemainderGradient p (γ x) (τ n) (a x) (b x))) ∧
      G =ᵐ[μ] (fun x => (2 : ℝ) • tensorSqrt p (γ x) (a x) (b x)) ∧
      Tendsto F atTop (𝓝 G) := by
  classical
  let B : ℝ := regularTestBound p c C δ M
  have hB : 0 ≤ B := regularTestBound_nonneg p c C δ M hC hM.le
  have hnorm (t : ℝ) (ht : smallParameter δ M t) :
      ∀ᵐ x ∂μ, ‖weightedRemainderGradient p (γ x) t (a x) (b x)‖ ≤ B := by
    filter_upwards [hγhi, hb, hwindow] with x hγx hbx hwx
    exact weightedRemainderGradient_norm_le_test_point p c C δ M hp.le hc hC hδ hM
      (γ x) t (a x) (b x) hγx hbx hwx ht
  have hmem (t : ℝ) (ht : smallParameter δ M t) :
      MemLp (fun x => weightedRemainderGradient p (γ x) t (a x) (b x)) 2 μ :=
    MemLp.of_bound (weightedRemainderGradient_aestronglyMeasurable p t γ a b hγm ham hbm) B (hnorm t ht)
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun t : ℝ => weightedRemainderGradient p (γ x) t (a x) (b x))
      (𝓝[≠] 0) (𝓝 ((2 : ℝ) • tensorSqrt p (γ x) (a x) (b x))) := by
    filter_upwards [hwindow] with x hwx
    exact tendsto_weightedRemainderGradient_test_point p c δ M (γ x) (by linarith) hc hδ _ _ hwx
  have hGnorm : ∀ᵐ x ∂μ, ‖(2 : ℝ) • tensorSqrt p (γ x) (a x) (b x)‖ ≤ B := by
    filter_upwards [hγhi, hb, hwindow, hpoint] with x hγx hbx hwx hxlim
    apply le_of_tendsto hxlim.norm
    filter_upwards [eventually_smallParameter δ M hδ] with t ht
    exact weightedRemainderGradient_norm_le_test_point p c C δ M hp.le hc hC hδ hM
      (γ x) t (a x) (b x) hγx hbx hwx ht
  have hGmem : MemLp (fun x => (2 : ℝ) • tensorSqrt p (γ x) (a x) (b x)) 2 μ :=
    MemLp.of_bound ((tensorSqrt_aestronglyMeasurable p γ a b hγm ham hbm).const_smul 2) B hGnorm
  let F : ℕ → Lp E 2 μ := fun n => if ht : smallParameter δ M (τ n) then
    (hmem (τ n) ht).toLp (fun x => weightedRemainderGradient p (γ x) (τ n) (a x) (b x)) else 0
  let G : Lp E 2 μ := hGmem.toLp (fun x => (2 : ℝ) • tensorSqrt p (γ x) (a x) (b x))
  have hFae (n : ℕ) (ht : smallParameter δ M (τ n)) :
      F n =ᵐ[μ] (fun x => weightedRemainderGradient p (γ x) (τ n) (a x) (b x)) := by
    dsimp [F]
    rw [dite_eq_left ht]
    exact (hmem (τ n) ht).coeFn_toLp
  have hGae : G =ᵐ[μ] (fun x => (2 : ℝ) • tensorSqrt p (γ x) (a x) (b x)) := hGmem.coeFn_toLp
  have hτNE : Tendsto τ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hτ, Eventually.of_forall hτne⟩
  have hsmall : ∀ᶠ n in atTop, smallParameter δ M (τ n) := hτNE.eventually (eventually_smallParameter δ M hδ)
  have hFnorm : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖F n x‖ ≤ B := by
    filter_upwards [hsmall] with n hn
    filter_upwards [hFae n hn, hnorm (τ n) hn] with x hFx hnx
    rwa [hFx]
  have hGnorm' : ∀ᵐ x ∂μ, ‖G x‖ ≤ B := by
    filter_upwards [hGae, hGnorm] with x hGx hnx
    rwa [hGx]
  have hFall : ∀ᵐ x ∂μ, ∀ n, smallParameter δ M (τ n) →
      F n x = weightedRemainderGradient p (γ x) (τ n) (a x) (b x) := by
    apply ae_all_iff.2
    intro n
    by_cases hn : smallParameter δ M (τ n)
    · filter_upwards [hFae n hn] with x hx
      exact fun _ => hx
    · exact Eventually.of_forall fun _ h => (hn h).elim
  have hpoint' : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (G x)) := by
    filter_upwards [hGae, hpoint, hFall] with x hGx hpx hFx
    rw [hGx]
    have heq : ∀ᶠ n in atTop,
        weightedRemainderGradient p (γ x) (τ n) (a x) (b x) = F n x :=
      hsmall.mono fun n hn => (hFx n hn).symm
    exact (hpx.comp hτNE).congr' heq
  refine ⟨F, G, hsmall.mono (fun n hn => hFae n hn), hGae, ?_⟩
  exact tendsto_L2_of_ae_tendsto_eventually_bounded F G B hB hFnorm hGnorm' hpoint'

end WeightedCalderon

end
