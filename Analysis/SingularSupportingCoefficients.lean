module

public import SingularFluxDifferenceBounds
public import LocalisedSupportingPlane
public import LpDominatedConvergence

/-!
# Actual strong dual-exponent convergence on regular tests, p<2

Only the bounded test is localised away from the actual critical set.
The background itself may have critical points. Measurability, Lq membership,
and strong convergence of the actual flux quotient are proved. The sequence
can then be restricted to an arbitrary weak-limit ultrafilter without assuming
that the ultrafilter is countably generated.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem fluxDerivative_aestronglyMeasurable (p : ℝ) (γ : X → ℝ) (a b : X → E)
    (hγ : AEStronglyMeasurable γ μ) (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) :
    AEStronglyMeasurable (fun x => fluxDerivative p (γ x) (a x) (b x)) μ := by
  have hw : AEStronglyMeasurable (fun x => γ x * ‖a x‖ ^ (p - 2)) μ :=
    (hγ.aemeasurable.mul (ha.norm.aemeasurable.pow_const (p - 2))).aestronglyMeasurable
  have hc : AEStronglyMeasurable (fun x => ((p - 2) * ⟪a x, b x⟫_ℝ) / ‖a x‖ ^ 2) μ :=
    ((aemeasurable_const.mul (ha.inner hb).aemeasurable).div
      (ha.norm.aemeasurable.pow_const (2 : ℕ))).aestronglyMeasurable
  apply (hw.smul (hb.add (hc.smul ha))).congr
  exact Eventually.of_forall fun x => by
    simp only [fluxDerivative_apply, linearizedAction, Pi.smul_apply', Pi.add_apply]

def singularTestBound (p C δ M : ℝ) : ℝ :=
  2 * C * (1 + |p - 2|) * (δ / 2) ^ (p - 2) * M

theorem singularTestBound_nonneg (p C δ M : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) (hM : 0 ≤ M) :
    0 ≤ singularTestBound p C δ M := by
  unfold singularTestBound
  positivity

theorem singularRemainderGradient_norm_le_test_point (p C δ M : ℝ)
    (hp2 : p < 2) (hC : 0 ≤ C) (hδ : 0 < δ) (hM : 0 < M)
    (γ t : ℝ) (a b : E) (hγ : 0 ≤ γ) (hγhi : γ ≤ C) (hb : ‖b‖ ≤ M)
    (hwindow : b = 0 ∨ δ ≤ ‖a‖) (ht : smallParameter (δ / 2) M t) :
    ‖secondRemainderGradient p γ t a b‖ ≤ singularTestBound p C δ M := by
  rcases hwindow with hzero | halo
  · rw [hzero, secondRemainderGradient_zero, norm_zero]
    exact singularTestBound_nonneg p C δ M hC hδ hM.le
  · have hapos : 0 < ‖a‖ := lt_of_lt_of_le hδ halo
    have hsmall : |t| * ‖b‖ ≤ ‖a‖ / 2 := by
      have hprod := mul_le_mul_of_nonneg_left hb (abs_nonneg t)
      linarith [ht.2.2]
    have hpow : (‖a‖ / 2) ^ (p - 2) ≤ (δ / 2) ^ (p - 2) :=
      Real.rpow_le_rpow_of_nonpos (half_pos hδ) (by linarith) (sub_neg.mpr hp2).le
    have hcoef : 0 ≤ 2 * C * (1 + |p - 2|) := by positivity
    calc
      _ ≤ 2 * γ * (1 + |p - 2|) * (‖a‖ / 2) ^ (p - 2) * ‖b‖ :=
        secondRemainderGradient_norm_le_singular_regular p γ t hp2 hγ ht.1 a b
          (norm_ne_zero_iff.mp hapos.ne') hsmall
      _ ≤ 2 * C * (1 + |p - 2|) * (‖a‖ / 2) ^ (p - 2) * ‖b‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγhi (by norm_num))
              (by positivity)) (Real.rpow_nonneg (by positivity) _)) (norm_nonneg _)
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hpow hcoef) hb
        (norm_nonneg _) (mul_nonneg hcoef (Real.rpow_nonneg (half_pos hδ).le _))

theorem tendsto_secondRemainderGradient_regular_test_point (p δ γ : ℝ)
    (hδ : 0 < δ) (a b : E) (hwindow : b = 0 ∨ δ ≤ ‖a‖) :
    Tendsto (fun t : ℝ => secondRemainderGradient p γ t a b)
      (𝓝[≠] 0) (𝓝 ((2 : ℝ) • fluxDerivative p γ a b)) := by
  rcases hwindow with hzero | halo
  · simp only [hzero, secondRemainderGradient_zero, map_zero, smul_zero]
    exact tendsto_const_nhds
  · exact tendsto_secondRemainderGradient p γ a b
      (norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hδ halo)))

theorem exists_Lq_singular_supporting_coefficients [IsFiniteMeasure μ]
    {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (p C δ M : ℝ) (hp2 : p < 2) (hq : 1 < q) (hC : 0 ≤ C) (hδ : 0 < δ) (hM : 0 < M)
    (γ : X → ℝ) (a b : X → E)
    (hγm : AEStronglyMeasurable γ μ) (ham : AEStronglyMeasurable a μ)
    (hbm : AEStronglyMeasurable b μ) (hγ : ∀ᵐ x ∂μ, 0 ≤ γ x) (hγhi : ∀ᵐ x ∂μ, γ x ≤ C)
    (hb : ∀ᵐ x ∂μ, ‖b x‖ ≤ M) (hwindow : ∀ᵐ x ∂μ, b x = 0 ∨ δ ≤ ‖a x‖)
    (τ : ℕ → ℝ) (hτne : ∀ n, τ n ≠ 0) (hτ : Tendsto τ atTop (𝓝 0)) :
    ∃ (F : ℕ → Lp E (ENNReal.ofReal q) μ) (G : Lp E (ENNReal.ofReal q) μ),
      (∀ᶠ n in atTop, F n =ᵐ[μ] (fun x => secondRemainderGradient p (γ x) (τ n) (a x) (b x))) ∧
      G =ᵐ[μ] (fun x => (2 : ℝ) • fluxDerivative p (γ x) (a x) (b x)) ∧
      Tendsto F atTop (𝓝 G) := by
  classical
  let B : ℝ := singularTestBound p C δ M
  have hB : 0 ≤ B := singularTestBound_nonneg p C δ M hC hδ hM.le
  have hnorm (t : ℝ) (ht : smallParameter (δ / 2) M t) :
      ∀ᵐ x ∂μ, ‖secondRemainderGradient p (γ x) t (a x) (b x)‖ ≤ B := by
    filter_upwards [hγ, hγhi, hb, hwindow] with x hγx hγhi_x hbx hwx
    exact singularRemainderGradient_norm_le_test_point p C δ M hp2 hC hδ hM
      (γ x) t (a x) (b x) hγx hγhi_x hbx hwx ht
  have hmem (t : ℝ) (ht : smallParameter (δ / 2) M t) :
      MemLp (fun x => secondRemainderGradient p (γ x) t (a x) (b x)) (ENNReal.ofReal q) μ :=
    MemLp.of_bound (secondRemainderGradient_aestronglyMeasurable p t γ a b hγm ham hbm) B (hnorm t ht)
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun t : ℝ => secondRemainderGradient p (γ x) t (a x) (b x))
      (𝓝[≠] 0) (𝓝 ((2 : ℝ) • fluxDerivative p (γ x) (a x) (b x))) := by
    filter_upwards [hwindow] with x hwx
    exact tendsto_secondRemainderGradient_regular_test_point p δ (γ x) hδ _ _ hwx
  have hGnorm : ∀ᵐ x ∂μ, ‖(2 : ℝ) • fluxDerivative p (γ x) (a x) (b x)‖ ≤ B := by
    filter_upwards [hγ, hγhi, hb, hwindow, hpoint] with x hγx hγhi_x hbx hwx hxlim
    apply le_of_tendsto hxlim.norm
    filter_upwards [eventually_smallParameter (δ / 2) M (half_pos hδ)] with t ht
    exact singularRemainderGradient_norm_le_test_point p C δ M hp2 hC hδ hM
      (γ x) t (a x) (b x) hγx hγhi_x hbx hwx ht
  have hGmem : MemLp (fun x => (2 : ℝ) • fluxDerivative p (γ x) (a x) (b x)) (ENNReal.ofReal q) μ :=
    MemLp.of_bound ((fluxDerivative_aestronglyMeasurable p γ a b hγm ham hbm).const_smul 2) B hGnorm
  let F : ℕ → Lp E (ENNReal.ofReal q) μ := fun n => if ht : smallParameter (δ / 2) M (τ n) then
    (hmem (τ n) ht).toLp (fun x => secondRemainderGradient p (γ x) (τ n) (a x) (b x)) else 0
  let G : Lp E (ENNReal.ofReal q) μ := hGmem.toLp (fun x => (2 : ℝ) • fluxDerivative p (γ x) (a x) (b x))
  have hFae (n : ℕ) (ht : smallParameter (δ / 2) M (τ n)) :
      F n =ᵐ[μ] (fun x => secondRemainderGradient p (γ x) (τ n) (a x) (b x)) := by
    dsimp [F]
    rw [dite_eq_left ht]
    exact (hmem (τ n) ht).coeFn_toLp
  have hGae : G =ᵐ[μ] (fun x => (2 : ℝ) • fluxDerivative p (γ x) (a x) (b x)) := hGmem.coeFn_toLp
  have hτNE : Tendsto τ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hτ, Eventually.of_forall hτne⟩
  have hsmall : ∀ᶠ n in atTop, smallParameter (δ / 2) M (τ n) :=
    hτNE.eventually (eventually_smallParameter (δ / 2) M (half_pos hδ))
  have hFnorm : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖F n x‖ ≤ B := by
    filter_upwards [hsmall] with n hn
    filter_upwards [hFae n hn, hnorm (τ n) hn] with x hFx hnx
    rwa [hFx]
  have hGnorm' : ∀ᵐ x ∂μ, ‖G x‖ ≤ B := by
    filter_upwards [hGae, hGnorm] with x hGx hnx
    rwa [hGx]
  have hFall : ∀ᵐ x ∂μ, ∀ n, smallParameter (δ / 2) M (τ n) →
      F n x = secondRemainderGradient p (γ x) (τ n) (a x) (b x) := by
    apply ae_all_iff.2
    intro n
    by_cases hn : smallParameter (δ / 2) M (τ n)
    · filter_upwards [hFae n hn] with x hx
      exact fun _ => hx
    · exact Eventually.of_forall fun _ h => (hn h).elim
  have hpoint' : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (G x)) := by
    filter_upwards [hGae, hpoint, hFall] with x hGx hpx hFx
    rw [hGx]
    have heq : ∀ᶠ n in atTop,
        secondRemainderGradient p (γ x) (τ n) (a x) (b x) = F n x :=
      hsmall.mono fun n hn => (hFx n hn).symm
    exact (hpx.comp hτNE).congr' heq
  refine ⟨F, G, hsmall.mono (fun n hn => hFae n hn), hGae, ?_⟩
  exact tendsto_Lp_dominated_filter hq F G (fun _ => B) (Eventually.of_forall fun _ => hB)
    (integrable_const _) hFnorm hGnorm' hpoint'

end WeightedCalderon

end
