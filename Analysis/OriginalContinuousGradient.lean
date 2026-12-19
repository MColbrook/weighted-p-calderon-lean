module

public import CappedGradientCompactness
public import ClosedGradientExtension
public import OriginalCappedApproximation
public import GradientMoserExponent

/-!
# Actual original continuous interior gradients for p at least two

The unique original weak Dirichlet solution is first realized by its actual
capped approximating family. The proved source-PDE uniform gradient window
compactness yields a genuinely uniformly convergent subsequence on a closed
ball. Its limit is identified a.e. with the original weak gradient using the
already proved pointwise a.e. convergence. Coordinatewise real Tietze extension
supplies the ambient continuous representative. No original-gradient
continuity, compactness, modulus, or approximation certificate is assumed.
This is interior regularity; no boundary or singular-p conclusion is asserted.
Reuse: the pinned Mathlib Arzela-Ascoli/Tietze results and PDEAtlas native
Sobolev graphs through the explicitly proved preceding modules.
Author of the source assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace WeakProblem
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology BoundedContinuousFunction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

theorem original_weak_gradient_has_local_continuous_representative_of_two_le {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp2 : 2 ≤ p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (u : Space n → ℝ) (g : Space n → Space n)
    (hu : IsWeakSolution D.carrier p γ u g) (ht : SameTrace D.carrier p u f g (gradient f))
    (z : Space n) (r : ℝ) (hr : 0 < r) (hKΩ : closedBall z r ⊆ D.carrier) :
    ∃ s : ℝ,0 < s ∧ s ≤ r ∧ ∃ G : Space n → Space n,
      Continuous G ∧ G =ᵐ[volume.restrict (ball z s)] g := by
  letI : Fact (0 < n) := ⟨by omega⟩
  have hp : 1 < p := lt_of_lt_of_le (by norm_num) hp2
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  let L : ℕ → ℝ := fun j => (j : ℝ) + 1
  have hε j : 0 < ε j := by dsimp [ε]; positivity
  have hε1 j : ε j ≤ 1 := by
    dsimp [ε]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg j))
  have hL j : 1 ≤ L j := by
    dsimp [L]
    exact le_add_of_nonneg_left (Nat.cast_nonneg j)
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hLlim : Tendsto L atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (⌈a⌉₊)] with j hj
    have hja : a ≤ (j : ℝ) := (Nat.le_ceil a).trans (by exact_mod_cast hj)
    dsimp [L]
    linarith
  obtain ⟨E0,U,σ,hE0,_,hweak,henergy,_,_,hlim⟩ :=
    original_weak_gradient_has_capped_approximating_family D hn p hp γ hγ f hf u g hu ht
      ε L hε hε1 hL hεlim hLlim
  obtain ⟨b,O,_,_,_,hb,hbc,hKO,hmatch,_,_,_,_⟩ :=
    exists_original_weight_global_log_bounds D γ hγ
  have hγeq : (fun x => Real.exp (b x)) =ᵐ[domainMeasure n D.carrier] γ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hmatch x (hKO (subset_closure hx))
  have hweakb j (T : Wkp0SpaceOn n 1 2 (D.carrier : Set (Space n))) :
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T)
        (domainMeasure n D.carrier) ∧
      (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T x
        ∂domainMeasure n D.carrier)=0 := by
    obtain ⟨hi,hz⟩ := hweak j T
    have heq : nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T
        =ᵐ[domainMeasure n D.carrier] nativeCappedFluxPair p γ (ε j) (L j) (U j) T := by
      filter_upwards [hγeq] with x hx
      unfold nativeCappedFluxPair
      simp only [hx]
    exact ⟨hi.congr heq.symm,(integral_congr_ae heq).trans hz⟩
  obtain ⟨q,hq2,hq⟩ := exists_gradient_moser_sobolev_exponent n (by omega)
  obtain ⟨R0,B0,hR0,hR01,hB0,hcompact⟩ := exists_actual_capped_uniform_gradient_subsequence
    D.carrier.isOpen D.bounded D.nonempty (closedBall z r) (isCompact_closedBall _ _) hKΩ
    p (1/4) hp2 (by norm_num) (by norm_num) b hb hbc E0 hE0 hq2 hq
    (k0 := 1/2) (k1 := 3/4) (by norm_num) (by norm_num) (by norm_num)
  let R : ℝ := min r R0 / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hRr : R ≤ r := by dsimp [R]; have := min_le_left r R0; linarith
  have hRR0 : R ≤ R0 := by dsimp [R]; have := min_le_right r R0; linarith
  obtain ⟨v,G,F,hRep,hF,_,H,ψ,hψ,hConv⟩ := hcompact z R hR hRR0
    (closedBall_subset_closedBall hRr) (fun j => ε (σ j)) (fun j => L (σ j))
    (fun j => hε (σ j)) (fun j => hε1 (σ j)) (fun j => hL (σ j))
    (fun j => U (σ j)) (fun j => hweakb (σ j)) (fun j => henergy (σ j))
  have hSmallBig : ball z (R/512) ⊆ ball z (R/256) := ball_subset_ball (by linarith)
  have hSmallΩ : ball z (R/512) ⊆ D.carrier :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith : R/512 ≤ r))).trans hKΩ
  have hEach (j : ℕ) : G j =ᵐ[volume.restrict (ball z (R/512))]
      wkpGradientCLM (U (σ j)) :=
    (hRep j).2.2.2.2.1.filter_mono
      (ae_mono (Measure.restrict_mono hSmallBig le_rfl))
  have hAll : ∀ᵐ x ∂volume.restrict (ball z (R/512)),∀ j,G j x=wkpGradientCLM (U (σ j)) x :=
    ae_all_iff.mpr hEach
  have hlimSmall := hlim.filter_mono (ae_mono (domainMeasure_le hSmallΩ))
  obtain ⟨G0,hG0,hExtend⟩ := exists_continuous_vector_extension_of_closed
    (isClosed_closedBall : IsClosed (closedBall z (R/512)))
    (⟨fun x => H x,H.continuous⟩ : C(closedBall z (R/512),Space n))
  refine ⟨R/512,by positivity,by linarith,G0,hG0,?_⟩
  filter_upwards [hAll,hlimSmall,ae_restrict_mem isOpen_ball.measurableSet] with x hxG hxlim hx
  let y : closedBall z (R/512) := ⟨x,ball_subset_closedBall hx⟩
  have hFunctions : (fun j : ℕ => F j y)=(fun j => wkpGradientCLM (U (σ j)) x) := by
    funext j
    exact (hF j y).trans (hxG j)
  have hPoint : Tendsto (fun j : ℕ => F j y) atTop (𝓝 (g x)) := by
    rw [hFunctions]
    exact hxlim
  exact (hExtend y).trans
    (uniform_gradient_subsequence_pointwise_unique F H ψ hψ hConv y (g x) hPoint)


end WeightedCalderon.CriticalRegularity
