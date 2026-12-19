module

public import AllCappedGradientCompactness
public import ClosedGradientExtension
public import OriginalCappedApproximation
public import GradientMoserExponent
public import UniformGradientNoncriticalTail

/-!
# Actual original noncritical points have genuinely noncritical capped tails

Canonical true capped weak Dirichlet approximations and actual uniform
compact-gradient subsequences are constructed from the source data. The
uniform limit is identified with the actual original continuous weak
representative by a.e. convergence and open-set uniqueness. A true
nonzero original value then constructs one compact interior window and
one common tail index. Every selected actual capped gradient has a
positive lower bound and a common upper bound there. The real epsilon/L
limits and original a.e. gradient convergence are retained. No capped
noncriticality, uniform tail, modulus, H2 limit or smoothness certificate
is supplied. The actual original C1 theorem provides the displayed
continuous-representative input at its subsequent source specialization.
Author: Codex AI; reused actual source approximation,
Arzela-Ascoli/Tietze and native PDE proofs retain their attributions.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace WeakProblem PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology BoundedContinuousFunction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem original_noncritical_point_has_actual_capped_annular_tail {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (u : Space n → ℝ) (g : Space n → Space n)
    (hu : IsWeakSolution D.carrier p γ u g) (ht : SameTrace D.carrier p u f g (gradient f))
    (a : Space n → Space n) (ha : ContinuousOn a (D.carrier : Set (Space n)))
    (hRep : a =ᵐ[volume.restrict D.carrier] g)
    (z : Space n) (S : ℝ) (hS : 0 < S) (hKΩ : closedBall z S ⊆ D.carrier) (hne : a z ≠ 0) :
    ∃ (b : Space n → ℝ) (r c B E : ℝ) (ε L : ℕ → ℝ)
      (U : ℕ → WkpSpaceOn n 1 2 (D.carrier : Set (Space n))),
      ContDiff ℝ (⊤ : ℕ∞) b ∧ HasCompactSupport b ∧
      (∀ x ∈ D.carrier,Real.exp (b x)=γ x) ∧
      0 < r ∧ closedBall z r ⊆ D.carrier ∧ 0 < c ∧ 0 < B ∧ 0 ≤ E ∧
      (∀ j,0 < ε j) ∧ (∀ j,ε j ≤ 1) ∧ (∀ j,1 ≤ L j) ∧
      Tendsto ε atTop (𝓝 0) ∧ Tendsto L atTop atTop ∧
      (∀ j,∀ T : Wkp0SpaceOn n 1 2 (D.carrier : Set (Space n)),
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T)
          (domainMeasure n D.carrier) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T x
          ∂domainMeasure n D.carrier)=0) ∧
      (∀ j,(∫ x,nativeCappedRelativeSize p (ε j) (L j) (U j) x ∂domainMeasure n D.carrier) ≤ E) ∧
      (∀ j,∀ᵐ x ∂volume.restrict (ball z r),c ≤ ‖wkpGradientCLM (U j) x‖ ∧ ‖wkpGradientCLM (U j) x‖ ≤ B) ∧
      ∀ᵐ x ∂domainMeasure n D.carrier,Tendsto (fun j => wkpGradientCLM (U j) x) atTop (𝓝 (g x)) := by
  letI : Fact (0 < n) := ⟨by omega⟩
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
  obtain ⟨E0,U,σ,hE0,hσ,hweak,henergy,_,_,hlim⟩ :=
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
  obtain ⟨R0,B0,hR0,hR01,hB0,hcompact⟩ := exists_actual_capped_uniform_gradient_subsequence_all
    D.carrier.isOpen D.bounded D.nonempty (closedBall z S) (isCompact_closedBall _ _) hKΩ
    p (1/4) hp (by norm_num) (by norm_num) b hb hbc E0 hE0 hq2 hq
    (k0 := 1/2) (k1 := 3/4) (by norm_num) (by norm_num) (by norm_num)
  let R := min S R0/2
  have hR : 0 < R := by dsimp only [R]; positivity
  have hRS : R ≤ S := by have := min_le_left S R0; dsimp only [R]; linarith
  have hRR0 : R ≤ R0 := by have := min_le_right S R0; dsimp only [R]; linarith
  obtain ⟨v,G,F,hFields,hF,hFBound,H,ψ,hψ,hConv⟩ := hcompact z R hR hRR0
    (closedBall_subset_closedBall hRS) (fun j => ε (σ j)) (fun j => L (σ j))
    (fun j => hε (σ j)) (fun j => hε1 (σ j)) (fun j => hL (σ j))
    (fun j => U (σ j)) (fun j => hweakb (σ j)) (fun j => henergy (σ j))
  have hSmallBig : ball z (R/512) ⊆ ball z (R/256) := ball_subset_ball (by linarith)
  have hSmallΩ : ball z (R/512) ⊆ D.carrier :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith : R/512 ≤ S))).trans hKΩ
  have hEach (j : ℕ) : G j =ᵐ[volume.restrict (ball z (R/512))] wkpGradientCLM (U (σ j)) :=
    (hFields j).2.2.2.2.1.filter_mono (ae_mono (Measure.restrict_mono hSmallBig le_rfl))
  have hAll : ∀ᵐ x ∂volume.restrict (ball z (R/512)),∀ j,G j x=wkpGradientCLM (U (σ j)) x :=
    ae_all_iff.mpr hEach
  have hlimSmall := hlim.filter_mono (ae_mono (domainMeasure_le hSmallΩ))
  obtain ⟨G0,hG0,hExtend⟩ := exists_continuous_vector_extension_of_closed
    (isClosed_closedBall : IsClosed (closedBall z (R/512)))
    (⟨fun x => H x,H.continuous⟩ : C(closedBall z (R/512),Space n))
  have hG0AE : G0 =ᵐ[volume.restrict (ball z (R/512))] g := by
    filter_upwards [hAll,hlimSmall,ae_restrict_mem isOpen_ball.measurableSet] with x hxG hxlim hx
    let y : closedBall z (R/512) := ⟨x,ball_subset_closedBall hx⟩
    have hFunctions : (fun j : ℕ => F j y)=(fun j => wkpGradientCLM (U (σ j)) x) := by
      funext j
      exact (hF j y).trans (hxG j)
    have hPoint : Tendsto (fun j : ℕ => F j y) atTop (𝓝 (g x)) := by rw [hFunctions]; exact hxlim
    exact (hExtend y).trans (uniform_gradient_subsequence_pointwise_unique F H ψ hψ hConv y (g x) hPoint)
  have hEq : EqOn G0 a (ball z (R/512)) := Measure.eqOn_open_of_ae_eq
    (hG0AE.trans (hRep.filter_mono (ae_mono (Measure.restrict_mono hSmallΩ le_rfl))).symm)
    isOpen_ball hG0.continuousOn (ha.mono hSmallΩ)
  have hG0ne : G0 z ≠ 0 := by rw [hEq (mem_ball_self (by positivity))]; exact hne
  obtain ⟨r,c,hr,hc,hClosed,hLower⟩ := continuous_nonzero_has_closed_ball_norm_lower
    G0 z (O := ball z (R/512)) isOpen_ball (mem_ball_self (by positivity)) hG0.continuousAt hG0ne
  let T : Set (closedBall z (R/512)) := {y | (y : Space n) ∈ closedBall z r}
  have hHLower : ∀ y ∈ T,c ≤ ‖H y‖ := by
    intro y hy
    have hEy : G0 y = H y := hExtend y
    rw [← hEy]
    exact hLower y hy
  obtain ⟨J,hTail⟩ := uniform_limit_eventually_preserves_lower_norm (F ∘ ψ) H hConv T c hc hHLower
  let I : ℕ → ℕ := fun j => ψ (J+j)
  have hShift : StrictMono (fun j : ℕ => J+j) := by
    intro i j hij
    dsimp only
    omega
  have hI : StrictMono I := hψ.comp hShift
  have hFull : StrictMono (σ ∘ I) := hσ.comp hI
  let ε' : ℕ → ℝ := ε ∘ σ ∘ I
  let L' : ℕ → ℝ := L ∘ σ ∘ I
  let U' : ℕ → WkpSpaceOn n 1 2 (D.carrier : Set (Space n)) := U ∘ σ ∘ I
  refine ⟨b,r,c/2,B0,E0,ε',L',U',hb,hbc,?_,hr,hClosed.trans hSmallΩ,
    half_pos hc,hB0,hE0,(fun j => hε (σ (I j))),(fun j => hε1 (σ (I j))),
    (fun j => hL (σ (I j))),?_,?_,(fun j => hweakb (σ (I j))),
    (fun j => henergy (σ (I j))),?_,?_⟩
  · intro x hx
    exact hmatch x (hKO (subset_closure hx))
  · exact hεlim.comp hFull.tendsto_atTop
  · exact hLlim.comp hFull.tendsto_atTop
  · intro j
    have hSmallRep := hEach (I j)
    have hBsub : ball z r ⊆ ball z (R/512) := ball_subset_closedBall.trans hClosed
    filter_upwards [hSmallRep.filter_mono (ae_mono (Measure.restrict_mono hBsub le_rfl)),
      ae_restrict_mem isOpen_ball.measurableSet] with x hx hxball
    let y : closedBall z (R/512) := ⟨x,ball_subset_closedBall (hBsub hxball)⟩
    have hy : y ∈ T := by
      change x ∈ closedBall z r
      exact ball_subset_closedBall hxball
    have hEval : F (I j) y=wkpGradientCLM (U' j) x := (hF (I j) y).trans hx
    have hLowerJ := hTail (J+j) (by omega) y hy
    change c/2 ≤ ‖F (I j) y‖ at hLowerJ
    rw [← hEval]
    exact ⟨hLowerJ,hFBound (I j) y⟩
  · filter_upwards [hlim] with x hx
    exact hx.comp hI.tendsto_atTop


end WeightedCalderon.CriticalRegularity
