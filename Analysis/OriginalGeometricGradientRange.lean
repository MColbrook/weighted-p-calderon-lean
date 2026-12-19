module

public import AllCappedGeometricGradientRange
public import AEVectorRangeLimit
public import OriginalCappedApproximation
public import GradientMoserExponent

/-!
# Actual original weak gradients inherit the genuine geometric range

Canonical true capped weak Dirichlet approximations have the proved
prescribed-scale vector range and converge a.e. to the actual original
weak gradient. A genuine good-point anchor transfers their range to the
literal original gradient, without assuming centre convergence or any
original continuity. The outside constants precede every scale and ball.
Source inputs are the genuine original weak solution/same smooth datum,
all real p>1, positive smooth weight near closure and n>=2.
Reuse: preceding actual original approximation and geometric range proofs;
new limit assembly by Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace WeakProblem PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

theorem original_weak_gradient_has_actual_geometric_range {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (u : Space n → ℝ) (g : Space n → Space n)
    (hu : IsWeakSolution D.carrier p γ u g) (ht : SameTrace D.carrier p u f g (gradient f))
    (K : Set (Space n)) (hK : IsCompact K) (hKΩ : K ⊆ D.carrier) :
    ∃ R0 B t : ℝ,0 < R0 ∧ R0 ≤ 1 ∧ 0 < B ∧ 0 < t ∧ t < 1 ∧
      ∀ N : ℕ,∀ (z : Space n) (R : ℝ),0 < R → R ≤ R0 → closedBall z R ⊆ K →
        ∃ c : Space n,∀ᵐ x ∂volume.restrict (ball z (quarterRadius R (2*N+2))),
          ‖g x-c‖ ≤ B*t^N := by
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
  obtain ⟨R0,B,t,hR0,hR01,hB,ht0,ht1,hRange⟩ := exists_actual_capped_geometric_gradient_range_all
    D.carrier.isOpen D.bounded D.nonempty K hK hKΩ
    p (1/4) hp (by norm_num) (by norm_num) b hb hbc E0 hE0 hq2 hq
    (k0 := 1/2) (k1 := 3/4) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨R0,2*B,t,hR0,hR01,by positivity,ht0,ht1,?_⟩
  intro N z R hR hRR0 hBallK
  let ν : Measure (Space n) := volume.restrict (ball z (quarterRadius R (2*N+2)))
  have hν : ν ≠ 0 := by
    change volume.restrict (ball z (quarterRadius R (2*N+2))) ≠ 0
    intro hzero
    have hz := congrArg (fun μ : Measure (Space n) => μ Set.univ) hzero
    simp only [Measure.restrict_apply_univ] at hz
    exact (measure_ball_pos volume z (quarterRadius_pos hR _)).ne' hz
  have hSmallΩ : ball z (quarterRadius R (2*N+2)) ⊆ D.carrier :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (quarterRadius_le hR.le _))).trans
      (hBallK.trans hKΩ)
  have hRanges (j : ℕ) : ∃ c : Space n,∀ᵐ x ∂ν,‖wkpGradientCLM (U (σ j)) x-c‖ ≤ B*t^N :=
    hRange N (ε (σ j)) (L (σ j)) (hε (σ j)) (hε1 (σ j)) (hL (σ j))
      (U (σ j)) (hweakb (σ j)) (henergy (σ j)) z R hR hRR0 hBallK
  have hLimit : ∀ᵐ x ∂ν,Tendsto (fun j : ℕ => wkpGradientCLM (U (σ j)) x) atTop (𝓝 (g x)) :=
    hlim.filter_mono (ae_mono (domainMeasure_le hSmallΩ))
  obtain ⟨c,hc⟩ := exists_ae_vector_range_of_pointwise_limit ν hν
    (fun j x => wkpGradientCLM (U (σ j)) x) g (B*t^N) hRanges hLimit
  refine ⟨c,?_⟩
  simpa only [mul_assoc] using hc


end WeightedCalderon.CriticalRegularity
