module

public import CapBoundAllCappedNestedGradientFamily
public import NativeGradientVectorRange
public import NativeSmallAmplitudeGradient
public import QuarterBallRangeGeometry

/-! Genuine cap-bounded geometric gradient range proportional to LOCAL amplitude.
Attributed adaptation of AllCappedGeometricGradientRange by Codex AI;
new Codex AI proof retains the true initial local cap mu in every amplitude bound.
The coefficient world depends on fixed global Ncap, while the range is D*mu*t^j.
All constants precede each actual interior ball, mu, epsilon/L and weak state.
No Holder, unknown-gradient floor or boundary regularity is supplied as a premise. -/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

theorem exists_cap_bounded_capped_geometric_gradient_range_local {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (p θ : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (Ncap : ℝ) (hNcap : 0≤Ncap) (E0 : ℝ) (hE0 : 0 ≤ E0)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {k0 k1 : ℝ} (hθk : θ < k0) (hkk : k0 < k1) (hk1 : k1 < 1) :
    ∃ R0 D t : ℝ,0 < R0 ∧ R0 ≤ 1 ∧ 0 < D ∧ 0 < t ∧ t < 1 ∧
      ∀ N : ℕ,∀ ε L : ℝ,0 < ε → ε ≤ 1 → 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ w : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w) (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x ∂domainMeasure n Ω)=0) →
      (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) ≤ E0 →
      (∀ᵐ x ∂domainMeasure n Ω,‖wkpGradientCLM U x‖≤Ncap) →
      ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),0 < R → R ≤ R0 → closedBall z R ⊆ Ω →
      ∀ μ : ℝ,0<μ →
      (∀ᵐ x ∂domainMeasure n (ball z R),‖wkpGradientCLM U x‖≤μ) →
      ∃ c : EuclideanSpace ℝ (Fin n),∀ᵐ x ∂domainMeasure n (ball z (quarterRadius R (2*N+2))),
        ‖wkpGradientCLM U x-c‖ ≤ D*μ*t^N := by
  obtain ⟨B0,R0,τ,ρ,C,B,hB0,hR0,hR01,hkτ,hτ1,hρ,hρ1,hC,hB,hFamily⟩ :=
    exists_cap_bounded_capped_nested_gradient_family_all hΩ hΩb hΩne
      p θ hp hθ hθ1 b hb hbc Ncap hNcap E0 hE0 hq2 hq hθk hkk hk1
  let t := max τ ρ
  let D := Real.sqrt (n : ℝ)*(2+C*B)
  have hτ : 0 ≤ τ := by linarith
  have ht : 0 < t := hρ.trans_le (le_max_right τ ρ)
  have ht1 : t < 1 := max_lt hτ1 hρ1
  have hsqrt : 0 < Real.sqrt (n : ℝ) := zero_lt_one.trans_le native_sqrt_card_ge_one
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨R0,D,t,hR0,hR01,hD,ht,ht1,?_⟩
  intro N ε L hε hε1 hL U hweak henergy hcapN z R hR hRR0 hBallΩ μ hμ hLocal
  obtain ⟨W,Q,hW,hQ,hQB,hQcap,hCase,hRec⟩ :=
    hFamily ε L hε hε1 hL U hweak henergy hcapN z R hR hRR0 hBallΩ
  let A (j : ℕ) := nativeMaximumComponentAmplitude (domainMeasure n (ball z (quarterRadius R j))) (Q j)
  let P (j : ℕ) : Prop := ∀ᵐ x ∂domainMeasure n (ball z (quarterRadius R (j+1))),
    k0*A j ≤ ‖wkpGradientCLM U x‖
  obtain ⟨_,_hA0global,_,hStep⟩ := hRec
  have hAmpB (j : ℕ) : A j ≤ μ := by
    have hGrad : (wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (W j)) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
          domainMeasure n (ball z (quarterRadius R j))] wkpGradientCLM U := by
      rw [hW j]
      exact wkpGradientCLM_restrictCLM_ae isOpen_ball.measurableSet
        (quarterBall_subset_ambient z hR.le hBallΩ j) U
    have hCapW : ∀ᵐ x ∂domainMeasure n (ball z (quarterRadius R j)),
        ‖wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (W j)) x‖≤μ := by
      filter_upwards [hGrad,hLocal.filter_mono (ae_mono (domainMeasure_le
        (ball_subset_ball (quarterRadius_le hR.le j))))] with x hg hc
      rw [hg]
      exact hc
    obtain ⟨S,hS,hSB,_,_,_⟩ := exists_actual_native_gradient_amplitude
      (lowerOrderCLM (by omega : 1≤2) (W j)) μ hμ.le hCapW
    have hQS : Q j=S := Lp.ext ((hQ j).trans hS.symm)
    exact (native_maximum_component_amplitude_le_vector _ (Q j)).trans (by
      rw [hQS]
      exact hSB)
  have hA0 : A 0≤μ := hAmpB 0
  let η := μ*t^N
  have hη : 0 < η := mul_pos hμ (pow_pos ht _)
  have hηTol : Real.sqrt (n : ℝ)*η ≤ D*μ*t^N := by
    dsimp only [η,D]
    have hpos : 0 ≤ Real.sqrt (n : ℝ)*μ*t^N := by positivity
    have hExtra : 0 ≤ Real.sqrt (n : ℝ)*μ*t^N*(C*B) := mul_nonneg hpos (mul_nonneg hC.le hB)
    nlinarith only [hpos,hExtra]
  have hSmallAt (j : ℕ) (hj : j ≤ N) (hSmall : A j ≤ η) :
      ∃ c : EuclideanSpace ℝ (Fin n),∀ᵐ x ∂domainMeasure n (ball z (quarterRadius R (2*N+2))),
        ‖wkpGradientCLM U x-c‖ ≤ D*μ*t^N := by
    have hb := native_ambient_gradient_bound_of_component_amplitude isOpen_ball.measurableSet
      (quarterBall_subset_ambient z hR.le hBallΩ j) U (W j) (hW j) (Q j) (hQ j) hSmall
    have hsub : ball z (quarterRadius R (2*N+2)) ⊆ ball z (quarterRadius R j) :=
      ball_subset_ball ((quarterRadius_antitone hR.le) (by omega))
    refine ⟨0,?_⟩
    filter_upwards [hb.filter_mono (ae_mono (domainMeasure_le hsub))] with x hx
    simpa only [sub_zero] using hx.trans hηTol
  rcases finite_amplitude_drop_or_event A P hτ hStep N with hSmall | ⟨j,hj,hCollarAmbient⟩
  · apply hSmallAt N le_rfl
    calc
      A N ≤ τ^N*A 0 := hSmall
      _ ≤ τ^N*μ := mul_le_mul_of_nonneg_left hA0 (pow_nonneg hτ _)
      _ ≤ t^N*μ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ (le_max_left τ ρ) N) hμ.le
      _ = η := by dsimp only [η]; ring
  by_cases hSmall : A j ≤ η
  · exact hSmallAt j hj.le hSmall
  have hMpos : 0 < A j := hη.trans (lt_of_not_ge hSmall)
  rcases hCase j with hzero | ⟨_,_,hDecay⟩
  · have hA0 : A j ≤ 0 := (native_maximum_component_amplitude_le_vector _ (Q j)).trans_eq hzero.1
    exact False.elim ((not_le_of_gt hMpos) hA0)
  let Rc := quarterRadius R (j+1)
  have hRc : 0 < Rc := quarterRadius_pos hR (j+1)
  have hRcSub : ball z Rc ⊆ ball z (quarterRadius R j) :=
    ball_subset_ball ((quarterRadius_antitone hR.le) (Nat.le_succ j))
  have hGrad : (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) (W j)) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n (ball z (quarterRadius R j))] wkpGradientCLM U := by
    rw [hW j]
    exact wkpGradientCLM_restrictCLM_ae isOpen_ball.measurableSet
      (quarterBall_subset_ambient z hR.le hBallΩ j) U
  have hCollar : ∀ᵐ x ∂domainMeasure n (ball z Rc),
      k0*A j ≤ ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) (W j)) x‖ := by
    filter_upwards [hCollarAmbient,hGrad.filter_mono (ae_mono (domainMeasure_le hRcSub))] with x hx hg
    rwa [hg]
  have hMeans (i : Fin n) : ∃ d : ℝ,∀ᵐ x ∂domainMeasure n (ball z ((1/4 : ℝ)^(N+1)*Rc)),
      |wkpBaseCoordinateCLM ((1/A j) • partialDerivCLM i (W j)) x-d| ≤
        ρ^(N+1)*(1+C*Rc^2*B) :=
    hDecay 1 (by norm_num) i z Rc hRc hRcSub hCollar (N+1)
  choose d hd using hMeans
  have hScale : (1/4 : ℝ)^(N+1)*Rc ≤ Rc :=
    mul_le_of_le_one_left hRc.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hν : domainMeasure n (ball z ((1/4 : ℝ)^(N+1)*Rc)) ≤
      domainMeasure n (ball z (quarterRadius R j)) :=
    domainMeasure_le ((ball_subset_ball hScale).trans hRcSub)
  have hE : 0 ≤ ρ^(N+1)*(1+C*Rc^2*B) := by positivity
  obtain ⟨c,hc⟩ := native_component_means_to_ambient_gradient_range hν isOpen_ball.measurableSet
    (quarterBall_subset_ambient z hR.le hBallΩ j) U (W j) (hW j) (Q j) (hQ j) hMpos d hE hd
  have hRc1 : Rc ≤ 1 := ((quarterRadius_le hR.le (j+1)).trans hRR0).trans hR01
  have hRc2 : Rc^2 ≤ 1 := by nlinarith only [hRc.le,hRc1]
  have hError : 1+C*Rc^2*B ≤ 1+C*B := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRc2 hC.le) hB
    nlinarith only [hh]
  have hPow : ρ^(N+1) ≤ t^N := by
    calc
      _ = ρ^N*ρ := pow_succ _ _
      _ ≤ ρ^N*1 := mul_le_mul_of_nonneg_left hρ1.le (pow_nonneg hρ.le _)
      _ ≤ t^N := by simpa only [mul_one] using pow_le_pow_left₀ hρ.le (le_max_right τ ρ) N
  have hTol : Real.sqrt (n : ℝ)*(A j*(ρ^(N+1)*(1+C*Rc^2*B))) ≤ D*μ*t^N := by
    calc
      _ ≤ Real.sqrt (n : ℝ)*(μ*(t^N*(1+C*B))) := by
        gcongr <;> first | exact hAmpB j | exact hPow | exact hError
      _ ≤ D*μ*t^N := by
        dsimp only [D]
        nlinarith only [mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (mul_nonneg hμ.le (pow_nonneg ht.le N))]
  have hDeep : ball z (quarterRadius R (2*N+2)) ⊆ ball z ((1/4 : ℝ)^(N+1)*Rc) :=
    quarterBall_subset_geometric_window z hR.le (j+1) (N+1) (2*N+2) (by omega)
  refine ⟨c,?_⟩
  filter_upwards [hc.filter_mono (ae_mono (domainMeasure_le hDeep))] with x hx
  exact hx.trans hTol


end WeightedCalderon.CriticalRegularity
