module

public import AllCappedFiniteGradientStopping
public import NativeGradientVectorRange
public import NativeSmallAmplitudeGradient
public import QuarterBallRangeGeometry

/-!
# Uniform essential gradient ranges from the actual capped PDE, all p>1

A true positive range target chooses one finite quarter-scale index
before every original epsilon/L, native weak state, centre and initial
compact interior ball. The actual nested PDE family and genuine stopping
alternative give either a small real component amplitude or a true
collar. Actual inhomogeneous collar decay and the proved Euclidean
sqrt(n) conversion give one genuine vector centre on the fixed deeper
ball. No recurrence, class, mean, modulus or regularity certificate is a
source premise. This is still an essential-range theorem for the capped
states; original limiting and boundary gradient continuity are separate.
Author: Codex AI. This all-p extension reuses the full
preceding p>=2 proof body, with its source construction replaced by the
actual all-p singular/degenerate primitive positivity theorem.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

theorem exists_actual_capped_uniform_gradient_range_all {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (p θ : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (E0 : ℝ) (hE0 : 0 ≤ E0)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {k0 k1 : ℝ} (hθk : θ < k0) (hkk : k0 < k1) (hk1 : k1 < 1) :
    ∃ R0 : ℝ,0 < R0 ∧ R0 ≤ 1 ∧
      ∀ δ : ℝ,0 < δ → ∃ J : ℕ,∀ ε L : ℝ,0 < ε → ε ≤ 1 → 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ w : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w) (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x ∂domainMeasure n Ω)=0) →
      (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) ≤ E0 →
      ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),0 < R → R ≤ R0 → closedBall z R ⊆ K →
      ∃ c : EuclideanSpace ℝ (Fin n),∀ᵐ x ∂domainMeasure n (ball z (quarterRadius R J)),
        ‖wkpGradientCLM U x-c‖ ≤ δ := by
  obtain ⟨B0,R0,τ,ρ,C,B,hB0,hR0,hR01,hkτ,hτ1,hρ,hρ1,hC,hB,hStopping⟩ :=
    exists_actual_capped_finite_gradient_stopping_all hΩ hΩb hΩne K hK hKΩ
      p θ hp hθ hθ1 b hb hbc E0 hE0 hq2 hq hθk hkk hk1
  refine ⟨R0,hR0,hR01,?_⟩
  intro δ hδ
  have hDen : 0 < Real.sqrt (n : ℝ)+1 := by positivity
  let η := δ/(Real.sqrt (n : ℝ)+1)
  have hη : 0 < η := div_pos hδ hDen
  have hηBound : Real.sqrt (n : ℝ)*η ≤ δ := by
    dsimp only [η]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hDen).mpr
    nlinarith only [hδ.le]
  obtain ⟨N,hN⟩ := hStopping η hη
  let Budget := Real.sqrt (n : ℝ)*B0*(1+C*B)
  have hLim : Tendsto (fun m : ℕ => ρ^m*Budget) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1).mul_const Budget
  obtain ⟨m,hm⟩ := Filter.eventually_atTop.mp (hLim.eventually (gt_mem_nhds hδ))
  refine ⟨N+m+1,?_⟩
  intro ε L hε hε1 hL U hweak henergy z R hR hRR0 hBallK
  obtain ⟨W,Q,hW,hQ,hQB,hQcap,hCase,hStop⟩ :=
    hN ε L hε hε1 hL U hweak henergy z R hR hRR0 hBallK
  let A (j : ℕ) := nativeMaximumComponentAmplitude (domainMeasure n (ball z (quarterRadius R j))) (Q j)
  have hAmpB (j : ℕ) : A j ≤ B0 := (native_maximum_component_amplitude_le_vector _ (Q j)).trans (hQB j)
  have hSmallAt (j : ℕ) (hj : j ≤ N) (hSmall : A j ≤ η) :
      ∃ c : EuclideanSpace ℝ (Fin n),∀ᵐ x ∂domainMeasure n (ball z (quarterRadius R (N+m+1))),
        ‖wkpGradientCLM U x-c‖ ≤ δ := by
    have hb := native_ambient_gradient_bound_of_component_amplitude isOpen_ball.measurableSet
      (quarterBall_subset_ambient z hR.le (hBallK.trans hKΩ) j) U (W j) (hW j) (Q j) (hQ j) hSmall
    have hsub : ball z (quarterRadius R (N+m+1)) ⊆ ball z (quarterRadius R j) :=
      ball_subset_ball ((quarterRadius_antitone hR.le) (by omega))
    refine ⟨0,?_⟩
    filter_upwards [hb.filter_mono (ae_mono (domainMeasure_le hsub))] with x hx
    simpa only [sub_zero] using hx.trans hηBound
  rcases hStop with hSmall | ⟨j,hj,hCollarAmbient⟩
  · exact hSmallAt N le_rfl hSmall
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
      (quarterBall_subset_ambient z hR.le (hBallK.trans hKΩ) j) U
  have hCollar : ∀ᵐ x ∂domainMeasure n (ball z Rc),
      k0*A j ≤ ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) (W j)) x‖ := by
    filter_upwards [hCollarAmbient,hGrad.filter_mono (ae_mono (domainMeasure_le hRcSub))] with x hx hg
    rwa [hg]
  have hMeans (i : Fin n) : ∃ d : ℝ,∀ᵐ x ∂domainMeasure n (ball z ((1/4 : ℝ)^m*Rc)),
      |wkpBaseCoordinateCLM ((1/A j) • partialDerivCLM i (W j)) x-d| ≤
        ρ^m*(1+C*Rc^2*B) :=
    hDecay 1 (by norm_num) i z Rc hRc hRcSub hCollar m
  choose d hd using hMeans
  have hScale : (1/4 : ℝ)^m*Rc ≤ Rc :=
    mul_le_of_le_one_left hRc.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hν : domainMeasure n (ball z ((1/4 : ℝ)^m*Rc)) ≤
      domainMeasure n (ball z (quarterRadius R j)) :=
    domainMeasure_le ((ball_subset_ball hScale).trans hRcSub)
  have hE : 0 ≤ ρ^m*(1+C*Rc^2*B) := by positivity
  obtain ⟨c,hc⟩ := native_component_means_to_ambient_gradient_range hν isOpen_ball.measurableSet
    (quarterBall_subset_ambient z hR.le (hBallK.trans hKΩ) j) U (W j) (hW j) (Q j) (hQ j) hMpos d hE hd
  have hRc1 : Rc ≤ 1 := ((quarterRadius_le hR.le (j+1)).trans hRR0).trans hR01
  have hRc2 : Rc^2 ≤ 1 := by nlinarith only [hRc.le,hRc1]
  have hError : 1+C*Rc^2*B ≤ 1+C*B := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRc2 hC.le) hB
    nlinarith only [hh]
  have hTol : Real.sqrt (n : ℝ)*(A j*(ρ^m*(1+C*Rc^2*B))) ≤ δ := by
    calc
      _ ≤ Real.sqrt (n : ℝ)*(B0*(ρ^m*(1+C*B))) := by
        gcongr <;> first | exact hAmpB j | exact hError
      _ = ρ^m*Budget := by dsimp only [Budget]; ring
      _ ≤ δ := (hm m le_rfl).le
  have hDeep : ball z (quarterRadius R (N+m+1)) ⊆ ball z ((1/4 : ℝ)^m*Rc) :=
    quarterBall_subset_geometric_window z hR.le (j+1) m (N+m+1) (by omega)
  refine ⟨c,?_⟩
  filter_upwards [hc.filter_mono (ae_mono (domainMeasure_le hDeep))] with x hx
  exact hx.trans hTol


end WeightedCalderon.CriticalRegularity
