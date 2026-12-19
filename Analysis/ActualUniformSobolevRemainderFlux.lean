module
public import ActualSobolevCoefficientBundle
public import ActualUniformVectorSobolevRemainder
/-! Genuine D139 vector remainder before divergence. Actual rows and power
reaction are constructed before h. Codex AI; accepted coefficient factory reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_uniform_sobolevRemainderFlux
    {n : ℕ} (p : ℝ) (hp : 1<p)
    (ell theta : Space (n+2)×ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n+2)×ℝ → ℝ) (hv : ∀ j,ContDiff ℝ ∞ (v j))
    (hvp : ∀ j,IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c chi : Space (n+2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (hchi : ContDiff ℝ ∞ chi) (hchic : HasCompactSupport chi) :
    ∃ epsilon : ℝ,0<epsilon ∧ epsilon<C.radius ∧ epsilon≤1 ∧
      ∀ k : ℕ,∀ hk : ((n+2:ℕ):ℝ)<2*((k+1:ℕ):ℝ),
      ∃ f : ℝ → ℝ,∃ hf : ContDiff ℝ ∞ f,∃ hf0 : f 0=0,
      ∃ deltaPower L delta : ℝ,0<deltaPower ∧0≤L ∧0<delta ∧delta≤1 ∧
        (∀ W : WholeHk (n+2) (k+1),‖W‖≤deltaPower  → 
          baseRepresentative (scalarSobolevReaction hk f hf hf0 W)=ᵐ[volume]
            (fun x => (1+baseRepresentative W x)^((p-2)/2)-1)) ∧
        ∀ h : ℝ,∀ hh : 0<h,h≤epsilon  → ∀ hs : |h|<C.radius,
          ∃ B : FluxCoefficientGraphs (n+2) k,
            ActualCoefficientRows p hp ell theta C v M c chi h hh hs B ∧
            sobolevRemainderFlux hk p 0 f hf hf0 B 0=0 ∧
            (∀ U : WholeHk (n+2) (k+2),‖U‖≤delta  → 
              ‖sobolevSquareIncrement hk B.q B.g (transformedJetCLM 0 B.J U)‖
                ≤deltaPower) ∧
            ∀ rho : ℝ,0≤rho  → rho≤delta  → 
              ∀ U V : WholeHk (n+2) (k+2),‖U‖≤rho  → ‖V‖≤rho  → 
                ‖sobolevRemainderFlux hk p 0 f hf hf0 B U-
                  sobolevRemainderFlux hk p 0 f hf hf0 B V‖≤L*rho*‖U-V‖ := by
  obtain ⟨e,he,heR,he1,hgraphs⟩ :=
    exists_actual_uniform_coefficient_graphs p hp ell theta C v hv hvp M c chi
      hc hchi hchic
  refine ⟨e,he,heR,he1,fun k hk => ?_⟩
  obtain ⟨D,hD,hB⟩ := hgraphs k
  obtain ⟨f,hf,hf0,dp,L,delta,hdp,hL,hd,hd1,hAgree,hEstimate⟩ :=
    exists_uniform_sobolevRemainderFlux_estimate hk p D hD
  refine ⟨f,hf,hf0,dp,L,delta,hdp,hL,hd,hd1,hAgree,?_⟩
  intro h hh hhe hs
  obtain ⟨B,hrows,hbounds⟩ := hB h hh hhe hs
  obtain ⟨hSmall,hLip⟩ := hEstimate 0 B hbounds
  exact ⟨B,hrows,actual_sobolevRemainderFlux_zero hk p 0 f hf hf0 B,hSmall,hLip⟩

end WeightedCalderon.Nonlinear
end
