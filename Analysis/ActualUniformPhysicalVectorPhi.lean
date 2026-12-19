module
public import ActualUniformSobolevRemainderFlux
public import ActualPhysicalSobolevRemainderFluxReading
public import ActualVectorSobolevInverseDilation
public import ActualSharpScaledClassicalRepresentatives
/-! Actual D139 vector Phi estimate with ONE sharp dilation factor and literal
original-flux AE readings. Each rough scalar has a genuine constructed C2 reading.
Codex AI; existing rough composition/coefficient/dilation/representative proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open WeightedCalderon.Semiclassical
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_uniform_physical_vector_Phi_estimate
    {n : ℕ} {Ω : TopologicalSpace.Opens (Space (n+2))}
    (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n+2)×ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n+2)×ℝ → ℝ) (hv : ∀ j,ContDiff ℝ ∞ (v j))
    (hvp : ∀ j,IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c chi : Space (n+2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (hchi : ContDiff ℝ ∞ chi) (hchic : HasCompactSupport chi)
    (K : Set (Space (n+2))) (hK : IsCompact K)
    (hΩK : (Ω : Set (Space (n+2))) ⊆ K) (hOne : ∀ y ∈ Ω,chi y=1) :
    ∃ epsilon : ℝ,0 < epsilon ∧ epsilon < C.radius ∧ epsilon ≤ 1 ∧
      ∀ k : ℕ,∀ hk : ((n+2 : ℕ) : ℝ) < 2*((k+1 : ℕ) : ℝ),
      3+(n+2)/2 ≤ k+2 →
      ∃ f : ℝ → ℝ,∃ hf : ContDiff ℝ ∞ f,∃ hf0 : f 0=0,
      ∃ L delta : ℝ,0 ≤ L ∧ 0 < delta ∧ delta ≤ 1 ∧
        ∀ h : ℝ,∀ hh : 0 < h,h ≤ epsilon → ∀ hs : |h| < C.radius,
          ∃ B : FluxCoefficientGraphs (n+2) k,
            ActualCoefficientRows p hp ell theta C v M c chi h hh hs B ∧
            let Phi := fun (U : WholeHk (n+2) (k+2)) (i : Fin (n+2)) =>
              actualUnrescaledSobolevMap h hh
                (fun A => sobolevRemainderFlux hk p 0 f hf hf0 B A i) U
            (∀ i,Phi 0 i=0) ∧
            (∀ U V : WholeHk (n+2) (k+2),
              h^(-((n+2 : ℕ) : ℝ)/2)*
                (scaledHilbertNorm h U+scaledHilbertNorm h V) ≤ delta →
              Real.sqrt (∑ i : Fin (n+2),(scaledHilbertNorm h (Phi U i-Phi V i))^2)
                ≤ L*h^(-((n+2 : ℕ) : ℝ)/2)*
                  (scaledHilbertNorm h U+scaledHilbertNorm h V)*
                    scaledHilbertNorm h (U-V)) ∧
            (∀ U : WholeHk (n+2) (k+2),
              ∃ u : Space (n+2) → ℝ,ContDiff ℝ 2 u ∧
                u=ᵐ[volume] baseRepresentative U) ∧
            ∀ U : WholeHk (n+2) (k+2),
              h^(-((n+2 : ℕ) : ℝ)/2)*scaledHilbertNorm h U ≤ delta →
              ∀ u : Space (n+2) → ℝ,ContDiff ℝ 1 u →
              u=ᵐ[volume] baseRepresentative U → ∀ i : Fin (n+2),
                baseRepresentative (Phi U i)
                  =ᵐ[volume.restrict (Ω : Set (Space (n+2)))]
                fun y => actualNonlinearRemainderFluxField p hp ell theta C v M c
                  h hh.ne' hs u y i := by
  obtain ⟨eN,heN,heNR,heN1,hFamily⟩ :=
    exists_actual_uniform_sobolevRemainderFlux p hp ell theta C v hv hvp M c chi
      hc hchi hchic
  obtain ⟨eR,heR,_heRR,_heR1,hRead⟩ :=
    exists_actual_physical_sobolevRemainderFlux_readout p hp ell theta C v hv hvp
      M c chi K hK hΩK hOne
  refine ⟨min eN eR,lt_min heN heR,(min_le_left _ _).trans_lt heNR,
    (min_le_left _ _).trans heN1,?_⟩
  intro k hk hm
  obtain ⟨f,hf,hf0,dp,L,delta,_hdp,hL,hd,hd1,hReaction,hB⟩ := hFamily k hk
  obtain ⟨CF,hCF,hReader⟩ :=
    exists_actual_uniform_sharp_scaled_C2_representatives
      (n:=n+2) (k:=k+1) hk (by simpa only [Nat.add_assoc] using hm)
  refine ⟨f,hf,hf0,(((n+2 : ℕ) : ℝ)+1)*L,delta,
    mul_nonneg (by positivity) hL,hd,hd1,?_⟩
  intro h hh hhe hs
  obtain ⟨B,hrows,hZero,hPower,hLip⟩ :=
    hB h hh (hhe.trans (min_le_left _ _)) hs
  refine ⟨B,hrows,?_⟩
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    exact actual_unrescaled_sobolev_map_zero h hh _
      (congrFun hZero i)
  · intro U V hSmall
    exact actual_unrescaled_vector_sobolev_quadratic_difference h hh
      (sobolevRemainderFlux hk p 0 f hf hf0 B) L delta hL hLip U V hSmall
  · intro U
    obtain ⟨u,hu,hRep,_hBound⟩ := hReader U
    exact ⟨u,hu,hRep⟩
  · intro U hSmall u hu hRep i
    have hDU : ‖dilationWkpCLM (by norm_num) h hh.ne' U‖ ≤ delta := by
      rw [norm_dilation_eq_scaledHilbertNorm hh,dilationL2Factor_eq hh]
      exact hSmall
    exact hRead k hk h hh (hhe.trans (min_le_right _ _)) hs B hrows f hf hf0 U
      (hReaction _ (hPower _ hDU)) u hu hRep i

end WeightedCalderon.Nonlinear
end
