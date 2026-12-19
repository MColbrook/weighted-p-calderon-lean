module
public import ActualUniformSobolevNonlinearity
public import ActualPhysicalSobolevFluxWeak
public import ActualSharpScaledClassicalRepresentatives
/-! One selection of the actual coefficient graph and scalar power
reaction supplies BOTH the sharp physical norm estimate and the
literal original nonlinear flux law. The genuine C2 representative
and its sharp value/first-derivative bounds are constructed.
Codex AI; actual coefficient/flux parents reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open WeightedCalderon.CompactTest WeightedCalderon.Semiclassical
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_uniform_physical_nonlinearity_with_flux
    {n : ℕ} {Ω : TopologicalSpace.Opens (Space (n+2))}
    (p : ℝ) (hp : 1<p)
    (ell theta : Space (n+2)×ℝ→ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ→Space (n+2)×ℝ→ℝ) (hv : ∀ j,ContDiff ℝ ∞ (v j))
    (hvp : ∀ j,IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c chi : Space (n+2)→ℝ) (hc : ContDiff ℝ ∞ c)
    (hchi : ContDiff ℝ ∞ chi) (hchic : HasCompactSupport chi)
    (K : Set (Space (n+2))) (hK : IsCompact K)
    (hΩK : (Ω : Set (Space (n+2))) ⊆ K) (hOne : ∀ y ∈ Ω,chi y=1) :
    ∃ epsilon : ℝ,0<epsilon ∧ epsilon<C.radius ∧ epsilon ≤ 1 ∧
      ∀ k : ℕ,∀ hk : ((n+2:ℕ):ℝ)<2*((k+1:ℕ):ℝ),
      3+(n+2)/2 ≤ k+2 →
      ∃ f : ℝ→ℝ,∃ hf : ContDiff ℝ ∞ f,∃ hf0 : f 0=0,
      ∃ L delta CF : ℝ,0 ≤ L ∧ 0<delta ∧ delta ≤ 1 ∧ 0<CF ∧
        ∀ h : ℝ,∀ hh : 0<h,h ≤ epsilon → ∀ hs : |h|<C.radius,
          ∃ B : FluxCoefficientGraphs (n+2) k,
            ActualCoefficientRows p hp ell theta C v M c chi h hh hs B ∧
            let N := fullSobolevNonlinearity hk p 0 f hf hf0 B.J B.q B.g B.a B.w B.b
            actualUnrescaledSobolevMap h hh N 0=0 ∧
            (∀ U V : WholeHk (n+2) (k+2),
              h^(-((n+2:ℕ):ℝ)/2)*(scaledHilbertNorm h U+scaledHilbertNorm h V) ≤ delta →
              scaledHilbertNorm h
                (actualUnrescaledSobolevMap h hh N U-actualUnrescaledSobolevMap h hh N V) ≤
                L*h^(-((n+2:ℕ):ℝ)/2)*(scaledHilbertNorm h U+scaledHilbertNorm h V)*
                  scaledHilbertNorm h (U-V)) ∧
            ∀ U : WholeHk (n+2) (k+2),
              h^(-((n+2:ℕ):ℝ)/2)*scaledHilbertNorm h U ≤ delta →
              ∃ u : Space (n+2)→ℝ,ContDiff ℝ 2 u ∧
                u=ᵐ[volume] baseRepresentative U ∧
                (∀ y,|u y| ≤ CF*h^(-((n+2:ℕ):ℝ)/2)*scaledHilbertNorm h U ∧
                  ∀ i : Fin (n+2),h*|PDE.partialDeriv i u y| ≤
                    CF*h^(-((n+2:ℕ):ℝ)/2)*scaledHilbertNorm h U) ∧
                ∀ phi : SmoothTest Ω,
                  let q : Space (n+2)→ℝ := fun y => kappa p*Real.exp
                    (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y))
                  let flux := actualNonlinearRemainderFluxField p hp ell theta C v M c
                    h hh.ne' hs u
                  Integrable (normalizedVectorFluxTestIntegrand p h 0 q flux phi) volume ∧
                    Integrable (fun y =>
                      baseRepresentative (actualUnrescaledSobolevMap h hh N U) y*phi y) volume ∧
                    (∫ y,normalizedVectorFluxTestIntegrand p h 0 q flux phi y)=
                      ∫ y,baseRepresentative (actualUnrescaledSobolevMap h hh N U) y*phi y := by
  obtain ⟨eN,heN,heNR,heN1,hNFamily⟩ :=
    exists_actual_uniform_fullNonlinearity p hp ell theta C v hv hvp M c chi hc hchi hchic
  obtain ⟨eW,heW,_heWR,_heW1,hWeak⟩ :=
    exists_actual_physicalSobolevRemainder_weak_pairing p hp ell theta C v hv hvp M
      c chi hc K hK hΩK hOne
  refine ⟨min eN eW,lt_min heN heW,(min_le_left _ _).trans_lt heNR,
    (min_le_left _ _).trans heN1,?_⟩
  intro k hk hm
  obtain ⟨f,hf,hf0,deltaPower,L,delta,_hdp,hL,hd,hd1,hReaction,hFamily⟩ := hNFamily k hk
  obtain ⟨CF,hCF,hReader⟩ :=
    exists_actual_uniform_sharp_scaled_C2_representatives
      (n:=n+2) (k:=k+1) hk (by simpa only [Nat.add_assoc] using hm)
  refine ⟨f,hf,hf0,L,delta,CF,hL,hd,hd1,hCF,?_⟩
  intro h hh hhe hs
  obtain ⟨B,hB,hN0,hPower,hLip⟩ := hFamily h hh (hhe.trans (min_le_left _ _)) hs
  refine ⟨B,hB,?_⟩
  dsimp only
  refine ⟨actual_unrescaled_sobolev_map_zero h hh _ hN0,?_,?_⟩
  · intro U V hSmall
    exact actual_unrescaled_sobolev_map_quadratic_difference h hh _ L delta hL
      hLip U V hSmall
  · intro U hSmall
    obtain ⟨u,hu,hRep,hBound⟩ := hReader U
    refine ⟨u,hu,hRep,hBound h hh,?_⟩
    have hDU : ‖dilationWkpCLM (by norm_num) h hh.ne' U‖ ≤ delta := by
      rw [norm_dilation_eq_scaledHilbertNorm hh,dilationL2Factor_eq hh]
      exact hSmall
    have hActualPower := hReaction _ (hPower _ hDU)
    intro phi
    exact hWeak k hk h hh (hhe.trans (min_le_right _ _)) hs B hB f hf hf0 U
      hActualPower u (hu.of_le (by norm_num)) hRep phi

end WeightedCalderon.Nonlinear
end
