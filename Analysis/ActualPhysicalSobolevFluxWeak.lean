module
public import ActualSobolevFluxWeak
public import ActualInverseDilationCompactSourcePairing
public import WholeSobolevScaling
/-! The SAME actual coefficient graph and power reaction give the
literal physical nonlinear flux pairing after undoing y=hY.
The power hypothesis is retained here and discharged by the stronger
uniform constructor in the source-only composition.
Codex AI; actual flux and dilation parents reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open WeightedCalderon.CompactTest WeightedCalderon.Semiclassical
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_physicalSobolevRemainder_weak_pairing
    {n : ℕ} {Ω : TopologicalSpace.Opens (Space (n+2))}
    (p : ℝ) (hp : 1<p)
    (ell theta : Space (n+2)×ℝ→ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ→Space (n+2)×ℝ→ℝ) (hv : ∀ j,ContDiff ℝ ∞ (v j))
    (hvp : ∀ j,IsFastPeriodic (profilePeriod p) (v j))
    (M : ℕ) (c chi : Space (n+2)→ℝ) (hc : ContDiff ℝ ∞ c)
    (K : Set (Space (n+2))) (hK : IsCompact K)
    (hΩK : (Ω : Set (Space (n+2))) ⊆ K)
    (hchi : ∀ y ∈ Ω,chi y=1) :
    ∃ epsilon : ℝ,0<epsilon ∧ epsilon<C.radius ∧ epsilon ≤ 1 ∧
      ∀ k : ℕ,∀ hk : ((n+2:ℕ):ℝ)<2*((k+1:ℕ):ℝ),
      ∀ h : ℝ,∀ hh : 0<h,h ≤ epsilon → ∀ hs : |h|<C.radius,
      ∀ B : FluxCoefficientGraphs (n+2) k,
      ActualCoefficientRows p hp ell theta C v M c chi h hh hs B →
      ∀ f : ℝ→ℝ,∀ hf : ContDiff ℝ ∞ f,∀ hf0 : f 0=0,
      ∀ U : WholeHk (n+2) (k+2),
      let Ures := dilationWkpCLM (by norm_num) h hh.ne' U
      (baseRepresentative (scalarSobolevReaction hk f hf hf0
        (sobolevSquareIncrement hk B.q B.g (transformedJetCLM 0 B.J Ures))))=ᵐ[volume]
        (fun Y => (1+baseRepresentative
          (sobolevSquareIncrement hk B.q B.g (transformedJetCLM 0 B.J Ures)) Y)^
            ((p-2)/2)-1) →
      ∀ u : Space (n+2)→ℝ,ContDiff ℝ 1 u →
      u=ᵐ[volume] baseRepresentative U → ∀ phi : SmoothTest Ω,
        let q : Space (n+2)→ℝ := fun y => kappa p*Real.exp
          (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y))
        let flux := actualNonlinearRemainderFluxField p hp ell theta C v M c
          h hh.ne' hs u
        let N := fullSobolevNonlinearity hk p 0 f hf hf0 B.J B.q B.g B.a B.w B.b
        Integrable (normalizedVectorFluxTestIntegrand p h 0 q flux phi) volume ∧
          Integrable (fun y =>
            baseRepresentative (actualUnrescaledSobolevMap h hh N U) y*phi y) volume ∧
          (∫ y,normalizedVectorFluxTestIntegrand p h 0 q flux phi y)=
            ∫ y,baseRepresentative (actualUnrescaledSobolevMap h hh N U) y*phi y := by
  obtain ⟨epsilon,he,heR,he1,hWeak⟩ :=
    exists_actualSobolevRemainder_weak_pairing p hp ell theta C v hv hvp M
      c chi hc K hK hΩK hchi
  refine ⟨epsilon,he,heR,he1,?_⟩
  intro k hk h hh hhe hs B hB f hf hf0 U
  dsimp only
  intro hPower u hu hRep phi
  let Ures := dilationWkpCLM (by norm_num) h hh.ne' U
  let ures : Space (n+2)→ℝ := fun Y => u (h • Y)
  have hd : ContDiff ℝ 1 (fun Y : Space (n+2) => h • Y) :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : Space (n+2) => h)).smul contDiff_id
  have hures : ContDiff ℝ 1 ures := hu.comp hd
  have huresRep : ures=ᵐ[volume] baseRepresentative Ures :=
    (dilation_base_of_ae hh U u hRep.symm).symm
  have hAmp : amplitudeRescale h ures=u := by
    funext y
    dsimp only [amplitudeRescale,ures]
    rw [smul_smul,mul_inv_cancel₀ hh.ne',one_smul]
  have hp := hWeak k hk h hh hhe hs B hB f hf hf0 Ures
    hPower ures hures huresRep phi
  dsimp only at hp ⊢
  rw [hAmp] at hp
  let N := fullSobolevNonlinearity hk p 0 f hf hf0 B.J B.q B.g B.a B.w B.b
  have hPair := actual_inverse_dilation_compact_source_pairing h hh (N Ures) phi
  refine ⟨hp.1,hPair.1,?_⟩
  calc
    _ = h^(n+2)*functionPairing (baseRepresentative (N Ures))
        (fluxRescaledTest h hh.ne' phi) := hp.2
    _ = _ := hPair.2.2.symm

end WeightedCalderon.Nonlinear
end
