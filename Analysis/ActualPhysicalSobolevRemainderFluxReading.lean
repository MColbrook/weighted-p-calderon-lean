module
public import ActualSobolevFluxWeak
public import ActualPhysicalScaledSobolevNonlinearity
public import WholeSobolevScaling
/-! D139 literal pre-divergence flux readout after physical inverse dilation.
The SAME rows/power reaction/state are retained; background nonvanishing is
derived from the actual periodic family. Codex AI; checked flux parents reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open WeightedCalderon.CompactTest WeightedCalderon.Semiclassical
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_physical_sobolevRemainderFlux_readout
    {n : ℕ} {Ω : TopologicalSpace.Opens (Space (n+2))}
    (p : ℝ) (hp : 1<p)
    (ell theta : Space (n+2)×ℝ→ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ→Space (n+2)×ℝ→ℝ) (hv : ∀j,ContDiff ℝ ∞ (v j))
    (hvp : ∀j,IsFastPeriodic (profilePeriod p) (v j))
    (M : ℕ) (c chi : Space (n+2)→ℝ)
    (K : Set (Space (n+2))) (hK : IsCompact K)
    (hΩK : (Ω : Set (Space (n+2)))⊆K) (hOne : ∀y∈Ω,chi y=1) :
    ∃epsilon : ℝ,0<epsilon ∧epsilon<C.radius ∧epsilon≤1 ∧
      ∀k : ℕ,∀hk : ((n+2:ℕ):ℝ)<2*((k+1:ℕ):ℝ),
      ∀h : ℝ,∀hh : 0<h,h≤epsilon →∀hs : |h|<C.radius,
      ∀B : FluxCoefficientGraphs (n+2) k,
      ActualCoefficientRows p hp ell theta C v M c chi h hh hs B →
      ∀f : ℝ→ℝ,∀hf : ContDiff ℝ ∞ f,∀hf0 : f 0=0,
      ∀U : WholeHk (n+2) (k+2),
      let Ures := dilationWkpCLM (by norm_num) h hh.ne' U
      baseRepresentative (scalarSobolevReaction hk f hf hf0
        (sobolevSquareIncrement hk B.q B.g (transformedJetCLM 0 B.J Ures)))
        =ᵐ[volume] (fun Y =>
          (1+baseRepresentative (sobolevSquareIncrement hk B.q B.g
            (transformedJetCLM 0 B.J Ures)) Y)^((p-2)/2)-1) →
      ∀u : Space (n+2)→ℝ,ContDiff ℝ 1 u →u=ᵐ[volume] baseRepresentative U →
      ∀i : Fin (n+2),
        baseRepresentative (actualUnrescaledSobolevMap h hh
          (fun A => sobolevRemainderFlux hk p 0 f hf hf0 B A i) U)
          =ᵐ[volume.restrict (Ω : Set (Space (n+2)))]
        (fun y => actualNonlinearRemainderFluxField p hp ell theta C v M c
          h hh.ne' hs u y i) := by
  obtain ⟨G,e,hG,hGp,he,heR,he1,hzero,hlower,hvalue⟩ :=
    exists_actual_backgroundGradient_family p hp ell theta C v hv hvp M K hK
  refine ⟨e,he,heR,he1,?_⟩
  intro k hk h hh hhe hs B hrows f hf hf0 U
  dsimp only
  intro hPower u hu hRep
  let Ures := dilationWkpCLM (by norm_num) h hh.ne' U
  let ures : Space (n+2)→ℝ := fun Y => u (h •Y)
  have hures : ContDiff ℝ 1 ures :=
    hu.comp ((contDiff_const : ContDiff ℝ 1 (fun _ : Space (n+2) => h)).smul
      contDiff_id)
  have huresRep : ures=ᵐ[volume] baseRepresentative Ures :=
    (dilation_base_of_ae hh U u hRep.symm).symm
  have hAmp : amplitudeRescale h ures=u := by
    funext y
    dsimp only [amplitudeRescale,ures]
    rw [smul_smul,mul_inv_cancel₀ hh.ne',one_smul]
  have hFlux := actualSobolevRemainderFlux_ae p hp ell theta C v hv M c chi
    hk h hh hs B hrows Ures f hf hf0 hPower ures hures huresRep
  rw [hAmp] at hFlux
  have hF : ∀ᵐY ∂volume,(h •Y)∈Ω →∀i : Fin (n+2),
      baseRepresentative (sobolevRemainderFlux hk p 0 f hf hf0 B Ures i) Y=
        actualNonlinearRemainderFluxField p hp ell theta C v M c
          h hh.ne' hs u (h •Y) i := by
    filter_upwards [hFlux] with Y hY
    intro hYΩ
    have hbnd := hlower h (by rwa [abs_of_pos hh]) (h •Y) (hΩK hYΩ) ((h •Y) 1/h)
    rw [hvalue h hh hhe hs (h •Y) (hΩK hYΩ)] at hbnd
    exact hY (hOne _ hYΩ)
      (norm_ne_zero_iff.mp (ne_of_gt (lt_trans (by norm_num) hbnd)))
  have hPull := (Measure.quasiMeasurePreserving_smul volume
    (inv_ne_zero hh.ne')).ae hF
  intro i
  have hBase := dilation_base_of_ae (inv_pos.mpr hh)
    (sobolevRemainderFlux hk p 0 f hf hf0 B Ures i)
    (baseRepresentative (sobolevRemainderFlux hk p 0 f hf hf0 B Ures i))
    Filter.EventuallyEq.rfl
  filter_upwards [ae_restrict_of_ae hPull,ae_restrict_of_ae hBase,
    ae_restrict_mem Ω.isOpen.measurableSet] with y hP hB hy
  have hInv : h •(h⁻¹ •y)=y := by
    rw [smul_smul,mul_inv_cancel₀ hh.ne',one_smul]
  have hy' : h •(h⁻¹ •y)∈Ω := by rw [hInv]; exact hy
  have hPi := hP hy' i
  change baseRepresentative
    (dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne')
      (sobolevRemainderFlux hk p 0 f hf hf0 B Ures i)) y=_
  exact hB.trans (by simpa only [hInv] using hPi)

end WeightedCalderon.Nonlinear
end
