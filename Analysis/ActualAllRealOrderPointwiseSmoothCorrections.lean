module
public import ActualAllRealOrderSmoothLiteralContractions
/-! Opaque pointwise reading of the SAME source-only retained-T state.
All norm-model operators and the joint T/r witness remain in the
strong parent. This scalar-only ABI avoids re-normalizing their
Sobolev instances when transporting the ordinary statement.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
open Set MeasureTheory
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_all_real_order_pointwise_smooth_corrections
    {n k : ℕ} (U D : SmoothBoundedDomain (n+2))
    (hDU : closure (D.carrier : Set (Space (n+2))) ⊆ (U.carrier : Set (Space (n+2))))
    (p : ℝ) (hp : 1<p) (c : Space (n+2)→ℝ) (hc : ContDiff ℝ ∞ c)
    (hk : ((n+2:ℕ):ℝ)<2*((k+1:ℕ):ℝ)) (hm : 3+(n+2)/2 ≤ k+2)
    (M : ℝ) (hM : 1+((n+2:ℕ):ℝ)/2 < M) :
    ∃ J : ℕ,M ≤ (J:ℝ) ∧
    ∃ d : SmoothProfileCoefficients (Fin (n+2)) (profilePeriod p),
      let ell := finiteAmplitudeFamily d.ell J
      let theta := finiteAmplitudeFamily d.theta J
      ∃ (C : SlowCoordinateControl 0 1 ell theta) (Csharp epsilon : ℝ),
        0<Csharp ∧ 0<epsilon ∧ epsilon ≤ 1 ∧ epsilon<C.radius ∧
        (∀ tau : ℝ,0<tau → ∃ delta : ℝ,0<delta ∧ delta ≤ epsilon ∧
          ∀ h : ℝ,0<h → h ≤ delta → Csharp*h^(M-((n+2:ℕ):ℝ)/2) ≤ tau) ∧
        ∀ h : ℝ,∀ hh : 0<h,h ≤ epsilon →
        ∃ hs : |h|<C.radius,∃ r : Space (n+2)→ℝ,ContDiff ℝ 2 r ∧
          let a := fun y => actualRelativeAmplitude n p hp ell theta C d.corrector J
            h hh.ne' hs y+r y
          let w := actualComposedRelativeWave p hp ell theta h a
          let V := homeomorphPreimageTestDomain
            (correctedFlattenHomeomorph n p hp ell theta C h hh.ne' hs) D.carrier
          (∀ phi : SmoothTest V,
            (∫ x,⟪actualOriginalRelativeFlux p hp ell theta c h a x,
              gradient (phi : Space (n+2)→ℝ) x⟫_ℝ)=0) ∧
          (∀ y∈closure (D.carrier : Set (Space (n+2))),
            ‖relativeGradient 0 h r y‖ ≤ Csharp*h^(M-((n+2:ℕ):ℝ)/2)) ∧
          (∀ y∈closure (D.carrier : Set (Space (n+2))),
            ‖(fderiv ℝ (correctedFlatten n p hp h ell theta)
              (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)).adjoint
                (relativeGradient 0 h r y)‖ ≤ Csharp*h^(M-((n+2:ℕ):ℝ)/2)) ∧
          (∀ y∈closure (D.carrier : Set (Space (n+2))),waveAmplitude h 0 y/8 <
            ‖gradient w (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)‖) ∧
          ContDiffOn ℝ ∞ w (V : Set (Space (n+2))) ∧
          (∀ x∈V,0<‖gradient w x‖) ∧
          ∀ x∈V,(∑ i : Fin (n+2),PDE.partialDeriv i
            (fun y => Real.exp (c y)*‖gradient w y‖^(p-2)*gradient w y i) x)=0 := by
  obtain ⟨J,hJ,d,C,W,Kc,C0,R,_hKc,_hC0,_hWR,_hData,
    chi,_hChi,HF,_hHF,f,hf,hf0,L,delta,CE,_hL,_hd,_hCE,
    EU,_hEU,_hEUBound,eta0,E,Mp,S,Cm,Cr,
    _hCm,_hCr,_hSupp,_hOne,_hE,_hMRead,_hSRead,
    C2,C3,Ccorr,Csharp,epsilon,_hC2,_hC3,_hCcorr,hCsharp,
    he,he1,_heW,heR,hDecay,hAll⟩ :=
    exists_actual_all_real_order_smooth_literal_contractions U D hDU p hp c hc hk hm M hM
  refine ⟨J,hJ,d,C,Csharp,epsilon,hCsharp,he,he1,heR,?_,?_⟩
  · intro tau htau
    obtain ⟨delta,hd,hde,hSmall⟩ := hDecay tau htau
    exact ⟨delta,hd,hde,fun h hh hhd => (hSmall h hh hhd).1⟩
  · intro h hh hhe
    letI : Fact (0<h) := ⟨hh⟩
    obtain ⟨hs,B,_hB,_hOpE,_hOpM,_hOpS,_hN0,_hLip,Q,_hQ,_hQRead,
      F,_hFRead,_hFNorm,_hZero,_hCoef,_hBallLip,_hInvar,
      z,_hz,_hFix,_hState,r,hr,_hRep,_hNorm,_hWeak,hOrig,
      hRaw,hJac,hFloor,hSmooth,hPositive,hClassical⟩ := hAll h hh hhe
    exact ⟨hs,r,hr,hOrig,hRaw,hJac,hFloor,hSmooth,hPositive,hClassical⟩

end WeightedCalderon.Nonlinear
end
