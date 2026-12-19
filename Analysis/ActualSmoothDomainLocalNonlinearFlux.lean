module
public import ActualUniformPhysicalSobolevFlux
public import ActualCommonHigherSobolevExtension
public import ActualLocalScaledSobolevOperators
/-! The local nonlinear operator is constructed on a genuine smooth
bounded physical room. One common all-order extension supplies the
actual native local map. Its sharp norm and its ORIGINAL flux law
refer to the SAME coefficient graph, power reaction, and state.
No extension, weak-flux, or regularity certificate is supplied.
Codex AI; common native extension by Native. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open WeightedCalderon.CompactTest WeightedCalderon.Semiclassical
open WeightedCalderon.Friedrichs
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_smooth_domain_local_nonlinearity_with_flux
    {n : ℕ} (D : SmoothBoundedDomain (n+2))
    (p : ℝ) (hp : 1<p)
    (ell theta : Space (n+2)×ℝ→ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ→Space (n+2)×ℝ→ℝ) (hv : ∀ j,ContDiff ℝ ∞ (v j))
    (hvp : ∀ j,IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c : Space (n+2)→ℝ) (hc : ContDiff ℝ ∞ c) :
    ∃ chi : NativeTest (n+2),(∀ y∈D.carrier,chi.toFun y=1) ∧
    ∃ epsilon : ℝ,0<epsilon ∧ epsilon<C.radius ∧ epsilon ≤ 1 ∧
      ∀ k : ℕ,∀ hk : ((n+2:ℕ):ℝ)<2*((k+1:ℕ):ℝ),
      3+(n+2)/2 ≤ k+2 →
      ∃ f : ℝ→ℝ,∃ hf : ContDiff ℝ ∞ f,∃ hf0 : f 0=0,
      ∃ L delta CF CE : ℝ,0 ≤ L ∧ 0<delta ∧ delta ≤ 1 ∧ 0<CF ∧ 0<CE ∧
      ∃ E : WkpSpaceOn (n+2) (k+2) 2 D.carrier →L[ℝ] WholeHk (n+2) (k+2),
        (∀ W,restrictCLM D.carrier.isOpen.measurableSet (subset_univ _) (E W)=W) ∧
        (∀ h : ℝ,0 ≤ h → h ≤ 1 → ∀ W,
          scaledHilbertNorm h (E W) ≤ CE*localScaledHilbertNorm h W) ∧
        ∀ h : ℝ,∀ hh : 0<h,h ≤ epsilon → ∀ hs : |h|<C.radius,
          ∃ B : FluxCoefficientGraphs (n+2) k,
            ActualCoefficientRows p hp ell theta C v M c chi.toFun h hh hs B ∧
            let Np := actualUnrescaledSobolevMap h hh
              (fullSobolevNonlinearity hk p 0 f hf hf0 B.J B.q B.g B.a B.w B.b)
            let N := actualLocalExtendedNonlinearity
              (D.carrier : Set (Space (n+2))) D.carrier.isOpen E Np
            N 0=0 ∧
            (∀ U V : WkpSpaceOn (n+2) (k+2) 2 D.carrier,
              h^(-((n+2:ℕ):ℝ)/2)*
                (CE*(localScaledHilbertNorm h U+localScaledHilbertNorm h V)) ≤ delta →
              localScaledHilbertNorm h (N U-N V) ≤
                (L*CE^2)*h^(-((n+2:ℕ):ℝ)/2)*
                  (localScaledHilbertNorm h U+localScaledHilbertNorm h V)*
                    localScaledHilbertNorm h (U-V)) ∧
            ∀ W : WkpSpaceOn (n+2) (k+2) 2 D.carrier,
              h^(-((n+2:ℕ):ℝ)/2)*(CE*localScaledHilbertNorm h W) ≤ delta →
              ∃ u : Space (n+2)→ℝ,ContDiff ℝ 2 u ∧
                u=ᵐ[SobolevSpace.domainMeasure (n+2) D.carrier] baseRepresentative W ∧
                ∀ phi : SmoothTest D.carrier,
                  let q : Space (n+2)→ℝ := fun y => kappa p*Real.exp
                    (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y))
                  let flux := actualNonlinearRemainderFluxField p hp ell theta C v M c
                    h hh.ne' hs u
                  Integrable (normalizedVectorFluxTestIntegrand p h 0 q flux phi) volume ∧
                    Integrable (fun y => baseRepresentative (N W) y*phi y) volume ∧
                    (∫ y,normalizedVectorFluxTestIntegrand p h 0 q flux phi y)=
                      ∫ y,baseRepresentative (N W) y*phi y := by
  obtain ⟨chi,hSupp,hOne,_⟩ :=
    TestFunction.exists_eq_one_on_compact isOpen_univ D.bounded.isCompact_closure
      (subset_univ _)
  have hChi (y : Space (n+2)) (hy : y∈D.carrier) : chi.toFun y=1 :=
    hOne y (subset_closure hy)
  obtain ⟨epsilon,he,heR,he1,hFamily⟩ :=
    exists_actual_uniform_physical_nonlinearity_with_flux
      p hp ell theta C v hv hvp M c chi.toFun hc chi.contDiff chi.hasCompactSupport
      (closure (D.carrier : Set (Space (n+2)))) D.bounded.isCompact_closure
      subset_closure hChi
  refine ⟨chi,hChi,epsilon,he,heR,he1,?_⟩
  intro k hk hm
  obtain ⟨f,hf,hf0,L,delta,CF,hL,hd,hd1,hCF,hActual⟩ := hFamily k hk hm
  obtain ⟨T0,EE,_hBaseRestr,hBase,hRestr⟩ :=
    exists_actual_smooth_domain_common_Sobolev_extension D (k+2)
  obtain ⟨CE,hCE,hBound⟩ :=
    exists_actual_common_Sobolev_uniform_scaled_bound isOpen_univ T0 EE hBase
  let E := EE ⟨k+2,Nat.lt_succ_self _⟩
  have hER (W : WkpSpaceOn (n+2) (k+2) 2 D.carrier) :
      restrictCLM D.carrier.isOpen.measurableSet (subset_univ _) (E W)=W :=
    DFunLike.congr_fun (hRestr ⟨k+2,Nat.lt_succ_self _⟩) W
  refine ⟨f,hf,hf0,L,delta,CF,CE,hL,hd,hd1,hCF,hCE,E,hER,hBound,?_⟩
  intro h hh hhe hs
  obtain ⟨B,hB,hZero,hLip,hRead⟩ := hActual h hh hhe hs
  refine ⟨B,hB,?_⟩
  dsimp only
  let Np := actualUnrescaledSobolevMap h hh
    (fullSobolevNonlinearity hk p 0 f hf hf0 B.J B.q B.g B.a B.w B.b)
  let N := actualLocalExtendedNonlinearity
    (D.carrier : Set (Space (n+2))) D.carrier.isOpen E Np
  have hE (W : WkpSpaceOn (n+2) (k+2) 2 D.carrier) :
      scaledHilbertNorm h (E W) ≤ CE*localScaledHilbertNorm h W :=
    hBound h hh.le (hhe.trans he1) W
  refine ⟨?_,?_,?_⟩
  · simp only [actualLocalExtendedNonlinearity,map_zero,hZero,N,Np]
  · intro U V hSmall
    exact actual_local_scaled_nonlinear_difference_of_extension
      (D.carrier : Set (Space (n+2))) D.carrier.isOpen h hh E CE L delta hCE.le hL
      hE Np hLip U V hSmall
  · intro W hSmall
    have hEW : h^(-((n+2:ℕ):ℝ)/2)*scaledHilbertNorm h (E W) ≤ delta :=
      (mul_le_mul_of_nonneg_left (hE W) (Real.rpow_nonneg hh.le _)).trans hSmall
    obtain ⟨u,hu,hRep,_hSharp,hWeak⟩ := hRead (E W) hEW
    have hWAE : baseRepresentative W=ᵐ[SobolevSpace.domainMeasure (n+2) D.carrier]
        baseRepresentative (E W) := by
      have ha := restrictDerivLp_apply_ae (subset_univ (D.carrier : Set (Space (n+2))))
        (wkpBaseCoordinateCLM (E W))
      have heq := congrArg wkpBaseCoordinateCLM (hER W)
      change restrictDerivLp (subset_univ (D.carrier : Set (Space (n+2))))
        (wkpBaseCoordinateCLM (E W))=wkpBaseCoordinateCLM W at heq
      rw [heq] at ha
      exact ha
    have huEW : u =ᵐ[SobolevSpace.domainMeasure (n+2) D.carrier]
        baseRepresentative (E W) := ae_restrict_of_ae hRep
    have huW : u =ᵐ[SobolevSpace.domainMeasure (n+2) D.carrier] baseRepresentative W :=
      huEW.trans hWAE.symm
    refine ⟨u,hu,huW,?_⟩
    intro phi
    have hId := hWeak phi
    have hNAE : baseRepresentative (N W)=ᵐ[SobolevSpace.domainMeasure (n+2) D.carrier]
        baseRepresentative (Np (E W)) :=
      restrictDerivLp_apply_ae (subset_univ (D.carrier : Set (Space (n+2))))
        (wkpBaseCoordinateCLM (Np (E W)))
    have hImpl : ∀ᵐ y ∂volume,y∈D.carrier →
        baseRepresentative (N W) y=baseRepresentative (Np (E W)) y :=
      (ae_restrict_iff' D.carrier.isOpen.measurableSet).mp hNAE
    have hMul : (fun y => baseRepresentative (N W) y*phi y)=ᵐ[volume]
        (fun y => baseRepresentative (Np (E W)) y*phi y) := by
      filter_upwards [hImpl] with y hy
      by_cases hD : y∈D.carrier
      · rw [hy hD]
      · have hz : phi y=0 := image_eq_zero_of_notMem_tsupport
          (fun ht => hD (phi.tsupport_subset ht))
        simp only [hz,mul_zero]
    exact ⟨hId.1,hId.2.1.congr hMul.symm,hId.2.2.trans (integral_congr_ae hMul.symm)⟩

end WeightedCalderon.Nonlinear
end
