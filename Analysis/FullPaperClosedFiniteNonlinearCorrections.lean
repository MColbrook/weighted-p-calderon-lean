module
public import FullPaperClosedCorrectionSourceBridge
public import ActualAllRealOrderPointwiseSmoothCorrections
/-! Source-only ordinary finite correction: exact formulas, SAME
scalar/gradient, entire closed transformed room, and original weak
and classical equations. The full native theorem additionally
retains the joint literal T_h and all of its selected operators.
Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory WeightedCalderon
open scoped ContDiff ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem closed_finite_nonlinear_corrections : ClosedFiniteNonlinearCorrections := by
  intro n k U D hDU p hp c hc hk hm M hM
  obtain ⟨J,hJ,d,C,Csharp,epsilon,hCsharp,he,he1,_heR,hDecay,hAll⟩ :=
    Nonlinear.exists_actual_all_real_order_pointwise_smooth_corrections
      (toSourceDomain U) (toSourceDomain D) hDU p hp c hc hk hm M hM
  let ell := Profile.finiteAmplitudeFamily d.ell J
  let theta := Profile.finiteAmplitudeFamily d.theta J
  refine ⟨J,hJ,ofNativeProfileCoefficients d,Csharp,epsilon,hCsharp,he,he1,?_,?_⟩
  · intro tau htau
    obtain ⟨delta,hd,hde,hSmall⟩ := hDecay tau htau
    exact ⟨delta,hd,hde,fun h hh hhd => hSmall h hh hhd⟩
  · dsimp only
    intro h hh hhe
    obtain ⟨hs,r,hr,hOrig,hRaw,hJac,hFloor,hSmooth,hPositive,hClassical⟩ := hAll h hh hhe
    let Phi := Profile.correctedFlattenHomeomorph n p hp ell theta C h hh.ne' hs
    let u := correctedFiniteWave p h ell theta
      (profileFamilyAt (finiteProfileFamily p d.corrector J) h) r
    let w := Profile.actualComposedRelativeWave p hp ell theta h
      (fun y => Profile.actualRelativeAmplitude n p hp ell theta C d.corrector J
        h hh.ne' hs y+r y)
    let V := Profile.homeomorphPreimageTestDomain Phi D.carrier
    have hPhi : (Phi : Space (n+2)→Space (n+2))=
        Profile.correctedFlatten n p hp h ell theta := by
      funext x
      exact Profile.correctedFlattenHomeomorph_apply n p hp ell theta C h hh.ne' hs x
    have hu : u=w :=
      correctedFiniteWave_eq_native p hp h hh.ne' ell theta C d.corrector J hs r
    refine ⟨Phi,?_,?_,?_,r,hr,?_,?_,?_,?_,?_,?_⟩
    · intro x
      exact congrFun (correctedProfileCoordinates_eq_native p hp h hh.ne' ell theta).symm x
    · exact Profile.correctedFlatten_contDiff n p hp h ell theta C.ell_smooth C.theta_smooth
    · exact Profile.correctedFlattenInverse_contDiff n p hp ell theta C h hh.ne' hs
    · change ContDiffOn ℝ ∞ u (V : Set (Space (n+2)))
      rw [hu]
      exact hSmooth
    · change ∀ x∈V,0<‖_root_.gradient u x‖
      rw [hu]
      exact hPositive
    · change ∀ x∈V,(∑ i : Fin (n+2),coordinatePartial i
        (fun y => Real.exp (c y)*‖_root_.gradient u y‖^(p-2)*_root_.gradient u y i) x)=0
      simpa only [hu,w,V,Phi,ell,theta,toSourceDomain,coordinatePartial,PDE.partialDeriv] using hClassical
    · change ∀ phi : SmoothTest V,(∫ x,⟪
        (Real.exp (c x)*‖_root_.gradient u x‖^(p-2)) • _root_.gradient u x,
          _root_.gradient (phi : Space (n+2)→ℝ) x⟫_ℝ)=0
      simpa only [hu,Profile.actualOriginalRelativeFlux,WeightedCalderon.flux] using! hOrig
    · intro y hy
      constructor
      · simpa only [relativeCorrectionGradient_eq_native] using hRaw y hy
      · simpa only [relativeCorrectionGradient_eq_native,hPhi,Phi,ell,theta,Profile.correctedFlattenInverse] using hJac y hy
    · intro y hy
      change (Real.exp (y 0/h)/h)/8<‖_root_.gradient u (Phi.symm y)‖
      simpa only [hu,w,Phi,ell,theta,Profile.correctedFlattenInverse,Profile.waveAmplitude,Profile.waveCoordinate_apply] using hFloor y hy

end PalomarPaper
end
