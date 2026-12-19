module
public import production_contract_full.ClosedCorrectionStatements
public import FullPaperFiniteApproximation
public import FullPaperWeakDNSourceBridge
public import ActualAllRealOrderSmoothLiteralContractions
/-! Exact formula bridges for the retained finite-wave correction.
No flattening, state or kernel certificate is supplied.
Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory WeightedCalderon
open scoped ContDiff ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem correctedProfileCoordinates_eq_native {n : ℕ}
    (p : ℝ) (hp : 1<p) (h : ℝ) (hh : h≠0)
    (ell theta : Space (n+2)×ℝ→ℝ) :
    correctedProfileCoordinates p h ell theta=
      Profile.correctedFlatten n p hp h ell theta := by
  funext x
  ext i
  change (if i=0 then x 0+h*ell (x,h)+h*Real.log (profileRadius p (x 1/h+theta (x,h)))
    else if i=1 then -h*inverseProfilePhase p (x 1/h+theta (x,h))/Real.sqrt (p-1)
    else x i)=Profile.correctedFlatten n p hp h ell theta x i
  have harg : (x 1+h*theta (x,h))/h=x 1/h+theta (x,h) := by
    field_simp [hh] <;> ring
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => ?_) j) i
  · rw [if_pos rfl,Profile.correctedFlatten,Profile.euclideanFlatten_first,
      Profile.correctedSlowMap_first h 0 1 (by simp) ell theta x,
      Profile.correctedSlowMap_second h 0 1 (by simp) ell theta x,harg]
    rw [profileRadius_eq_native p hp]
    rfl
  · rw [Fin.succ_zero_eq_one]
    rw [if_neg (by simp),if_pos rfl,Profile.correctedFlatten,
      Profile.euclideanFlatten_second,
      Profile.correctedSlowMap_second h 0 1 (by simp) ell theta x,harg]
    rw [inverseProfilePhase_eq_native p hp]
    simp only [Profile.flattenPhase,Profile.kappa]
    ring
  · have hi0 : (i.succ.succ : Fin (n+2))≠0 := Fin.succ_ne_zero i.succ
    have hi1 : (i.succ.succ : Fin (n+2))≠1 := Fin.succ_succ_ne_one i
    rw [if_neg hi0,if_neg hi1,Profile.correctedFlatten,Profile.euclideanFlatten_transverse,
      Profile.correctedSlowMap_transverse h 0 1 i.succ.succ hi0 hi1 ell theta x]

theorem relativeCorrectionGradient_eq_native {n : ℕ}
    (h : ℝ) (r : Space (n+2)→ℝ) :
    relativeCorrectionGradient h r=Profile.relativeGradient 0 h r := by
  funext y
  ext i
  simp [relativeCorrectionGradient,Profile.relativeGradient,EuclideanSpace.basisFun_apply]

theorem correctedFiniteWave_eq_native {n : ℕ}
    (p : ℝ) (hp : 1<p) (h : ℝ) (hh : h≠0)
    (ell theta : Space (n+2)×ℝ→ℝ) (C : Profile.SlowCoordinateControl 0 1 ell theta)
    (v : ℕ→Space (n+2)×ℝ→ℝ) (J : ℕ) (hs : |h|<C.radius) (r : Space (n+2)→ℝ) :
    correctedFiniteWave p h ell theta
      (profileFamilyAt (finiteProfileFamily p v J) h) r=
    Profile.actualComposedRelativeWave p hp ell theta h
      (fun y => Profile.actualRelativeAmplitude n p hp ell theta C v J h hh hs y+r y) := by
  funext x
  let y := Profile.correctedFlatten n p hp h ell theta x
  let app := Profile.actualRelativeAmplitude n p hp ell theta C v J h hh hs
  let A := Profile.approximationWave h 0 1
    (Profile.amplitudeFamilyAt ell h) (Profile.amplitudeFamilyAt theta h)
    (Profile.profileFamilyAt (Profile.finiteProfileFamily p hp v J) h) x
  have hi : Profile.correctedFlattenInverse n p hp ell theta C h hh hs y=x :=
    Profile.correctedFlatten_left_inverse n p hp ell theta C h hh hs x
  have hAmp : Real.exp (-(y 0/h))*A=app y := by
    simpa only [A,app,hi] using
      Profile.actualRelativeAmplitude_transformed_wave n p hp ell theta C v J h hh hs y
  have hA : A=Real.exp (y 0/h)*app y := by
    rw [←hAmp,←mul_assoc,←Real.exp_add]
    simp only [add_neg_cancel,Real.exp_zero,one_mul]
  unfold correctedFiniteWave
  rw [correctedProfileCoordinates_eq_native p hp h hh ell theta]
  simp only [approximationWave_eq_native,amplitudeFamilyAt_eq_native,
    profileFamilyAt_eq_native,finiteProfileFamily_eq_native p hp]
  simp only [Profile.actualComposedRelativeWave,Profile.relativeWave,Profile.waveCoordinate_apply]
  change A+Real.exp (y 0/h)*r y=Real.exp (y 0/h)*(app y+r y)
  rw [hA]
  ring

end PalomarPaper
end
