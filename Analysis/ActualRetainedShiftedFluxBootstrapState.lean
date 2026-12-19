module
public import ActualLocalNativeSmoothDatumShift
public import ActualClassicalShiftedSourceSmooth
public import ShiftedNativePairing
public import ApproximationCalculus

/-! Retain the ACTUAL translated H10 state, scalar L2 source and all flux
rows needed by the genuine chart bootstrap. The source is identified with
the literal smooth position/ORIGINAL-gradient function, retaining the
+Db dot J(Du)+div J(Df0) sign. The same original native value/gradient
readings identify the scalar without choosing a different weak solution.
No shifted equation, derivative trace or source regularity is supplied.
Codex AI; attributed native datum-shift,
actual shifted flux rows and Hilbert pairing proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity WeightedCalderon.Extension
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

theorem exists_actual_retained_shifted_flux_bootstrap_state {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (B : Set (EuclideanSpace ℝ (Fin n)))
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hJ : ContDiff ℝ ∞ J) (C : ℝ≥0) (hLip : LipschitzWith C J)
    (b d F0 : EuclideanSpace ℝ (Fin n) → ℝ)
    (hd : ContDiff ℝ ∞ d)
    (U G : WkpSpaceOn n 1 2 Ω)
    (hUF : (wkpBaseCoordinateCLM U : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]F0)
    (hUG : (wkpGradientCLM U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n Ω]gradient F0)
    (hG : (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]d)
    (hTrace : U-G∈wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω))
    (f : DerivLp n 2 Ω)
    (hf : (f : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
      fun x => ⟪J (wkpGradientCLM U x),gradient b x⟫_ℝ)
    (hWeak : ∀ v : Wkp0SpaceOn n 1 2 Ω,
      (∀ᵐ x ∂domainMeasure n Ω,x∉B → baseCoordCLM v x=0) →
      Integrable (fun x => ⟪J (wkpGradientCLM U x),
        wkpGradientCLM (v : WkpSpaceOn n 1 2 Ω) x⟫_ℝ) (domainMeasure n Ω) ∧
      (∫ x,⟪J (wkpGradientCLM U x),
        wkpGradientCLM (v : WkpSpaceOn n 1 2 Ω) x⟫_ℝ ∂domainMeasure n Ω)=
        ∫ x,f x*wkpBaseCoordinateCLM (v : WkpSpaceOn n 1 2 Ω) x ∂domainMeasure n Ω) :
    ∃ (V : Wkp0SpaceOn n 1 2 Ω) (σ : DerivLp n 2 Ω)
      (q : Fin n → DerivLp n 2 Ω),
      (V : WkpSpaceOn n 1 2 Ω)=U-G ∧
      (baseCoordCLM V : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
        (fun x => F0 x-d x) ∧
      (σ : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
        (fun x => actualClassicalShiftedSource J b d (x,gradient F0 x)) ∧
      (∀ᵐ x ∂domainMeasure n Ω,
        J (WithLp.toLp 2 (fun i => derivCoordCLM i V x)+gradient d x)-J (gradient d x)=
          WithLp.toLp 2 (fun i => q i x)) ∧
      ∀ v : Wkp0SpaceOn n 1 2 Ω,
        (∀ᵐ x ∂domainMeasure n Ω,x∉B → baseCoordCLM v x=0) →
        (∑ i,⟪q i,derivCoordCLM i v⟫_ℝ)=⟪σ,baseCoordCLM v⟫_ℝ := by
  obtain ⟨V,σ,hV,hσ,hEquation⟩ :=
    exists_actual_local_native_smooth_datum_shifted_equation hΩ hΩb B J
      (hJ.of_le (by simp)) C hLip d hd G hG U hTrace f hWeak
  have hg : ContDiff ℝ 1 (gradient d) := (Profile.gradient_contDiff d hd).of_le (by simp)
  let q := actualShiftedFluxCoordinate Ω J C hLip (gradient d) hg.continuous V
  have hq : ∀ᵐ x ∂domainMeasure n Ω,
      J (WithLp.toLp 2 (fun i => derivCoordCLM i V x)+gradient d x)-J (gradient d x)=
        WithLp.toLp 2 (fun i => q i x) := by
    have hcoords := ae_all_iff.mpr fun i =>
      actualShiftedFluxCoordinate_ae Ω J C hLip (gradient d) hg.continuous V i
    filter_upwards [Lp.euclideanTuple_apply_ae (fun i => derivCoordCLM i V),hcoords] with x hx hqx
    have hdx : Lp.euclideanTuple (fun i => derivCoordCLM i V) x=
        WithLp.toLp 2 (fun i => derivCoordCLM i V x) := PiLp.ext fun i => hx i
    rw [←hdx]
    exact PiLp.ext fun i => (hqx i).symm
  have hBase : (baseCoordCLM V : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => F0 x-d x := by
    have hNative : (wkpBaseCoordinateCLM (V : WkpSpaceOn n 1 2 Ω) :
        EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
          fun x => wkpBaseCoordinateCLM U x-d x := by
      rw [hV,map_sub]
      filter_upwards [Lp.coeFn_sub (wkpBaseCoordinateCLM U) (wkpBaseCoordinateCLM G),hG]
        with x hx hgx
      simpa only [Pi.sub_apply,hgx] using hx
    filter_upwards [hNative,hUF] with x hx hfx
    exact hx.trans (congrArg (fun r : ℝ => r-d x) hfx)
  have hSource : (σ : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
      fun x => actualClassicalShiftedSource J b d (x,gradient F0 x) := by
    filter_upwards [hσ,hf,hUG] with x hs hfx hgx
    simp only [actualClassicalShiftedSource]
    rw [hs,hfx,hgx]
  refine ⟨V,σ,q,hV,hBase,hSource,hq,?_⟩
  intro v hv
  rw [(actualShiftedFluxCoordinate_integrable_pairing Ω J C hLip (gradient d) hg.continuous V v).2,
    (hEquation v hv).2,L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [Real.inner_apply,wkpBaseCoordinateCLM_apply,baseCoordCLM_apply]

end WeightedCalderon.CriticalRegularity
