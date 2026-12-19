module

public import NativeH10BoundaryLowMeasure
public import ScaledBallLevelSeparation

/-! Radius-uniform level separation with a proved boundary exterior anchor.
The true H10 zero extension is restricted to a full ball; no extended PDE
is asserted. The actual exterior half-volume gives the low-set mass,
and exact high-band and weak-row identities transport the full-ball
Poincare separation back. All constants precede state, radius and levels.
This supplies genuine boundary initialization rather than an assumed
small upper-set measure. Reuse ScaledBallLevelSeparation by Codex AI
Codex AI and the attributed PDEAtlas native zero extension/
Mathlib measure calculus. New assembly: Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false

theorem exists_scaled_halfspace_H10_level_separation_energy {n : ℕ} [Fact (0 < n)] :
    ∃ C : ℝ,0 < C ∧
      ∀ (P : EuclideanSpace ℝ (Fin n)),P ∈ HalfSpace.boundary n →
      ∀ R : ℝ,0 < R →
      ∀ (U : H10SpaceOn n (HalfSpace.upper n)) (a b : ℝ),0 ≤ a → a < b →
      (b-a)^2*((domainMeasure n (HalfSpace.upper n)).real
        (ball P R ∩ {x | b ≤ wkpBaseCoordinateCLM U.val x}))^2 ≤
        C*R^2*(∑ i : Fin n,∫ x in ball P R ∩
            {x | a < wkpBaseCoordinateCLM U.val x ∧ wkpBaseCoordinateCLM U.val x < b},
              (wkpCoordinateCLM (singleDerivIndex n i) U.val x)^2
                ∂domainMeasure n (HalfSpace.upper n))*
          (domainMeasure n (HalfSpace.upper n)).real (ball P R ∩
            {x | a < wkpBaseCoordinateCLM U.val x ∧ wkpBaseCoordinateCLM U.val x < b}) := by
  obtain ⟨C,hC,hsep⟩ := exists_scaled_ball_level_separation_energy (n := n)
  refine ⟨4*C,by positivity,?_⟩
  intro P hP R hR U a b ha hab
  let hΩ := (HalfSpace.isOpen_upper n).measurableSet
  let Z := nativeZeroH10 hΩ U
  let ρ := domainMeasure n (ball P R)
  let W : WkpSpaceOn n 1 2 (ball P R) :=
    restrictCLM isOpen_ball.measurableSet (subset_univ _) Z
  have hbase : (wkpBaseCoordinateCLM W : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[ρ] wkpBaseCoordinateCLM Z :=
    restrictCLM_apply_ae isOpen_ball.measurableSet (subset_univ _) Z (baseIndex n 1)
  have hlevel (p : ℝ → Prop) :
      ρ.real {x | p (wkpBaseCoordinateCLM W x)}=
        volume.real (ball P R ∩ {x | p (wkpBaseCoordinateCLM Z x)}) := by
    have hh : ρ.real {x | p (wkpBaseCoordinateCLM W x)}=
        ρ.real {x | p (wkpBaseCoordinateCLM Z x)} :=
      measureReal_congr (hbase.preimage {t | p t})
    exact hh.trans (by
      simp only [ρ,domainMeasure,Measure.real,
        Measure.restrict_apply' isOpen_ball.measurableSet,inter_comm])
  have hsets : {x | a < wkpBaseCoordinateCLM W x ∧ wkpBaseCoordinateCLM W x < b}
      =ᵐ[ρ] {x | a < wkpBaseCoordinateCLM Z x ∧ wkpBaseCoordinateCLM Z x < b} :=
    hbase.preimage (Ioo a b)
  have hEvent : MeasurableSet
      {x | a < wkpBaseCoordinateCLM Z x ∧ wkpBaseCoordinateCLM Z x < b} :=
    measurableSet_Ioo.preimage (Lp.stronglyMeasurable _).measurable
  have henergy (i : Fin n) :
      (∫ x in {x | a < wkpBaseCoordinateCLM W x ∧ wkpBaseCoordinateCLM W x < b},
        (wkpCoordinateCLM (singleDerivIndex n i) W x)^2 ∂ρ)=
      ∫ x in ball P R ∩
        {x | a < wkpBaseCoordinateCLM U.val x ∧ wkpBaseCoordinateCLM U.val x < b},
          (wkpCoordinateCLM (singleDerivIndex n i) U.val x)^2
            ∂domainMeasure n (HalfSpace.upper n) := by
    refine ((setIntegral_congr_set hsets).trans (integral_congr_ae
      (((restrictCLM_apply_ae isOpen_ball.measurableSet (subset_univ _) Z
        (singleDerivIndex n i)).filter_mono (ae_mono Measure.restrict_le_self)).fun_comp
          (fun t : ℝ => t^2)))).trans ?_
    have hr : (∫ x in {x | a < wkpBaseCoordinateCLM Z x ∧ wkpBaseCoordinateCLM Z x < b},
        (wkpCoordinateCLM (singleDerivIndex n i) Z x)^2 ∂ρ)=
      ∫ x in ball P R ∩
        {x | a < wkpBaseCoordinateCLM Z x ∧ wkpBaseCoordinateCLM Z x < b},
          (wkpCoordinateCLM (singleDerivIndex n i) Z x)^2 := by
      change (∫ x,(wkpCoordinateCLM (singleDerivIndex n i) Z x)^2
        ∂(volume.restrict (ball P R)).restrict
          {x | a < wkpBaseCoordinateCLM Z x ∧ wkpBaseCoordinateCLM Z x < b})=_
      rw [Measure.restrict_restrict hEvent,inter_comm]
    exact hr.trans (nativeZeroH10_band_energy hΩ U i (ball P R)
      isOpen_ball.measurableSet (Ioo a b) measurableSet_Ioo)
  have hsum := congrArg (fun f : Fin n → ℝ => ∑ i,f i) (funext henergy)
  have hhigh := nativeZeroH10_band_measure hΩ U (ball P R) isOpen_ball.measurableSet
    (Ici b) measurableSet_Ici (not_le_of_gt (ha.trans_lt hab))
  have hstrip := nativeZeroH10_band_measure hΩ U (ball P R) isOpen_ball.measurableSet
    (Ioo a b) measurableSet_Ioo (fun h => not_lt_of_ge ha h.1)
  change volume.real (ball P R ∩ {x | b ≤ wkpBaseCoordinateCLM Z x})=
    (domainMeasure n (HalfSpace.upper n)).real
      (ball P R ∩ {x | b ≤ wkpBaseCoordinateCLM U.val x}) at hhigh
  change volume.real (ball P R ∩
    {x | a < wkpBaseCoordinateCLM Z x ∧ wkpBaseCoordinateCLM Z x < b})=
    (domainMeasure n (HalfSpace.upper n)).real (ball P R ∩
      {x | a < wkpBaseCoordinateCLM U.val x ∧ wkpBaseCoordinateCLM U.val x < b}) at hstrip
  have hs := hsep P R hR W a b hab.le
  change (b-a)^2*ρ.real _^2*ρ.real _^2 ≤
    C*R^2*(ρ.real univ)^2*(∑ i : Fin n,∫ x in _,
      (wkpCoordinateCLM (singleDerivIndex n i) W x)^2 ∂ρ)*ρ.real _ at hs
  rw [hlevel (fun t => t ≤ a),hlevel (fun t => b ≤ t),
    hlevel (fun t => a < t ∧ t < b),hsum,hhigh,hstrip] at hs
  have hv : ρ.real univ=volume.real (ball P R) := by
    simp only [ρ,domainMeasure,Measure.real,Measure.restrict_apply_univ]
  rw [hv] at hs
  have hlow := nativeZeroH10_boundary_low_measure U P hP R a ha
  have hV : 0 < volume.real (ball P R) :=
    ENNReal.toReal_pos (measure_ball_pos volume P hR).ne' measure_ball_lt_top.ne
  let X := (b-a)^2*((domainMeasure n (HalfSpace.upper n)).real
    (ball P R ∩ {x | b ≤ wkpBaseCoordinateCLM U.val x}))^2
  let e := ∑ i : Fin n,∫ x in ball P R ∩
    {x | a < wkpBaseCoordinateCLM U.val x ∧ wkpBaseCoordinateCLM U.val x < b},
      (wkpCoordinateCLM (singleDerivIndex n i) U.val x)^2
        ∂domainMeasure n (HalfSpace.upper n)
  let s := (domainMeasure n (HalfSpace.upper n)).real (ball P R ∩
    {x | a < wkpBaseCoordinateCLM U.val x ∧ wkpBaseCoordinateCLM U.val x < b})
  have hX : 0 ≤ X := by dsimp only [X];positivity
  have hlow2 := pow_le_pow_left₀ (by positivity : 0 ≤ volume.real (ball P R)/2) hlow 2
  have hmul : (volume.real (ball P R))^2*X ≤
      (volume.real (ball P R))^2*((4*C)*R^2*e*s) := calc
    _ = 4*((volume.real (ball P R)/2)^2*X) := by ring
    _ ≤ 4*((volume.real (ball P R ∩ {x | wkpBaseCoordinateCLM Z x ≤ a}))^2*X) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlow2 hX) (by norm_num)
    _ ≤ 4*(C*R^2*(volume.real (ball P R))^2*e*s) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      convert! hs using 1 <;> dsimp only [X,e,s] <;> ring
    _ = _ := by ring
  exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hV)

end WeightedCalderon.CriticalRegularity
