module

public import NativeEvenReflectionBands
public import ScaledBallLevelSeparation

/-! Genuine radius-uniform level separation on boundary-centered half-balls.
The actual native H1 EVEN extension is restricted to a true full ball.
The already proved radius-correct full-ball Poincare separation is applied
to that FUNCTION. Exact actual band-measure and weak-row-energy reflection
identities transport it back. There is no reflected PDE, normal trace,
supplied separation estimate or boundary regularity premise.
Reuse ScaledBallLevelSeparation, Codex AI; genuine
native reflection and pinned PDEAtlas/Mathlib calculus as attributed there.
New halfspace assembly: Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false

theorem exists_scaled_halfspace_level_separation_energy {n : ℕ} [Fact (0 < n)] :
    ∃ C : ℝ,0 < C ∧
      ∀ (P : EuclideanSpace ℝ (Fin n)),P ∈ HalfSpace.boundary n →
      ∀ R : ℝ,0 < R →
      ∀ (U : WkpSpaceOn n 1 2 (HalfSpace.upper n)) (a b : ℝ),a ≤ b →
      (b-a)^2*((domainMeasure n (HalfSpace.upper n)).real
        (ball P R ∩ {x | wkpBaseCoordinateCLM U x ≤ a}))^2*
          ((domainMeasure n (HalfSpace.upper n)).real
            (ball P R ∩ {x | b ≤ wkpBaseCoordinateCLM U x}))^2 ≤
        C*R^2*(volume.real (ball P R))^2*
          (∑ i : Fin n,∫ x in ball P R ∩
            {x | a < wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x < b},
              (wkpCoordinateCLM (singleDerivIndex n i) U x)^2
                ∂domainMeasure n (HalfSpace.upper n))*
          (domainMeasure n (HalfSpace.upper n)).real
            (ball P R ∩ {x | a < wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x < b})
      := by
  obtain ⟨C,hC,hsep⟩ := exists_scaled_ball_level_separation_energy (n := n)
  refine ⟨C,hC,?_⟩
  intro P hP R hR U a b hab
  let Z := nativeEvenH1 U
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
      {x | a < wkpBaseCoordinateCLM Z x ∧ wkpBaseCoordinateCLM Z x < b} := by
    have hm : Measurable (wkpBaseCoordinateCLM Z : EuclideanSpace ℝ (Fin n) → ℝ) :=
      (Lp.stronglyMeasurable _).measurable
    change MeasurableSet ((wkpBaseCoordinateCLM Z) ⁻¹' Ioo a b)
    exact measurableSet_Ioo.preimage hm
  have henergy (i : Fin n) :
      (∫ x in {x | a < wkpBaseCoordinateCLM W x ∧ wkpBaseCoordinateCLM W x < b},
        (wkpCoordinateCLM (singleDerivIndex n i) W x)^2 ∂ρ)=
      2*(∫ x in ball P R ∩
        {x | a < wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x < b},
          (wkpCoordinateCLM (singleDerivIndex n i) U x)^2
            ∂domainMeasure n (HalfSpace.upper n)) := by
    refine ((setIntegral_congr_set hsets).trans (integral_congr_ae
      (((restrictCLM_apply_ae isOpen_ball.measurableSet (subset_univ _) Z
        (singleDerivIndex n i)).filter_mono (ae_mono Measure.restrict_le_self)).fun_comp
          (fun t : ℝ => t^2)))).trans ?_
    have hr : (∫ x in {x | a < wkpBaseCoordinateCLM Z x ∧ wkpBaseCoordinateCLM Z x < b},
        (wkpCoordinateCLM (singleDerivIndex n i) Z x)^2 ∂ρ)=
      (∫ x in ball P R ∩
        {x | a < wkpBaseCoordinateCLM Z x ∧ wkpBaseCoordinateCLM Z x < b},
          (wkpCoordinateCLM (singleDerivIndex n i) Z x)^2) := by
      change (∫ x,(wkpCoordinateCLM (singleDerivIndex n i) Z x)^2
        ∂(volume.restrict (ball P R)).restrict
          {x | a < wkpBaseCoordinateCLM Z x ∧ wkpBaseCoordinateCLM Z x < b})=_
      rw [Measure.restrict_restrict hEvent,inter_comm]
    exact hr.trans (nativeEvenH1_band_energy P hP R U i (Ioo a b) measurableSet_Ioo)
  have hsum : (∑ i : Fin n,∫ x in
      {x | a < wkpBaseCoordinateCLM W x ∧ wkpBaseCoordinateCLM W x < b},
        (wkpCoordinateCLM (singleDerivIndex n i) W x)^2 ∂ρ)=
      2*(∑ i : Fin n,∫ x in ball P R ∩
        {x | a < wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x < b},
          (wkpCoordinateCLM (singleDerivIndex n i) U x)^2
            ∂domainMeasure n (HalfSpace.upper n)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => henergy i)
  have hlow := nativeEvenH1_band_measure P hP R U (Iic a) measurableSet_Iic
  have hhigh := nativeEvenH1_band_measure P hP R U (Ici b) measurableSet_Ici
  have hstrip := nativeEvenH1_band_measure P hP R U (Ioo a b) measurableSet_Ioo
  have hs := hsep P R hR W a b hab
  change (b-a)^2*ρ.real _^2*ρ.real _^2 ≤
    C*R^2*(ρ.real univ)^2*(∑ i : Fin n,∫ x in _,
      (wkpCoordinateCLM (singleDerivIndex n i) W x)^2 ∂ρ)*ρ.real _ at hs
  change volume.real (ball P R ∩ {x | wkpBaseCoordinateCLM Z x ≤ a})=
    2*(domainMeasure n (HalfSpace.upper n)).real
      (ball P R ∩ {x | wkpBaseCoordinateCLM U x ≤ a}) at hlow
  change volume.real (ball P R ∩ {x | b ≤ wkpBaseCoordinateCLM Z x})=
    2*(domainMeasure n (HalfSpace.upper n)).real
      (ball P R ∩ {x | b ≤ wkpBaseCoordinateCLM U x}) at hhigh
  change volume.real (ball P R ∩
      {x | a < wkpBaseCoordinateCLM Z x ∧ wkpBaseCoordinateCLM Z x < b})=
    2*(domainMeasure n (HalfSpace.upper n)).real (ball P R ∩
      {x | a < wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x < b}) at hstrip
  rw [hlevel (fun t => t ≤ a),hlevel (fun t => b ≤ t),hlevel (fun t => a < t ∧ t < b),hsum,hlow,hhigh,hstrip] at hs
  have hv : ρ.real univ=volume.real (ball P R) := by
    simp only [ρ,domainMeasure,Measure.real,Measure.restrict_apply_univ]
  rw [hv] at hs
  let X := (b-a)^2*((domainMeasure n (HalfSpace.upper n)).real
        (ball P R ∩ {x | wkpBaseCoordinateCLM U x ≤ a}))^2*
          ((domainMeasure n (HalfSpace.upper n)).real
            (ball P R ∩ {x | b ≤ wkpBaseCoordinateCLM U x}))^2
  let Y := C*R^2*(volume.real (ball P R))^2*
          (∑ i : Fin n,∫ x in ball P R ∩
            {x | a < wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x < b},
              (wkpCoordinateCLM (singleDerivIndex n i) U x)^2
                ∂domainMeasure n (HalfSpace.upper n))*
          (domainMeasure n (HalfSpace.upper n)).real (ball P R ∩
            {x | a < wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x < b})
  have hy : 0 ≤ Y := by dsimp only [Y];positivity
  have hxy : 16*X ≤ 4*Y := by convert! hs using 1 <;> dsimp only [X,Y] <;> ring
  change X ≤ Y
  linarith only [hxy,hy]

end WeightedCalderon.CriticalRegularity
