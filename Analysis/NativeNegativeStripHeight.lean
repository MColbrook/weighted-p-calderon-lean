module

public import NativeNegativeMeasure
public import LpSuperlevelMeasure

/-!
# The actual capped negative plateau controls the genuine lower-set measure

On the true lower set u<nu, the actual doubly truncated state has value
mu-nu. Multiplying by an actual cutoff that equals one there preserves
this true height. Its actual Lq norm therefore controls the literal lower
set measure by the proved indicator comparison, with no supplied level
or representative certificate.
Author: Codex AI; reuse the genuine negative-strip
plateau and Mathlib actual Lp indicator-norm comparison.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem native_negative_strip_cutoff_height {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (ν μ : ℝ) (hνμ : ν < μ)
    (O : Set (EuclideanSpace ℝ (Fin n)))
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ V)
    (hone : ∀ x ∈ O, η.toFun x=1) :
    ∀ᵐ x ∂domainMeasure n V, x ∈ O ∩ {x | wkpBaseCoordinateCLM u x < ν} →
      μ-ν ≤ ‖baseRepresentative (cutoffH1ToH10 hV.isOpen η hη (nativeNegativeStrip u ν μ) :
        WkpSpaceOn n 1 2 V) x‖ := by
  have hv : baseRepresentative (cutoffH1ToH10 hV.isOpen η hη (nativeNegativeStrip u ν μ) :
      WkpSpaceOn n 1 2 V) =ᵐ[domainMeasure n V]
        fun x => η.toFun x*wkpBaseCoordinateCLM (nativeNegativeStrip u ν μ) x :=
    cutoffCLM_base_apply_ae η (nativeNegativeStrip u ν μ)
  filter_upwards [hv,nativeNegativeStrip_bounds_ae u ν μ hνμ.le] with x hx hbnd hxo
  rw [hx,hone x hxo.1,one_mul,hbnd.2.2.1 hxo.2.le,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hνμ)]

theorem native_negative_strip_measure_height_bound {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V]
    {q : ENNReal} (hq2 : 2 ≤ q) (hqtop : q ≠ ⊤)
    (u : WkpSpaceOn n 1 2 V) (ν μ : ℝ) (hνμ : ν < μ)
    (O : Set (EuclideanSpace ℝ (Fin n))) (hO : MeasurableSet O)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ V)
    (hone : ∀ x ∈ O, η.toFun x=1)
    (hmem : MemLp (baseRepresentative (cutoffH1ToH10 hV.isOpen η hη (nativeNegativeStrip u ν μ) :
      WkpSpaceOn n 1 2 V)) q (domainMeasure n V)) :
    (μ-ν)^2*(domainMeasure n V).real (O ∩ {x | wkpBaseCoordinateCLM u x < ν})^(2/q.toReal) ≤
      (eLpNorm (baseRepresentative (cutoffH1ToH10 hV.isOpen η hη (nativeNegativeStrip u ν μ) :
        WkpSpaceOn n 1 2 V)) q (domainMeasure n V)).toReal^2 := by
  apply height_sq_mul_measure_rpow_le_eLpNorm_sq (domainMeasure n V) hq2 hqtop _ hmem _
    (hO.inter (measurableSet_lt (Lp.stronglyMeasurable _).measurable measurable_const))
    (μ-ν) (sub_pos.mpr hνμ)
  exact native_negative_strip_cutoff_height u ν μ hνμ O η hη hone


end WeightedCalderon.CriticalRegularity
