module

public import NativeNegativeMeasure
public import LpSuperlevelMeasure

/-!
# Actual lower truncation controls its genuine lower-set height

The true native representative of (mu-u)+ equals the literal positive
part. On u<nu<mu its actual cutoff has norm at least mu-nu. The actual
Lq indicator comparison then controls the genuine lower-set measure.
No pointwise representative, level-height or norm estimate is supplied.
Reuse: pinned Lp indicator comparison and genuine native truncation.
New proof: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem native_lower_tail_cutoff_height {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (ν μ : ℝ) (hνμ : ν < μ)
    (O : Set (EuclideanSpace ℝ (Fin n)))
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ V)
    (hone : ∀ x ∈ O,η.toFun x=1) :
    ∀ᵐ x ∂domainMeasure n V,x ∈ O ∩ {x | wkpBaseCoordinateCLM u x < ν} →
      μ-ν ≤ ‖baseRepresentative (cutoffH1ToH10 hV.isOpen η hη (nativeLowerTruncation u μ) :
        WkpSpaceOn n 1 2 V) x‖ := by
  have hv : baseRepresentative (cutoffH1ToH10 hV.isOpen η hη (nativeLowerTruncation u μ) :
      WkpSpaceOn n 1 2 V) =ᵐ[domainMeasure n V]
        fun x => η.toFun x*wkpBaseCoordinateCLM (nativeLowerTruncation u μ) x :=
    cutoffCLM_base_apply_ae η (nativeLowerTruncation u μ)
  filter_upwards [hv,nativeLowerTruncation_base_ae u μ] with x hx hTail hxo
  rw [hx,hone x hxo.1,one_mul,hTail,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact (sub_le_sub_left hxo.2.le μ).trans (le_max_left _ _)

theorem native_lower_tail_measure_height_bound {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V]
    {q : ENNReal} (hq2 : 2 ≤ q) (hqtop : q ≠ ⊤)
    (u : WkpSpaceOn n 1 2 V) (ν μ : ℝ) (hνμ : ν < μ)
    (O : Set (EuclideanSpace ℝ (Fin n))) (hO : MeasurableSet O)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ V)
    (hone : ∀ x ∈ O,η.toFun x=1)
    (hmem : MemLp (baseRepresentative (cutoffH1ToH10 hV.isOpen η hη (nativeLowerTruncation u μ) :
      WkpSpaceOn n 1 2 V)) q (domainMeasure n V)) :
    (μ-ν)^2*(domainMeasure n V).real (O ∩ {x | wkpBaseCoordinateCLM u x < ν})^(2/q.toReal) ≤
      (eLpNorm (baseRepresentative (cutoffH1ToH10 hV.isOpen η hη (nativeLowerTruncation u μ) :
        WkpSpaceOn n 1 2 V)) q (domainMeasure n V)).toReal^2 := by
  apply height_sq_mul_measure_rpow_le_eLpNorm_sq (domainMeasure n V) hq2 hqtop _ hmem _
    (hO.inter (measurableSet_lt (Lp.stronglyMeasurable _).measurable measurable_const))
    (μ-ν) (sub_pos.mpr hνμ)
  exact native_lower_tail_cutoff_height u ν μ hνμ O η hη hone


end WeightedCalderon.CriticalRegularity
