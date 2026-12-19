module

public import LpSuperlevelMeasure
public import NativeBoundedSuperlevelSobolev

/-!
# True native positive-part cutoffs dominate higher-level heights

The actual Sobolev positive part and actual compact cutoff have their
literal almost-everywhere scalar representatives. On the genuine higher
superlevel inside a set where the cutoff is one, that representative has
norm at least the level difference. Thus its true Lq norm bounds the true
higher-superlevel measure. The representative proof reuses the argument
of PDEAtlas DeGiorgi.TailEnergy (Apache 2.0), made public for this actual
inhomogeneous, changed-coefficient application.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem native_superlevel_base_ae {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (k : ℝ) :
    (wkpBaseCoordinateCLM (lipschitzCompositionOn hV.isOpen Lp.lipschitzWith_pos_part
      (u-wkpConstant k)) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => max (wkpBaseCoordinateCLM u x-k) 0 := by
  have hbase : (wkpBaseCoordinateCLM (u-wkpConstant k) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n V] fun x => wkpBaseCoordinateCLM u x-k := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (wkpBaseCoordinateCLM u) (wkpBaseCoordinateCLM (wkpConstant k)),
      wkpConstant_base_ae (n := n) (p := 2) (Ω := V) k] with x hx hk
    exact hx.trans (congrArg (wkpBaseCoordinateCLM u x - ·) hk)
  exact (lipschitzCompositionOn_base_ae hV.isOpen Lp.lipschitzWith_pos_part
    (u-wkpConstant k)).trans (hbase.fun_comp (fun s => max s 0))

theorem native_superlevel_cutoff_base_ae {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (k : ℝ)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ V) :
    baseRepresentative (cutoffH1ToH10 hV.isOpen η hη
      (lipschitzCompositionOn hV.isOpen Lp.lipschitzWith_pos_part (u-wkpConstant k)) :
        WkpSpaceOn n 1 2 V) =ᵐ[domainMeasure n V]
      fun x => η.toFun x*max (wkpBaseCoordinateCLM u x-k) 0 := by
  filter_upwards [cutoffCLM_base_apply_ae η
      (lipschitzCompositionOn hV.isOpen Lp.lipschitzWith_pos_part (u-wkpConstant k)),
    native_superlevel_base_ae u k] with x hx htx
  exact hx.trans (congrArg (η.toFun x * ·) htx)

theorem native_superlevel_cutoff_height {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (k h : ℝ) (hkh : k < h)
    (O : Set (EuclideanSpace ℝ (Fin n)))
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ V)
    (hone : ∀ x ∈ O, η.toFun x=1) :
    ∀ᵐ x ∂domainMeasure n V, x ∈ O ∩ {x | h < wkpBaseCoordinateCLM u x} →
      h-k ≤ ‖baseRepresentative (cutoffH1ToH10 hV.isOpen η hη
        (lipschitzCompositionOn hV.isOpen Lp.lipschitzWith_pos_part (u-wkpConstant k)) :
          WkpSpaceOn n 1 2 V) x‖ := by
  filter_upwards [native_superlevel_cutoff_base_ae u k η hη] with x hx hxO
  rw [hx,hone x hxO.1,one_mul,Real.norm_eq_abs,
    abs_of_nonneg (le_max_right _ 0)]
  exact (sub_le_sub_right hxO.2.le k).trans (le_max_left _ _)

theorem native_superlevel_measure_height_bound {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V]
    {q : ENNReal} (hq2 : 2 ≤ q) (hqtop : q ≠ ⊤)
    (u : WkpSpaceOn n 1 2 V) (k h : ℝ) (hkh : k < h)
    (O : Set (EuclideanSpace ℝ (Fin n))) (hO : MeasurableSet O)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ V)
    (hone : ∀ x ∈ O, η.toFun x=1)
    (hmem : MemLp (baseRepresentative (cutoffH1ToH10 hV.isOpen η hη
      (lipschitzCompositionOn hV.isOpen Lp.lipschitzWith_pos_part (u-wkpConstant k)) :
        WkpSpaceOn n 1 2 V)) q (domainMeasure n V)) :
    (h-k)^2 * (domainMeasure n V).real (O ∩ {x | h < wkpBaseCoordinateCLM u x})^(2/q.toReal) ≤
      (eLpNorm (baseRepresentative (cutoffH1ToH10 hV.isOpen η hη
        (lipschitzCompositionOn hV.isOpen Lp.lipschitzWith_pos_part (u-wkpConstant k)) :
          WkpSpaceOn n 1 2 V)) q (domainMeasure n V)).toReal^2 := by
  apply height_sq_mul_measure_rpow_le_eLpNorm_sq (domainMeasure n V) hq2 hqtop _ hmem _
    (hO.inter (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable))
    (h-k) (sub_pos.mpr hkh)
  exact native_superlevel_cutoff_height u k h hkh O η hη hone


end WeightedCalderon.CriticalRegularity
