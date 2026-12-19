module

public import HalfspaceNormalHeight
public import NativeCompactLowerStripSupport

/-! True lower-set height for the actual two-level normal strip.
Actual clamp values and a genuine cutoff equal to one imply the literal
height k-h on {N<h}, for every lo<=h<k. Genuine finite-set Lq indicator
comparison yields the measure bound. No trace or supplied representative
or desired height/measure certificate is assumed.
Codex AI; attributed genuine finite-set Lp height proof.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension
open scoped ENNReal NNReal Sobolev Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false

theorem halfspace_compact_lower_strip_measure_height_bound {m : ℕ}
    {q : ENNReal} (hq2 : 2 ≤ q) (hqtop : q ≠ ⊤)
    (N T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (lo h k : ℝ) (hloh : lo ≤ h) (hhk : h < k)
    (O : Set (EuclideanSpace ℝ (Fin (m+1)))) (hO : MeasurableSet O)
    (hμO : domainMeasure (m+1) (HalfSpace.upper (m+1)) O ≠ ∞)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hone : ∀ x ∈ O,η.toFun x=1)
    (hT : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ O →
      wkpBaseCoordinateCLM T x=k-min (max (wkpBaseCoordinateCLM N x) lo) k)
    (hmem : MemLp (wkpBaseCoordinateCLM (cutoffCLM η T)) q
      (domainMeasure (m+1) (HalfSpace.upper (m+1)))) :
    (k-h)^2*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
      (O ∩ {x | wkpBaseCoordinateCLM N x < h})^(2/q.toReal) ≤
      (eLpNorm (wkpBaseCoordinateCLM (cutoffCLM η T)) q
        (domainMeasure (m+1) (HalfSpace.upper (m+1)))).toReal^2 := by
  have hE : MeasurableSet (O ∩ {x | wkpBaseCoordinateCLM N x < h}) :=
    hO.inter (measurableSet_lt (Lp.stronglyMeasurable _).measurable measurable_const)
  apply height_sq_mul_finite_set_measure_rpow_le_eLpNorm_sq
    (domainMeasure (m+1) (HalfSpace.upper (m+1))) hq2 hqtop _ hmem _ hE
    (ne_top_of_le_ne_top hμO (measure_mono inter_subset_left)) (k-h) (sub_pos.mpr hhk)
  filter_upwards [cutoffCLM_base_apply_ae η T,hT] with x hx ht hxo
  change wkpBaseCoordinateCLM (cutoffCLM η T) x=η.toFun x*wkpBaseCoordinateCLM T x at hx
  rw [hx,hone x hxo.1,one_mul,Real.norm_eq_abs,ht hxo.1]
  have hm : min (max (wkpBaseCoordinateCLM N x) lo) k ≤ h :=
    (min_le_left _ _).trans (max_le hxo.2.le hloh)
  exact (by linarith : k-h ≤ k-min (max (wkpBaseCoordinateCLM N x) lo) k).trans (le_abs_self _)

end WeightedCalderon.CriticalRegularity
