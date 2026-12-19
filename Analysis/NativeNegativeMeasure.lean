module

public import NativeNegativeTesting
public import NativeBoundedSuperlevel

/-!
# Actual negative tails, strips and restricted loads have true measure bounds

The genuine lower truncation of a state bounded below by minus one has
its actual native L2 tail norm bounded by (k+1) times the square root of
the literal set u<k. Its actual restricted negative load has the same true
square-root measure factor. The doubly truncated strip has no larger
native scalar norm than the full lower truncation. These are graph and
measure statements, without a supplied tail/load estimate.
Author: Codex AI; reuse the previously checked
native upper-tail and indicator Lp norm arguments with exact affine
representative identities.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem native_lower_tail_norm_of_lower_bound {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (k : ℝ) (hk : -1 ≤ k)
    (hlower : ∀ᵐ x ∂domainMeasure n V, -1 ≤ wkpBaseCoordinateCLM u x) :
    ‖wkpBaseCoordinateCLM (nativeLowerTruncation u k)‖ ≤
      (k+1)*(domainMeasure n V).real {x | wkpBaseCoordinateCLM u x < k}^(1/2 : ℝ) ∧
    ‖wkpBaseCoordinateCLM (nativeLowerTruncation u k)‖^2 ≤
      (k+1)^2*(domainMeasure n V).real {x | wkpBaseCoordinateCLM u x < k} := by
  let w := wkpConstant k-u
  have hw : ∀ᵐ x ∂domainMeasure n V, wkpBaseCoordinateCLM w x ≤ k+1 := by
    filter_upwards [native_constant_sub_base_ae u k,hlower] with x hx hux
    rw [hx]
    linarith
  have hsets : {x | 0 < wkpBaseCoordinateCLM w x} =ᵐ[domainMeasure n V]
      {x | wkpBaseCoordinateCLM u x < k} := by
    filter_upwards [native_constant_sub_base_ae u k] with x hx
    change (0 < wkpBaseCoordinateCLM w x) = (wkpBaseCoordinateCLM u x < k)
    rw [hx]
    exact propext sub_pos
  have he := measureReal_congr hsets
  obtain ⟨hs,hssq⟩ := native_superlevel_tail_norm_of_upper_bound w (k+1) 0 (by linarith) hw
  simp only [native_wkpConstant_zero,sub_zero,he] at hs hssq
  exact ⟨hs,hssq⟩

theorem native_negative_restricted_load_norm_le {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (f g : DerivLp n 2 V) (k M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ᵐ x ∂domainMeasure n V, ‖f x‖ ≤ M)
    (hg : (g : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => if wkpBaseCoordinateCLM u x < k then -f x else 0) :
    ‖g‖ ≤ M*(domainMeasure n V).real {x | wkpBaseCoordinateCLM u x < k}^(1/2 : ℝ) := by
  let w := wkpConstant k-u
  have hfn : ∀ᵐ x ∂domainMeasure n V, ‖(-f : DerivLp n 2 V) x‖ ≤ M := by
    filter_upwards [Lp.coeFn_neg f,hf] with x hx hfx
    change (-f : DerivLp n 2 V) x = -f x at hx
    rw [hx,norm_neg]
    exact hfx
  have hgn : (g : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => if 0 < wkpBaseCoordinateCLM w x then (-f : DerivLp n 2 V) x else 0 := by
    filter_upwards [hg,native_constant_sub_base_ae u k,Lp.coeFn_neg f] with x hx hwx hfx
    change (-f : DerivLp n 2 V) x = -f x at hfx
    rw [hx,hwx,hfx]
    simp only [sub_pos]
  have hs := native_norm_superlevel_forcing_le w (-f) g hM hfn hgn
  have hsets : {x | 0 < wkpBaseCoordinateCLM w x} =ᵐ[domainMeasure n V]
      {x | wkpBaseCoordinateCLM u x < k} := by
    filter_upwards [native_constant_sub_base_ae u k] with x hx
    change (0 < wkpBaseCoordinateCLM w x) = (wkpBaseCoordinateCLM u x < k)
    rw [hx]
    exact propext sub_pos
  rwa [measureReal_congr hsets] at hs

theorem nativeNegativeStrip_norm_le_lower_tail {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (ν μ : ℝ) (hνμ : ν ≤ μ) :
    ‖wkpBaseCoordinateCLM (nativeNegativeStrip u ν μ)‖ ≤
      ‖wkpBaseCoordinateCLM (nativeLowerTruncation u μ)‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [nativeNegativeStrip_base_ae u ν μ,nativeLowerTruncation_base_ae u μ,
    nativeNegativeStrip_bounds_ae u ν μ hνμ] with x hx hμ hbnd
  rw [Real.norm_eq_abs,abs_of_nonneg hbnd.1,Real.norm_eq_abs,
    abs_of_nonneg (by rw [hμ]; exact le_max_right _ _),hx,hμ]
  exact sub_le_self _ (le_max_right _ _)


end WeightedCalderon.CriticalRegularity
