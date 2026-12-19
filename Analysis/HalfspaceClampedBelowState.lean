module

public import HalfspaceUpperTailState

/-! The genuine H1 normal state clamped ABOVE at a nonnegative level.
The state is constructed from the proved Lipschitz upper tail. Its literal
base is min(U,k), and EVERY true weak row is 1_{U<k} DU, including the
level set by the actual Sobolev level-gradient theorem. No uncut positive
lower tail is asserted L2 on the infinite halfspace, and no trace premise
is imposed. This supplies an actual H1 input for lower-level primitives.
Reuse attributed PDEAtlas/Statement upper-tail and level-gradient proofs.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension
open scoped ENNReal NNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false

def halfspaceClampedBelowState {m : ℕ} {p : ENNReal} [Fact (1≤p)]
    (k : ℝ) (hk : 0≤k)
    (U : WkpSpaceOn (m+1) 1 p (HalfSpace.upper (m+1))) :
    WkpSpaceOn (m+1) 1 p (HalfSpace.upper (m+1)) :=
  U-halfspaceUpperTailState k hk U

theorem halfspaceClampedBelowState_base_ae {m : ℕ} {p : ENNReal} [Fact (1≤p)]
    (k : ℝ) (hk : 0≤k)
    (U : WkpSpaceOn (m+1) 1 p (HalfSpace.upper (m+1))) :
    (wkpBaseCoordinateCLM (halfspaceClampedBelowState k hk U) :
      EuclideanSpace ℝ (Fin (m+1))→ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => min (wkpBaseCoordinateCLM U x) k := by
  have hs : wkpBaseCoordinateCLM (halfspaceClampedBelowState k hk U)=
      wkpBaseCoordinateCLM U-wkpBaseCoordinateCLM (halfspaceUpperTailState k hk U) := by
    simp only [halfspaceClampedBelowState,map_sub]
  rw [hs]
  filter_upwards [Lp.coeFn_sub (wkpBaseCoordinateCLM U)
    (wkpBaseCoordinateCLM (halfspaceUpperTailState k hk U)),
    halfspaceUpperTailState_base_ae k hk U] with x hx ht
  rw [hx,Pi.sub_apply,ht]
  by_cases h : wkpBaseCoordinateCLM U x≤k
  · rw [max_eq_right (sub_nonpos.mpr h),sub_zero,min_eq_left h]
  · have hh : k≤wkpBaseCoordinateCLM U x := le_of_lt (lt_of_not_ge h)
    rw [max_eq_left (sub_nonneg.mpr hh),min_eq_right hh]
    ring

theorem halfspaceClampedBelowState_derivative_ae {m : ℕ} {p : ENNReal} [Fact (1≤p)]
    (k : ℝ) (hk : 0≤k)
    (U : WkpSpaceOn (m+1) 1 p (HalfSpace.upper (m+1))) (i : Fin (m+1)) :
    (wkpCoordinateCLM (singleDerivIndex (m+1) i) (halfspaceClampedBelowState k hk U) :
      EuclideanSpace ℝ (Fin (m+1))→ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => if wkpBaseCoordinateCLM U x<k then
          wkpCoordinateCLM (singleDerivIndex (m+1) i) U x else 0 := by
  have hs : wkpCoordinateCLM (singleDerivIndex (m+1) i)
      (halfspaceClampedBelowState k hk U)=
        wkpCoordinateCLM (singleDerivIndex (m+1) i) U-
          wkpCoordinateCLM (singleDerivIndex (m+1) i) (halfspaceUpperTailState k hk U) := by
    simp only [halfspaceClampedBelowState,map_sub]
  rw [hs]
  filter_upwards [Lp.coeFn_sub (wkpCoordinateCLM (singleDerivIndex (m+1) i) U)
    (wkpCoordinateCLM (singleDerivIndex (m+1) i) (halfspaceUpperTailState k hk U)),
    halfspaceUpperTailState_derivative_ae k hk U i,
    halfspace_H1_derivative_zero_on_level U i k] with x hx ht hz
  rw [hx,Pi.sub_apply,ht]
  by_cases h : wkpBaseCoordinateCLM U x<k
  · rw [if_pos h,if_neg (not_lt_of_ge h.le),sub_zero]
  · rw [if_neg h]
    by_cases hh : k<wkpBaseCoordinateCLM U x
    · rw [if_pos hh,sub_self]
    · have heq : wkpBaseCoordinateCLM U x=k := le_antisymm (le_of_not_gt hh) (le_of_not_gt h)
      rw [if_neg hh,hz heq,sub_zero]

theorem halfspaceClampedBelowState_abs_bound_on {m : ℕ} {p : ENNReal} [Fact (1≤p)]
    (k : ℝ) (hk : 0≤k) (μ : ℝ) (hkμ : k≤μ)
    (U : WkpSpaceOn (m+1) 1 p (HalfSpace.upper (m+1)))
    (E : Set (EuclideanSpace ℝ (Fin (m+1))))
    (hU : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈E → |wkpBaseCoordinateCLM U x|≤μ) :
    ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈E → |wkpBaseCoordinateCLM (halfspaceClampedBelowState k hk U) x|≤μ := by
  filter_upwards [halfspaceClampedBelowState_base_ae k hk U,hU] with x hx hu
  intro hxE
  rw [hx]
  obtain ⟨hl,hr⟩ := abs_le.mp (hu hxE)
  exact abs_le.mpr ⟨le_min hl (by linarith),min_le_of_right_le hkμ⟩

end WeightedCalderon.CriticalRegularity
