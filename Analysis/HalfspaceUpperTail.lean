module
public import HalfspaceLipschitzZeroTrace
public import PDE.Spaces.Sobolev.Calculus.Composition.AbsoluteValue

/-! True upper-level truncations preserve halfspace H10 without finite measure.
The actual global zero-preserving Lipschitz composition gives the completed
W0 graph. The real weak derivative vanishes on EVERY level set, including
the threshold, so the exact open-superlevel indicator formula follows.
No continuous representative or supplied derivative trace is assumed.
Reuse: PDEAtlas Team Apache-2.0 global ACL chain rule and arbitrary-level
Stampacchia theorem, immutable 5667695a5658fd715b2b0066e961f33fe056b258;
Mathlib actual scalar derivative and Lipschitz lattice operations.
New assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter Function
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GraphSpace.ZeroTrace
open scoped ENNReal NNReal Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

 def upperTailMap (k s : ℝ) : ℝ := max (s-k) 0

 theorem upperTailMap_lipschitz (k : ℝ) : LipschitzWith 1 (upperTailMap k) := by
  have hs : LipschitzWith 1 (fun s : ℝ => s-k) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_sub_right,NNReal.coe_one,one_mul] using (le_refl (dist x y))
  exact hs.max_const 0

 theorem upperTailMap_zero {k : ℝ} (hk : 0 ≤ k) : upperTailMap k 0=0 := by
  exact max_eq_right (by simpa only [zero_sub] using neg_nonpos.mpr hk)

 theorem deriv_upperTailMap_of_ne (k s : ℝ) (hne : s ≠ k) :
    deriv (upperTailMap k) s=if k < s then 1 else 0 := by
  by_cases h : k < s
  · have heq : upperTailMap k =ᶠ[𝓝 s] (fun r : ℝ => r-k) := by
      filter_upwards [lt_mem_nhds h] with r hr
      exact max_eq_left (sub_nonneg.mpr hr.le)
    rw [heq.deriv_eq,ite_eq_left h]
    exact ((hasDerivAt_id s).sub_const k).deriv
  · have hs : s < k := by
      rcases lt_or_eq_of_le (le_of_not_gt h) with hs | hs
      · exact hs
      · exact (hne hs).elim
    have heq : upperTailMap k =ᶠ[𝓝 s] (fun _ : ℝ => 0) := by
      filter_upwards [gt_mem_nhds hs] with r hr
      exact max_eq_right (sub_nonpos.mpr hr.le)
    rw [heq.deriv_eq,ite_eq_right h]
    exact (hasDerivAt_const s (0 : ℝ)).deriv

variable {n : ℕ} [Fact (0 < n)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

 theorem halfspace_derivative_zero_on_level
    (u : Wkp0SpaceOn n 1 p (HalfSpace.upper n)) (i : Fin n) (k : ℝ) :
    ∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),
      wkpCoordinateCLM (baseIndex n 1) (u : WkpSpaceOn n 1 p (HalfSpace.upper n)) x=k →
        wkpCoordinateCLM (singleDerivIndex n i) (u : WkpSpaceOn n 1 p (HalfSpace.upper n)) x=0 := by
  let W := zeroExtendWkp0 (HalfSpace.measurableSet_upper n) u
  have hglobal := ae_mono (domainMeasure_le (subset_univ (HalfSpace.upper n)))
    (derivative_eq_zero_ae_of_base_eq W i k)
  filter_upwards [hglobal,zeroExtendWkp0_coordinate_ae_on (HalfSpace.measurableSet_upper n) u (baseIndex n 1),
    zeroExtendWkp0_coordinate_ae_on (HalfSpace.measurableSet_upper n) u (singleDerivIndex n i)] with x hx hb hd hk
  exact hd.symm.trans (hx (hb.trans hk))

 def halfspaceUpperTailWkp0 (hp : p ≠ ∞) (k : ℝ) (hk : 0 ≤ k)
    (u : Wkp0SpaceOn n 1 p (HalfSpace.upper n)) : Wkp0SpaceOn n 1 p (HalfSpace.upper n) :=
  halfspaceLipschitzWkp0 hp (upperTailMap_lipschitz k) (upperTailMap_zero hk) u

 theorem halfspaceUpperTailWkp0_base_ae (hp : p ≠ ∞) (k : ℝ) (hk : 0 ≤ k)
    (u : Wkp0SpaceOn n 1 p (HalfSpace.upper n)) :
    (wkpCoordinateCLM (baseIndex n 1) (halfspaceUpperTailWkp0 hp k hk u : WkpSpaceOn n 1 p (HalfSpace.upper n)) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (HalfSpace.upper n)]
        fun x => max (wkpCoordinateCLM (baseIndex n 1) (u : WkpSpaceOn n 1 p (HalfSpace.upper n)) x-k) 0 :=
  halfspaceLipschitzWkp0_base_ae hp (upperTailMap_lipschitz k) (upperTailMap_zero hk) u

 theorem halfspaceUpperTailWkp0_derivative_ae (hp : p ≠ ∞) (k : ℝ) (hk : 0 ≤ k)
    (u : Wkp0SpaceOn n 1 p (HalfSpace.upper n)) (i : Fin n) :
    (wkpCoordinateCLM (singleDerivIndex n i) (halfspaceUpperTailWkp0 hp k hk u : WkpSpaceOn n 1 p (HalfSpace.upper n)) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (HalfSpace.upper n)]
        fun x => if k < wkpCoordinateCLM (baseIndex n 1) (u : WkpSpaceOn n 1 p (HalfSpace.upper n)) x then
          wkpCoordinateCLM (singleDerivIndex n i) (u : WkpSpaceOn n 1 p (HalfSpace.upper n)) x else 0 := by
  simp only [halfspaceUpperTailWkp0]
  have hderiv := halfspaceLipschitzWkp0_derivative_ae hp (upperTailMap_lipschitz k) (upperTailMap_zero hk) u i
  filter_upwards [hderiv,halfspace_derivative_zero_on_level u i k] with x hx hzero
  rw [hx]
  by_cases heq : wkpCoordinateCLM (baseIndex n 1) (u : WkpSpaceOn n 1 p (HalfSpace.upper n)) x=k
  · rw [hzero heq,mul_zero,heq,ite_eq_right (lt_irrefl k)]
  · rw [deriv_upperTailMap_of_ne k _ heq]
    simp only [ite_mul,one_mul,zero_mul]

end WeightedCalderon.Extension
