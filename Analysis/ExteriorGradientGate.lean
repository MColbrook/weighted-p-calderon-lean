module
public import NativeCubeTailBound
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! A true smooth exterior gate for nonlinear gradient tests.
The genuine Mathlib smooth transition is applied to the squared norm.
It vanishes on the specified cube and equals one outside a bounded set.
Multiplying an actual smooth Lipschitz flux by this gate remains globally
Lipschitz: the difference is a genuinely compact smooth function. This
constructs the test-map hypotheses rather than inserting a test-map field.
No unknown gradient bound or PDE conclusion is asserted. Reuse Mathlib
smooth transition, norm-square and compact smooth Lipschitz proofs,
Apache-2.0; new assembly Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open Set Metric
open scoped NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

 def nativeExteriorGate {n : ℕ} (A : ℝ) (q : EuclideanSpace ℝ (Fin n)) : ℝ :=
    Real.smoothTransition (‖q‖^2-A)

 def nativeExteriorFlux {n : ℕ} (A : ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
    nativeExteriorGate A q • J q

 theorem nativeExteriorGate_smooth {n : ℕ} (A : ℝ) :
    ContDiff ℝ ∞ (nativeExteriorGate (n := n) A) :=
  Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const)

 theorem nativeExteriorGate_zero {n : ℕ} (A : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (hq : ‖q‖^2 ≤ A) : nativeExteriorGate A q=0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hq)

 theorem nativeExteriorGate_one_outside {n : ℕ} (A : ℝ) (hA : 0 ≤ A)
    (q : EuclideanSpace ℝ (Fin n)) (hq : A+2 ≤ ‖q‖) :
    nativeExteriorGate A q=1 := by
  apply Real.smoothTransition.one_of_one_le
  nlinarith [sq_nonneg (‖q‖-(A+2)),mul_nonneg hA (norm_nonneg q)]

 theorem cube_norm_sq_le {n : ℕ} (K : ℝ) (hK : 0 ≤ K)
    (q : EuclideanSpace ℝ (Fin n)) (hq : ∀ i,|q i| ≤ K) :
    ‖q‖^2 ≤ (n : ℝ)*K^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hs : (∑ i : Fin n,(q i)^2) ≤ ∑ _i : Fin n,K^2 := by
    apply Finset.sum_le_sum
    intro i hi
    have hb := abs_le.mp (hq i)
    nlinarith only [hb.1,hb.2]
  simpa using hs

 theorem nativeExteriorFlux_zero_on_cube {n : ℕ} (K : ℝ) (hK : 0 ≤ K)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n)) (hq : ∀ i,|q i| ≤ K) :
    nativeExteriorFlux ((n : ℝ)*K^2) J q=0 := by
  rw [nativeExteriorFlux,nativeExteriorGate_zero _ _ (cube_norm_sq_le K hK q hq),zero_smul]

 theorem nativeExteriorFlux_smooth {n : ℕ} (A : ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hJ : ContDiff ℝ ∞ J) : ContDiff ℝ ∞ (nativeExteriorFlux A J) :=
  (nativeExteriorGate_smooth A).smul hJ

 theorem exists_lipschitz_nativeExteriorFlux {n : ℕ} (A : ℝ) (hA : 0 ≤ A)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hJ : ContDiff ℝ ∞ J) {C : ℝ≥0} (hLip : LipschitzWith C J) :
    ∃ B : ℝ≥0,LipschitzWith B (nativeExteriorFlux A J) := by
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun q => (nativeExteriorGate A q-1) • J q
  have hG : ContDiff ℝ ∞ G := ((nativeExteriorGate_smooth A).sub contDiff_const).smul hJ
  have hs : Function.support G ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) (A+2) := by
    intro q hq
    by_contra hn
    have hr : A+2 < ‖q‖ := lt_of_not_ge (by simpa only [mem_closedBall,dist_zero_right] using hn)
    have he : G q=0 := by
      change (nativeExteriorGate A q-1) • J q=0
      rw [nativeExteriorGate_one_outside A hA q hr.le,sub_self,zero_smul]
    exact hq he
  have hGc : HasCompactSupport G :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (A+2)).of_isClosed_subset
      (isClosed_tsupport G) (closure_minimal hs isClosed_closedBall)
  obtain ⟨B,hB⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hGc hG (by simp)
  have heq : nativeExteriorFlux A J=fun q => J q+G q := by
    funext q
    change nativeExteriorGate A q • J q=J q+(nativeExteriorGate A q-1) • J q
    calc
      _ = (1+(nativeExteriorGate A q-1)) • J q := by congr 1;ring
      _ = _ := by rw [add_smul,one_smul]
  rw [heq]
  exact ⟨C+B,hLip.add hB⟩

end WeightedCalderon.Extension
