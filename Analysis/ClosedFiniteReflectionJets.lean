module
public import ActualFiniteReflectionJets
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! The ACTUAL finite reflection tensor identity reaches the CLOSED lower
halfspace by genuine continuity of actual Ck derivatives. Its face matching
is therefore derived from the scalar's real Ck regularity and actual upper
jets, without postulating multilinear moment compatibility. Codex AI
Codex AI; attributed Mathlib closed-germ/continuous-map
calculus and pinned PDEAtlas finite scalar reflection reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric
open SobolevSpace.GraphSpace.HigherOrderReflection
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_closed_lower_subset_closure_open_lower
    {n : ℕ} (i : Fin n) :
    {x : EuclideanSpace ℝ (Fin n) | x i ≤ 0} ⊆ closure {x | x i<0} := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let y := x-(ε/2) • EuclideanSpace.single i (1 : ℝ)
  have hUnit : (EuclideanSpace.single i (1 : ℝ)) i=1 := by simp
  have hy : y i<0 := by
    change x i ≤ 0 at hx
    dsimp only [y]
    simp only [PiLp.sub_apply,PiLp.smul_apply,hUnit,smul_eq_mul,mul_one]
    linarith only [hx,hε]
  have hd : dist x y=ε/2 := by
    dsimp only [y]
    rw [dist_eq_norm,sub_sub_cancel]
    simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg hε.le]
  exact ⟨y,hy,by rw [hd]; linarith only [hε]⟩

theorem actual_iteratedFDeriv_weighted_reflection_on_closed_lower
    {n : ℕ} (i : Fin n) (K r : ℕ) (hr : r ≤ K)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ r f) :
    EqOn (iteratedFDeriv ℝ r (weightedReflectionFun i K f))
      (fun x => ∑ j,reflectionCoeff K j •
        (iteratedFDeriv ℝ r f (normalDilation i (reflectionNode K j) x)).compContinuousLinearMap
          (fun _ : Fin r => normalDilation i (reflectionNode K j)))
      {x | x i ≤ 0} := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let A (j : Fin (K+1)) : E →L[ℝ] E := normalDilation i (reflectionNode K j)
  let T := fun x : E => ∑ j,reflectionCoeff K j •
    (iteratedFDeriv ℝ r f (A j x)).compContinuousLinearMap (fun _ : Fin r => A j)
  have hT : Continuous T := by
    apply continuous_finsetSum
    intro j hj
    have hC := (ContinuousMultilinearMap.compContinuousLinearMapL
      (𝕜 := ℝ) (F := ℝ) (fun _ : Fin r => A j)).continuous.comp
        ((hf.continuous_iteratedFDeriv le_rfl).comp (A j).continuous)
    exact hC.const_smul (reflectionCoeff K j)
  have hRef := actual_contDiff_finite_weighted_scalar_reflection i K r hr f hf
  have hEq : EqOn (iteratedFDeriv ℝ r (weightedReflectionFun i K f)) T {x | x i<0} :=
    fun x hx => actual_iteratedFDeriv_weighted_reflection_on_open_lower i K r f hf x hx
  have hClosure := hEq.closure (hRef.continuous_iteratedFDeriv le_rfl) hT
  exact fun x hx => hClosure (actual_closed_lower_subset_closure_open_lower i hx)

end WeightedCalderon.CriticalRegularity
