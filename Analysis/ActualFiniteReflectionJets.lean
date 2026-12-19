module
public import FiniteOrderClosedHalfspaceScalarExtension
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Actual finite scalar reflection jets. The finite reflection is genuinely Ck
by pinned PDEAtlas reflection moments. On the open lower halfspace its ACTUAL
iterated Frechet derivative is the finite reflected tensor sum, by real germ,
finite-sum and linear-composition rules. On the closed upper halfspace its
ACTUAL jets match the original ambient scalar by true within-jet uniqueness.
No reflected-jet formula or regularity certificate is an input.
Codex AI; attributed PDEAtlas Team Apache-2.0
ClassicalJets and Mathlib iterated derivative calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter
open SobolevSpace.GraphSpace.HigherOrderReflection
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_contDiff_finite_weighted_scalar_reflection
    {n : ℕ} (i : Fin n) (K r : ℕ) (hr : r ≤ K)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ r f) :
    ContDiff ℝ r (weightedReflectionFun i K f) := by
  have hEq : weightedReflectionFun i K f =
      (fun x => if x i<0 then reflectedJet i K 0 f x else f x) := by
    funext x
    simp only [weightedReflectionFun,reflectedJet,pow_zero,mul_one,smul_eq_mul]
  rw [hEq]
  exact contDiff_piecewise_reflectedJet i K 0 (by omega : 0+r ≤ K) hf

theorem actual_iteratedFDeriv_weighted_reflection_on_open_lower
    {n : ℕ} (i : Fin n) (K r : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ r f)
    (x : EuclideanSpace ℝ (Fin n)) (hx : x i < 0) :
    iteratedFDeriv ℝ r (weightedReflectionFun i K f) x =
      ∑ j,reflectionCoeff K j •
        (iteratedFDeriv ℝ r f (normalDilation i (reflectionNode K j) x)).compContinuousLinearMap
          (fun _ : Fin r => normalDilation i (reflectionNode K j)) := by
  classical
  let A (j : Fin (K+1)) := normalDilation i (reflectionNode K j)
  let term (j : Fin (K+1)) (y : EuclideanSpace ℝ (Fin n)) :=
    reflectionCoeff K j • f (A j y)
  have hGerm : weightedReflectionFun i K f =ᶠ[𝓝 x] fun y => ∑ j,term j y := by
    filter_upwards [(isOpen_lt (EuclideanSpace.proj i).continuous continuous_const).mem_nhds hx]
      with y hy
    change y i<0 at hy
    simp only [weightedReflectionFun,if_pos hy,reflectedJet,pow_zero,mul_one,
      term,A,smul_eq_mul]
  have hTerm (j : Fin (K+1)) : ContDiff ℝ r (term j) :=
    (hf.comp (A j).contDiff).const_smul _
  calc
    _ = iteratedFDeriv ℝ r (fun y => ∑ j,term j y) x :=
      (hGerm.iteratedFDeriv ℝ r).self_of_nhds
    _ = ∑ j,iteratedFDeriv ℝ r (term j) x :=
      iteratedFDeriv_fun_sum_apply (fun j _ => (hTerm j).contDiffAt)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      change iteratedFDeriv ℝ r (fun y => reflectionCoeff K j • f (A j y)) x = _
      have hS := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := reflectionCoeff K j) (x := x)
        (hf.comp (A j).contDiff).contDiffAt
      calc
        _ = reflectionCoeff K j • iteratedFDeriv ℝ r (f ∘ A j) x := by
          simpa only [Function.comp_def] using hS
        _ = _ := by
          rw [(A j).iteratedFDeriv_comp_right hf x le_rfl]

theorem actual_iteratedFDeriv_weighted_reflection_on_closed_upper
    {n : ℕ} (i : Fin n) (K r : ℕ) (hr : r ≤ K)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ r f) :
    EqOn (iteratedFDeriv ℝ r (weightedReflectionFun i K f))
      (iteratedFDeriv ℝ r f) {x | 0 ≤ x i} := by
  have hRef := actual_contDiff_finite_weighted_scalar_reflection i K r hr f hf
  have hEq : EqOn (weightedReflectionFun i K f) f {x | 0 ≤ x i} :=
    fun x hx => weightedReflectionFun_eq_of_nonneg i K f x hx
  intro x hx
  have hJet := hEq.iteratedFDerivWithin (𝕜 := ℝ) r hx
  rw [iteratedFDerivWithin_eq_iteratedFDeriv
      (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace i) hRef.contDiffAt hx,
    iteratedFDerivWithin_eq_iteratedFDeriv
      (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace i) hf.contDiffAt hx] at hJet
  exact hJet

end WeightedCalderon.CriticalRegularity
