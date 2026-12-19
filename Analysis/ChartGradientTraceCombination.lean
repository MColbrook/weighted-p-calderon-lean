module

public import HalfspaceCutoffTrace
public import HalfspaceHilbertZeroTrace
public import SmoothWeightGlobalExtension
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Actual compact chart-Jacobian combinations and their native trace bounds

The true smooth chart/inverse and a genuine compact cutoff construct every
Jacobian multiplier as an actual smooth compact test. Finite native H1
multiplication/summation and the proved trace product identity identify the
actual trace. True tangential zero traces leave only the inward normal
trace, so chart-only constants precede every H2 state. No continuous
gradient, multiplier, trace-composition or norm certificate is supplied.
The later weak chain-rule bridge must identify this actual combination
with the desired physical component; that identity is not assumed here.
Author: Codex AI. Reuse: pinned Mathlib smooth Frechet
calculus, attributed PDEAtlas native graph/trace multiplication and the
actual halfspace trace results by Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

 def chartCoordinateCutoffTest {n : ℕ}
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (ξ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (i j : Fin n) : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤ := by
  have hD : ContDiff ℝ ∞ (fun y => fderiv ℝ (fun x => e x) (e.symm y) (EuclideanSpace.single i 1)) :=
    ((he.fderiv_right (by simp)).comp hei).clm_apply contDiff_const
  have hc : ContDiff ℝ ∞ (fun y => (fderiv ℝ (fun x => e x) (e.symm y) (EuclideanSpace.single i 1)) j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hD
  exact ⟨fun y => ξ.toFun y*(fderiv ℝ (fun x => e x) (e.symm y) (EuclideanSpace.single i 1)) j,
    ξ.contDiff.mul hc,ξ.hasCompactSupport.mul_right,subset_univ _⟩

 theorem chartCoordinateCutoffTest_apply {n : ℕ}
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (ξ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (i j : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    (chartCoordinateCutoffTest e he hei ξ i j).toFun y=
      ξ.toFun y*(fderiv ℝ (fun x => e x) (e.symm y) (EuclideanSpace.single i 1)) j := rfl

 def compactGradientCombination {m : ℕ}
    (β : Fin (m+1) → _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1))) :
    WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)) :=
  ∑ j : Fin (m+1),cutoffCLM (β j) (partialDerivCLM j W)

 theorem halfspace_trace_compactGradientCombination_ae {m : ℕ}
    (β : Fin (m+1) → _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1))) :
    (trace m (compactGradientCombination β W) : EuclideanSpace ℝ (Fin m) → ℝ)=ᵐ[volume]
      fun y => ∑ j : Fin (m+1),β j (joinTangentialNormal (y,0))*trace m (partialDerivCLM j W) y := by
  simp only [compactGradientCombination,map_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun j : Fin (m+1) => trace m (cutoffCLM (β j) (partialDerivCLM j W))),
    ae_all_iff.mpr (fun j => WeightedCalderon.Extension.halfspace_Hilbert_trace_cutoff_ae (β j) (partialDerivCLM j W))]
    with y hs hm
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => hm j

 theorem compactGradientCombination_trace_bound {m : ℕ}
    (β : Fin (m+1) → _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (htan : ∀ j : Fin (m+1),j ≠ Fin.last m → partialDerivCLM j W ∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule)
    (C B : ℝ) (hB : 0 ≤ B)
    (hnormal : ∀ᵐ y : EuclideanSpace ℝ (Fin m),|trace m (partialDerivCLM (Fin.last m) W) y|≤C)
    (hbudget : ∀ y : EuclideanSpace ℝ (Fin m),|β (Fin.last m) (joinTangentialNormal (y,0))|≤B) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin m),|trace m (compactGradientCombination β W) y|≤B*C := by
  have hzero (j : Fin (m+1)) : ∀ᵐ y : EuclideanSpace ℝ (Fin m),
      j ≠ Fin.last m → trace m (partialDerivCLM j W) y=0 := by
    by_cases hj : j=Fin.last m
    · exact Eventually.of_forall fun y h => (h hj).elim
    · have hz := WeightedCalderon.Extension.halfspace_Hilbert_trace_eq_zero_of_mem_H10 _ (htan j hj)
      have ha : (trace m (partialDerivCLM j W) : EuclideanSpace ℝ (Fin m) → ℝ)=ᵐ[volume] (0 : EuclideanSpace ℝ (Fin m) → ℝ) := by
        rw [hz]
        exact Lp.coeFn_zero ℝ 2 volume
      exact ha.mono fun y hy _ => hy
  filter_upwards [halfspace_trace_compactGradientCombination_ae β W,ae_all_iff.mpr hzero,hnormal]
    with y hy hz hn
  have hsum : (∑ j : Fin (m+1),β j (joinTangentialNormal (y,0))*trace m (partialDerivCLM j W) y)=
      β (Fin.last m) (joinTangentialNormal (y,0))*trace m (partialDerivCLM (Fin.last m) W) y := by
    apply Finset.sum_eq_single (Fin.last m)
    · intro j hj hjlast
      rw [hz j hjlast,mul_zero]
    · simp
  rw [hy,hsum,abs_mul]
  exact mul_le_mul (hbudget y) hn (abs_nonneg _) hB

 theorem exists_actual_chartJacobian_combination_trace_bound {m : ℕ}
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (ξ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (i : Fin (m+1)) :
    ∃ B : ℝ,0 < B ∧ ∀ (C : ℝ)
      (W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1))),
      (∀ j : Fin (m+1),j ≠ Fin.last m → partialDerivCLM j W ∈
        (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule) →
      (∀ᵐ y : EuclideanSpace ℝ (Fin m),|trace m (partialDerivCLM (Fin.last m) W) y|≤C) →
      ∀ᵐ y : EuclideanSpace ℝ (Fin m),
        |trace m (compactGradientCombination (chartCoordinateCutoffTest e he hei ξ i) W) y|≤B*C := by
  let β := chartCoordinateCutoffTest e he hei ξ i
  obtain ⟨B,D,hB,hD,hbound⟩ := smooth_compact_scalar_and_gradient_bounds
    (β (Fin.last m)).toFun (β (Fin.last m)).contDiff (β (Fin.last m)).hasCompactSupport
  refine ⟨B+1,by positivity,?_⟩
  intro C W htan hnormal
  apply compactGradientCombination_trace_bound β W htan C (B+1) (by positivity) hnormal
  intro y
  exact ((hbound (joinTangentialNormal (y,0))).1).trans (by linarith)

end WeightedCalderon.CriticalRegularity
