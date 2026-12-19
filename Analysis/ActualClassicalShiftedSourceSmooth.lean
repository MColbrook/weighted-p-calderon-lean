module
public import ActualChartSourceHolder
public import ActualLocalNativeSmoothDatumShift
/-! The original logarithmically unweighted and datum-shifted scalar forcing is
a genuine smooth function of position and the original gradient. Its sign is
+Db dot J(Du) + div J(Df0), and no derivative of the unknown gradient is supplied.
The actual flat source keeps abs det D(E inverse) and the same Holder exponent.
Reuse: attributed PDEAtlas partial derivatives, project unweighting/datum shift
and Mathlib inner-product calculus; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric SobolevSpace.GraphSpace.BoundaryRegularity
open scoped NNReal InnerProductSpace ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

private theorem source_gradient_smooth {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gradient f) := by
  have hR : ContDiff ℝ ∞ (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv.contDiff
  exact hR.comp (hf.fderiv_right (m := ∞) (by simp))

def actualClassicalShiftedSource {n : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b f0 : EuclideanSpace ℝ (Fin n) → ℝ)
    (xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪J xz.2,gradient b xz.1⟫_ℝ+
    ∑ i : Fin n,fderiv ℝ J (gradient f0 xz.1)
      (gradient (PDE.partialDeriv i f0) xz.1) i

theorem actual_classical_shifted_source_smooth {n : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b f0 : EuclideanSpace ℝ (Fin n) → ℝ)
    (hJ : ContDiff ℝ ∞ J) (hb : ContDiff ℝ ∞ b) (hf0 : ContDiff ℝ ∞ f0) :
    ContDiff ℝ ∞ (actualClassicalShiftedSource J b f0) := by
  have hDb : ContDiff ℝ ∞ (gradient b) := source_gradient_smooth b hb
  have hDf : ContDiff ℝ ∞ (gradient f0) := source_gradient_smooth f0 hf0
  have hDJ : ContDiff ℝ ∞ (fderiv ℝ J) := hJ.fderiv_right (by simp)
  have hTerm : ∀ i : Fin n,ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) =>
      fderiv ℝ J (gradient f0 x) (gradient (PDE.partialDeriv i f0) x) i) := by
    intro i
    have hPartial : ContDiff ℝ ∞ (PDE.partialDeriv i f0) := by
      simpa only [PDE.iteratedPartialDeriv] using PDE.contDiff_top_iteratedPartialDeriv hf0 [i]
    have hHessian : ContDiff ℝ ∞ (gradient (PDE.partialDeriv i f0)) :=
      source_gradient_smooth (PDE.partialDeriv i f0) hPartial
    fun_prop
  unfold actualClassicalShiftedSource
  apply ContDiff.add
  · exact (hJ.comp contDiff_snd).inner ℝ (hDb.comp contDiff_fst)
  · apply ContDiff.sum
    intro i hi
    exact (hTerm i).comp contDiff_fst

theorem exists_actual_classical_shifted_chart_source_holder {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ ∞ (fun x => E x))
    (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b f0 : EuclideanSpace ℝ (Fin n) → ℝ)
    (hJ : ContDiff ℝ ∞ J) (hb : ContDiff ℝ ∞ b) (hf0 : ContDiff ℝ ∞ f0)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : ContDiff ℝ 1 u)
    (Cu β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hDu : HolderWith Cu β (fderiv ℝ u))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S)
    (hConv : Convex ℝ S) (hST : S ⊆ E.target) :
    ∃ C : ℝ≥0,HolderOnWith C β (fun y =>
      inverseChartJacobianWeight E y*
        actualClassicalShiftedSource J b f0 (E.symm y,gradient u (E.symm y))) S := by
  exact exists_actual_chart_position_gradient_source_holder E hE hEi u hu Cu β
    hβ0 hβ1 hDu (actualClassicalShiftedSource J b f0)
    ((actual_classical_shifted_source_smooth J b f0 hJ hb hf0).of_le (by simp))
    hS hConv hST

end WeightedCalderon.CriticalRegularity
