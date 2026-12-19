module

public import ParametricBoundedDerivative
public import MorreyFamilyEvaluation
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Mixed joint regularity of an actual Sobolev-valued smooth family

AI-authored by Codex AI. The spatial derivatives are the
actual adjacent Morrey representatives from the pinned PDEAtlas
HigherOrder.Embedding (Apache-2.0). Parameter derivatives are computed in
the actual Banach norm. The joint first derivative uses the explicit
mixed-error estimate in ParametricBoundedDerivative. The induction below
proves joint regularity on the physical closure times the open parameter set.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.SobolevLift

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff BoundedContinuousFunction Topology

variable {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n r : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {p q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Boundary.C1ExtensionAtlas n Ω]

theorem morreyFamily_joint_contDiffOn_closure
    (hp : (n : ℝ) < p) (hpq : p.HolderConjugate q)
    (A : F →L[ℝ] W^{r,ENNReal.ofReal p}(Ω))
    (Q : Set E) (hQ : IsOpen Q) (k : ℕ)
    (α : List (Fin n)) (hα : α.length + k + 1 ≤ r)
    (u : E → F) (hu : ContDiffOn ℝ ∞ u Q) :
    ContDiffOn ℝ k (fun z : EuclideanSpace ℝ (Fin n) × E =>
      morreySourceDerivativeOperator hp hpq α (by omega) A (u z.2) z.1)
      (closure Ω ×ˢ Q) := by
  induction k generalizing α u with
  | zero =>
      change ContDiffOn ℝ 0 _ _
      rw [contDiffOn_zero]
      exact (morreyFamily_joint_continuousOn hp hpq α (by omega) A Q u hu).mono
        (fun z hz => ⟨mem_univ _, hz.2⟩)
  | succ k ih =>
      let T : F →L[ℝ] (EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :=
        HolderSpace.C0GammaOn.toBoundedContinuousFunctionCLM.comp
          (morreySourceDerivativeOperator hp hpq α (by omega) A)
      let d : EuclideanSpace ℝ (Fin n) × E →
          ((EuclideanSpace ℝ (Fin n) × E) →L[ℝ] ℝ) := fun z =>
        (innerSL ℝ (WithLp.toLp 2 fun i =>
          morreySourceDerivativeOperator hp hpq (α ++ [i]) (by simp; omega)
            A (u z.2) z.1)).coprod
          ((morreySourceDerivativeEvaluation hp hpq α (by omega) A z.1).comp
            (fderiv ℝ u z.2))
      have hd : ContDiffOn ℝ k d (closure Ω ×ˢ Q) := by
        apply contDiffOn_clm_apply.mpr
        intro v
        have hv : ContDiffOn ℝ ∞ (fun y => fderiv ℝ u y v.2) Q :=
          (hu.fderiv_of_isOpen hQ (by simp)).clm_apply contDiffOn_const
        have hpar := ih α (by omega) (fun y => fderiv ℝ u y v.2) hv
        have hvec : ContDiffOn ℝ k
            (fun z : EuclideanSpace ℝ (Fin n) × E => WithLp.toLp 2 fun i =>
              morreySourceDerivativeOperator hp hpq (α ++ [i]) (by simp; omega)
                A (u z.2) z.1) (closure Ω ×ˢ Q) := by
          apply contDiffOn_piLp' 2
          intro i
          exact ih (α ++ [i]) (by simp; omega) u hu
        have hsp := ((innerSL ℝ).contDiff.comp_contDiffOn hvec).clm_apply
          (contDiffOn_const (c := v.1))
        convert! hsp.add hpar using 1
      refine (contDiffOn_succ_iff_hasFDerivWithinAt (n := k) (by simp)).2 ?_
      intro z hz
      refine ⟨closure Ω ×ˢ Q, ?_, by simp, d, ?_, hd⟩
      · simpa [insert_eq_of_mem hz] using
          (self_mem_nhdsWithin : closure Ω ×ˢ Q ∈ 𝓝[closure Ω ×ˢ Q] z)
      · intro w hw
        have hu' : HasFDerivAt u (fderiv ℝ u w.2) w.2 :=
          ((hu.differentiableOn (by simp)) w.2 hw.2).differentiableAt
            (hQ.mem_nhds hw.2) |>.hasFDerivAt
        have hTu : HasFDerivAt (fun y => T (u y)) (T.comp (fderiv ℝ u w.2)) w.2 :=
          T.hasFDerivAt.comp w.2 hu'
        have hsp := finiteMorreyDerivativeRepresentativeOn_hasFDerivWithinAt_closure
          hp hpq α (by omega) (A (u w.2)) hw.1
        convert! Parametric.boundedFamily_hasFDerivWithinAt
          (Q := Q) hTu hsp using 1 <;> first | rfl | (ext v; rfl)


end WeightedCalderon.SobolevLift
end
