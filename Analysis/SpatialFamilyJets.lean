module

public import CompactFamilySmooth
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! True joint smoothness of every spatial Frechet derivative of an actual
jointly smooth family. The proof differentiates the real spatial slice and
uses the actual multilinear curry equivalence at each order.
AI-author Codex AI; Mathlib's higher derivative identities
and calculus (Apache-2.0) are reused. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[expose] public section
noncomputable section

namespace WeightedCalderon.Parametric

open scoped ContDiff

variable {P X G : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem contDiff_spatial_iteratedFDeriv
    (F : P × X → G) (hF : ContDiff ℝ ∞ F) (j : ℕ) :
    ContDiff ℝ ∞ (fun z : P × X =>
      iteratedFDeriv ℝ j (fun x => F (z.1,x)) z.2) := by
  induction j with
  | zero =>
      simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def] using
        (continuousMultilinearCurryFin0 ℝ X G).symm.contDiff.comp hF
  | succ j ih =>
      have hH : ContDiff ℝ ∞ (fun w : (P × X) × X =>
          iteratedFDeriv ℝ j (fun x => F (w.1.1,x)) w.2) :=
        ih.comp (contDiff_fst.fst.prodMk contDiff_snd)
      have hd : ContDiff ℝ ∞ (fun z : P × X =>
          fderiv ℝ (fun x : X =>
            iteratedFDeriv ℝ j (fun t => F (z.1,t)) x) z.2) :=
        hH.fderiv contDiff_snd (by simp)
      simpa only [iteratedFDeriv_succ_eq_comp_left,Function.comp_def] using
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => X) G).symm.contDiff.comp hd


end WeightedCalderon.Parametric
end
