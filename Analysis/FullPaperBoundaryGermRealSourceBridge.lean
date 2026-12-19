module
public import FullPaperBoundaryDNGermSourceBridge
/-! Exact real-exponent source germ, preserving the original smooth datum.
This is only the proven identity of actual full norm topologies and trace-dual
functionals; no variation/uniqueness assumption is added. Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set WeightedCalderon WeightedCalderon.CriticalRegularity
open scoped ContDiff NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1≤ENNReal.ofReal p)]

theorem sameFullC2DNGermAt_real_smooth_iff_source
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1<p)
    (α : ℝ) (hα0 : 0<α) (hα1 : α<1)
    (γ1 γ2 : Space (m+1) → ℝ)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (F : Space (m+1) → ℝ) (hF : ContDiff ℝ ∞ F) :
    SameFullC2DNGermAt D p (Real.toNNReal α) γ1 γ2
      (fun P : frontier (D.carrier : Set (Space (m+1))) => F P) ↔
      ∃ V : Set (WeakProblem.SourceBoundaryC2Holder (toSourceDomain D) α),
        IsOpen V ∧
        WeakProblem.sourceBoundaryC2OfSmoothAmbient (toSourceDomain D) α
          hα0 hα1 F hF∈V ∧
        ∀ f∈V,
          WeakProblem.nonlinearDN (toSourceDomain D) hn hp γ1 hγ1
            (WeakProblem.sourceBoundaryC2NativeDatum (toSourceDomain D) hp α f)=
          WeakProblem.nonlinearDN (toSourceDomain D) hn hp γ2 hγ2
            (WeakProblem.sourceBoundaryC2NativeDatum (toSourceDomain D) hp α f) := by
  have ha := WeakProblem.source_boundary_holder_alpha_le_one α hα0 hα1
  have h := sameFullC2DNGermAt_iff_native D hn hp (Real.toNNReal α) ha γ1 γ2 hγ1 hγ2
    (fullBoundaryC2OfSmoothAmbient D (Real.toNNReal α) ha F hF)
  convert h using 1 <;> rfl

theorem sameFullC2DNGermAt_smooth_iff_source
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1<p)
    (a : ℝ≥0) (ha0 : 0<a) (ha1 : a<1)
    (γ1 γ2 : Space (m+1) → ℝ)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (F : Space (m+1) → ℝ) (hF : ContDiff ℝ ∞ F) :
    SameFullC2DNGermAt D p a γ1 γ2
      (fun P : frontier (D.carrier : Set (Space (m+1))) => F P) ↔
      ∃ V : Set (WeakProblem.SourceBoundaryC2Holder (toSourceDomain D) (a : ℝ)),
        IsOpen V ∧
        WeakProblem.sourceBoundaryC2OfSmoothAmbient (toSourceDomain D) (a : ℝ)
          (by exact_mod_cast ha0) (by exact_mod_cast ha1) F hF∈V ∧
        ∀ f∈V,
          WeakProblem.nonlinearDN (toSourceDomain D) hn hp γ1 hγ1
            (WeakProblem.sourceBoundaryC2NativeDatum (toSourceDomain D) hp (a : ℝ) f)=
          WeakProblem.nonlinearDN (toSourceDomain D) hn hp γ2 hγ2
            (WeakProblem.sourceBoundaryC2NativeDatum (toSourceDomain D) hp (a : ℝ) f) := by
  have h := sameFullC2DNGermAt_real_smooth_iff_source D hn hp (a : ℝ)
    (by exact_mod_cast ha0) (by exact_mod_cast ha1) γ1 γ2 hγ1 hγ2 F hF
  simpa only [Real.toNNReal_coe] using h

end PalomarPaper
