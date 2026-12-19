module
public import FullHolderSmoothNoncriticalBackground
public import ActualSmoothDomainGlobalSPDModel
public import PDE.FDeriv.Operators
/-! The actual globally smooth SPD coefficient field constructs its full
closed-domain big-Holder scalar readings, including literal row-coordinate
derivatives. All Holder membership is derived from genuine smoothness near
the compact closure; no coefficient Holder certificate is supplied.
Codex AI; Native's full Holder carrier/compact smooth reading, Mathlib
Frechet differentiation and genuine source-domain compactness are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open WeightedCalderon.WeakProblem
open scoped NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem exists_actual_smooth_holder_matrix_readings
    {n : ℕ} (D : SmoothBoundedDomain n)
    (G : CalderonN.MetricField n) (hG : CalderonN.SmoothMetric univ G)
    (γ : ℝ≥0) (hγ0 : 0<γ) (hγ1 : γ<1) :
    ∃ (Ar dAr : Fin n→Fin n→
        HolderScalar (closure (D.carrier : Set (Space n))) (γ : ℝ)),
      (∀ (i j : Fin n) (x : closure (D.carrier : Set (Space n))),
        holderScalarValue (closure (D.carrier : Set (Space n))) (Ar i j) x=G x i j) ∧
      ∀ (i j : Fin n) (x : closure (D.carrier : Set (Space n))),
        holderScalarValue (closure (D.carrier : Set (Space n))) (dAr i j) x=
          PDE.partialDeriv i (fun y => G y i j) x := by
  classical
  have hα0 : 0≤(γ : ℝ) := by exact_mod_cast hγ0.le
  have hα1 : (γ : ℝ)≤1 := by exact_mod_cast hγ1.le
  have hEntry (i j : Fin n) :
      ∃ f : HolderScalar (closure (D.carrier : Set (Space n))) (γ : ℝ),
        ∀ x : closure (D.carrier : Set (Space n)),
          holderScalarValue (closure (D.carrier : Set (Space n))) f x=G x i j :=
    exists_holderScalar_of_smooth_near_compact
      (closure (D.carrier : Set (Space n))) univ D.bounded.isCompact_closure
      isOpen_univ (subset_univ _) (γ : ℝ) hα0 hα1 (fun x => G x i j) (hG.1 i j)
  have hDerivative (i j : Fin n) :
      ContDiff ℝ ∞ (PDE.partialDeriv i (fun y => G y i j)) := by
    let B : (Space n→L[ℝ] ℝ)→L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
    exact B.contDiff.comp
      ((contDiffOn_univ.mp (hG.1 i j)).fderiv_right (m := ∞) (by simp))
  have hDerivativeEntry (i j : Fin n) :
      ∃ f : HolderScalar (closure (D.carrier : Set (Space n))) (γ : ℝ),
        ∀ x : closure (D.carrier : Set (Space n)),
          holderScalarValue (closure (D.carrier : Set (Space n))) f x=
            PDE.partialDeriv i (fun y => G y i j) x :=
    exists_holderScalar_of_smooth_near_compact
      (closure (D.carrier : Set (Space n))) univ D.bounded.isCompact_closure
      isOpen_univ (subset_univ _) (γ : ℝ) hα0 hα1
      (PDE.partialDeriv i (fun y => G y i j)) (hDerivative i j).contDiffOn
  choose Ar hAr using hEntry
  choose dAr hdAr using hDerivativeEntry
  exact ⟨Ar,dAr,hAr,hdAr⟩

end WeightedCalderon.HolderBanach
end
