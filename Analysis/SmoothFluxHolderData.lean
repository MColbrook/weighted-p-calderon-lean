module

public import NoncriticalAutonomousModel
public import PDE.Elliptic.Regularity.Interior.Schauder.HigherOrder.HolderCalculus
public import PDE.Elliptic.Regularity.Quasilinear.Interior.HigherOrder.Bootstrap.LocalData

/-!
# Actual Holder coefficients and divergence loads on a compact gradient range

The true finite state (x,v,Dv) inherits the actual gradient Holder exponent
on each compact convex window. Smooth dependence of the actual weighted
flux Jacobian and its literal divergence load preserves that exponent on
the compact state image. Genuine finite-family constants are constructed.
No coefficient Holder certificate or derivative of an unknown gradient is
assumed. This discharges the real data hypotheses of the first-field
Schauder seed from the already proved original C1,alpha regularity.
Reuse: PDEAtlas Team Apache-2.0 compact Holder composition and finite
constants, plus the actual project state projections. New assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric PDE SobolevSpace
open WeightedCalderon.NonlinearRegularity
open PDE.Elliptic.Regularity.Schauder PDE.Elliptic.Regularity.Quasilinear.Bootstrap
open scoped ENNReal NNReal InnerProductSpace ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

def smoothFluxStateCoefficient {n : ℕ}
    (J : E n → E n) (γ : E n → ℝ) (i j : Fin n) (z : StateIndex n → ℝ) : ℝ :=
  γ (statePosition z)*fderiv ℝ J (stateGradient z) (EuclideanSpace.single j 1) i

def smoothFluxStateDivergenceLoad {n : ℕ}
    (J : E n → E n) (γ : E n → ℝ) (k i : Fin n) (z : StateIndex n → ℝ) : ℝ :=
  -(PDE.partialDeriv k γ) (statePosition z)*J (stateGradient z) i

theorem smoothFluxStateCoefficient_contDiff {n : ℕ}
    (J : E n → E n) (hJ : ContDiff ℝ (⊤ : ℕ∞) J)
    (γ : E n → ℝ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (i j : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothFluxStateCoefficient J γ i j) := by
  have hD : ContDiff ℝ (⊤ : ℕ∞) (fun z : StateIndex n → ℝ => fderiv ℝ J (stateGradient z)) :=
    (hJ.fderiv_right (by simp)).comp (stateGradient (n := n)).contDiff
  exact (hγ.comp (statePosition (n := n)).contDiff).mul
    ((EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff.comp (hD.clm_apply contDiff_const))

theorem smoothFluxStateDivergenceLoad_contDiff {n : ℕ}
    (J : E n → E n) (hJ : ContDiff ℝ (⊤ : ℕ∞) J)
    (γ : E n → ℝ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (k i : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothFluxStateDivergenceLoad J γ k i) := by
  exact (((contDiff_partial_weight γ hγ k).comp (statePosition (n := n)).contDiff).neg).mul
    ((EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff.comp (hJ.comp (stateGradient (n := n)).contDiff))

theorem exists_actual_noncriticalState_holder {n : ℕ}
    {K : Set (E n)} (hK : IsCompact K) (hKconv : Convex ℝ K)
    (v : E n → ℝ) (hv : ContDiffOn ℝ 1 v K)
    (C β : ℝ≥0) (hβ : 0 < β) (hβ1 : β ≤ 1) (hgrad : HolderOnWith C β (gradient v) K) :
    ∃ B : ℝ≥0,HolderOnWith B β (noncriticalState v) K := by
  apply exists_holder_pi
  intro l
  cases l with
  | inl i =>
    exact exists_holderOnWith_of_contDiffOn hK hKconv
      (show ContDiffOn ℝ 1 (fun x : E n => x i) K from
        (EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff.contDiffOn) hβ1
  | inr l =>
    cases l with
    | inl _ => exact exists_holderOnWith_of_contDiffOn hK hKconv hv hβ1
    | inr i =>
      obtain ⟨B,hB⟩ := exists_holderOnWith_comp_of_contDiff hK (hgrad.continuousOn hβ) hgrad
        (show ContDiff ℝ 1 (EuclideanSpace.proj i : E n →L[ℝ] ℝ) from (EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff)
      refine ⟨B,?_⟩
      change HolderOnWith B β (fun x => gradient v x i) K at hB
      change HolderOnWith B β (PDE.partialDeriv i v) K
      simpa only [PDE.gradient_apply_eq_partialDeriv] using! hB

theorem exists_actual_smooth_flux_holder_data {n : ℕ}
    {K : Set (E n)} (hK : IsCompact K) (hKconv : Convex ℝ K)
    (v : E n → ℝ) (hv : ContDiffOn ℝ 1 v K)
    (C β : ℝ≥0) (hβ : 0 < β) (hβ1 : β ≤ 1) (hgrad : HolderOnWith C β (gradient v) K)
    (J : E n → E n) (hJ : ContDiff ℝ (⊤ : ℕ∞) J)
    (γ : E n → ℝ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) :
    ∃ KA KF : ℝ≥0,
      (∀ i j,HolderOnWith KA β (fun x => γ x*fderiv ℝ J (gradient v x) (EuclideanSpace.single j 1) i) K) ∧
      ∀ k i,HolderOnWith KF β (fun x => -(PDE.partialDeriv k γ x)*J (gradient v x) i) K := by
  obtain ⟨B,hState⟩ := exists_actual_noncriticalState_holder hK hKconv v hv C β hβ hβ1 hgrad
  have hContinuous := hState.continuousOn hβ
  obtain ⟨KA,hA⟩ := exists_common_holder_constant (fun ij : Fin n × Fin n =>
    exists_holderOnWith_comp_of_contDiff hK hContinuous hState
      ((smoothFluxStateCoefficient_contDiff J hJ γ hγ ij.1 ij.2).of_le (by simp)))
  obtain ⟨KF,hF⟩ := exists_common_holder_constant (fun ki : Fin n × Fin n =>
    exists_holderOnWith_comp_of_contDiff hK hContinuous hState
      ((smoothFluxStateDivergenceLoad_contDiff J hJ γ hγ ki.1 ki.2).of_le (by simp)))
  refine ⟨KA,KF,?_,?_⟩
  · intro i j
    simpa only [Function.comp_def,smoothFluxStateCoefficient,statePosition_noncriticalState,
      stateGradient_noncriticalState] using! hA (i,j)
  · intro k i
    simpa only [Function.comp_def,smoothFluxStateDivergenceLoad,statePosition_noncriticalState,
      stateGradient_noncriticalState] using! hF (k,i)


end WeightedCalderon.CriticalRegularity
