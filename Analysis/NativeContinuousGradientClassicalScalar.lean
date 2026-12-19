module
public import PDE.Elliptic.Regularity.Interior.Schauder.Variable.Classical
public import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic

/-! A true continuous scalar representative and true continuous native weak
rows give the ACTUAL Frechet derivative and C1 regularity of that scalar.
Only AE representative identities are assumed; differentiability is derived
from the pinned weak-to-classical mollifier theorem. The separate Tietze
helper extends actual real fields on a closed set and makes no gradient or
scalar extension assertion. Mathlib/PDEAtlas Apache-2.0 reused with attribution.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_continuous_real_extension
    {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (S : Set X) (hS : IsClosed S) (f : X → ℝ) (hf : ContinuousOn f S) :
    ∃ g : X → ℝ,Continuous g ∧ EqOn g f S := by
  let fS : C(S,ℝ) := ⟨fun x => f x,hf.restrict⟩
  obtain ⟨g,hg⟩ := fS.exists_restrict_eq hS
  refine ⟨g,g.continuous,?_⟩
  intro x hx
  exact congrArg (fun h : C(S,ℝ) => h ⟨x,hx⟩) hg

theorem actual_native_scalar_classical_of_continuous_representatives
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (U : H1SpaceOn n Ω)
    (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hv : Continuous v) (hG : ∀ i,Continuous (G i))
    (hRep : v =ᵐ[domainMeasure n Ω] wkpBaseCoordinateCLM U)
    (hGrad : ∀ i,G i =ᵐ[domainMeasure n Ω] wkpCoordinateCLM (singleDerivIndex n i) U) :
    ContDiffOn ℝ 1 v Ω ∧
      ∀ x ∈ Ω,HasFDerivAt v (innerSL ℝ (WithLp.toLp 2 (fun i => G i x))) x := by
  have hWeak (i : Fin n) : HasWeakDerivativeOn Ω [i] v (G i) := by
    have hw : HasWeakDerivativeOn Ω [i] (wkpBaseCoordinateCLM U)
        (wkpCoordinateCLM (singleDerivIndex n i) U) := by
      simpa only [singleDerivIndex_toList,wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply] using
        U.property (singleDerivIndex n i)
    exact hw.congr_ae hRep.symm (hGrad i).symm
  refine ⟨?_,fun x hx =>
    Approximation.hasFDerivAt_of_continuous_weakPartialDerivativesOn hΩ hv hG hWeak hx⟩
  simpa only [Nat.cast_zero,zero_add] using
    Approximation.contDiffOn_succ_of_continuous_weakPartialDerivativesOn 0 hΩ hv hG
      (fun i => contDiffOn_zero.mpr (hG i).continuousOn) hWeak

end WeightedCalderon.CriticalRegularity
