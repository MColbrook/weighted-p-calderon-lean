module
public import ActualNativeClosedScalarJet
import Mathlib.Tactic
/-! Local actual H2 graph readings have the SAME genuine classical gradient
derivatives on the actual open room. Only native H1 restriction of the
true first-derivative family is used; no local H2/derivative certificate
is supplied. Codex AI; Root's closed-reading theorem and PDEAtlas native
restriction/base/coordinate identities reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_native_local_H2_gradient_classical
    {n : ℕ} {Ω S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsOpen S) (hSΩ : S⊆Ω) (W : WkpSpaceOn n 2 2 Ω)
    (G : Fin n→EuclideanSpace ℝ (Fin n)→ℝ)
    (H : Fin n→Fin n→EuclideanSpace ℝ (Fin n)→ℝ)
    (hGC : ∀ i,ContinuousOn (G i) (closure S))
    (hHC : ∀ i j,ContinuousOn (H i j) (closure S))
    (hG : ∀ i,G i =ᵐ[domainMeasure n S]
      wkpCoordinateCLM (singleDerivIndex n i) (lowerOrderCLM (by omega : 1≤2) W))
    (hH : ∀ i j,H i j =ᵐ[domainMeasure n S]
      wkpCoordinateCLM (singleDerivIndex n j) (h2FirstDerivativeFamily W i)) :
    ∀ i,ContDiffOn ℝ 1 (G i) S ∧ ∀ x∈S,HasFDerivAt (G i)
      (∑ j,H i j x • (EuclideanSpace.proj j :
        EuclideanSpace ℝ (Fin n)→L[ℝ] ℝ)) x := by
  intro i
  let Ti := h2FirstDerivativeFamily W i
  let T : H1SpaceOn n S := restrictCLM hS.measurableSet hSΩ Ti
  have hBase : G i =ᵐ[domainMeasure n S] wkpBaseCoordinateCLM T := by
    have hr := restrictCLM_apply_ae hS.measurableSet hSΩ Ti (baseIndex n 1)
    have hg : G i =ᵐ[domainMeasure n S] wkpBaseCoordinateCLM Ti := by
      simpa only [Ti,h2FirstDerivativeFamily_base] using! hG i
    exact hg.trans hr.symm
  have hGrad (j : Fin n) : H i j =ᵐ[domainMeasure n S]
      wkpCoordinateCLM (singleDerivIndex n j) T := by
    have hr := restrictCLM_apply_ae hS.measurableSet hSΩ Ti (singleDerivIndex n j)
    exact (hH i j).trans hr.symm
  exact actual_native_H1_classical_of_closed_readings hS T (G i) (H i)
    (hGC i) (hHC i) hBase hGrad
end WeightedCalderon.CriticalRegularity
