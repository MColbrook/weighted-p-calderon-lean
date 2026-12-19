module

public import CappedForcingDerivative
public import PDE.Spaces.Sobolev.Localization.Cutoff.Coordinates
public import SourceExtension

/-!
# Actual smooth multiplication on a bounded open native H1 domain

A genuine compact cutoff equal to one near the compact domain closure
constructs a global compact smooth coefficient. The actual native compact
multiplier and its true weak Leibniz rule therefore apply to any smooth
ambient coefficient, with no supplied Sobolev multiplier graph or bounds.
All identities retain the original coefficient and its actual derivatives
on the stated domain. No regularity is assumed of the H1 unknown.
Reuse: PDEAtlas Team Apache-2.0 native compact multiplication and genuine
weak product rule; Mathlib compact cutoff and eventual derivative equality.
New bounded-domain assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem exists_actual_native_H10_smooth_multiplier_on_bounded {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (a : EuclideanSpace ℝ (Fin n) → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (U : Wkp0SpaceOn n 1 2 Ω) :
    ∃ V : Wkp0SpaceOn n 1 2 Ω,
      (wkpBaseCoordinateCLM (V : WkpSpaceOn n 1 2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n Ω] (fun x => a x*wkpBaseCoordinateCLM (U : WkpSpaceOn n 1 2 Ω) x) ∧
      ∀ k : Fin n,(wkpCoordinateCLM (singleDerivIndex n k) (V : WkpSpaceOn n 1 2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n Ω] fun x =>
          PDE.partialDeriv k a x*wkpBaseCoordinateCLM (U : WkpSpaceOn n 1 2 Ω) x+
            a x*wkpCoordinateCLM (singleDerivIndex n k) (U : WkpSpaceOn n 1 2 Ω) x := by
  obtain ⟨χ,O,hχ,hχc,_,hO,hKO,_,hone,_⟩ := Extension.exists_cutoff_one_near_compact
    (closure Ω) Set.univ hΩb.isCompact_closure isOpen_univ (subset_univ _)
  let A : EuclideanSpace ℝ (Fin n) → ℝ := χ*a
  have hA : ContDiff ℝ (⊤ : ℕ∞) A := hχ.mul ha
  have hAc : HasCompactSupport A := hχc.mul_right
  have hAEq (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω) : A =ᶠ[𝓝 x] a := by
    filter_upwards [hO.mem_nhds (hKO (subset_closure hx))] with y hy
    change χ y*a y=a y
    rw [hone hy,one_mul]
  have hValue (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω) : A x=a x :=
    (hAEq x hx).eq_of_nhds
  have hDerivative (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω) :
      PDE.partialDeriv k A x=PDE.partialDeriv k a x := by
    change fderiv ℝ A x (EuclideanSpace.single k 1)=fderiv ℝ a x (EuclideanSpace.single k 1)
    rw [(hAEq x hx).fderiv_eq]
  let η : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤ := ⟨A,hA,hAc,subset_univ _⟩
  let V : Wkp0SpaceOn n 1 2 Ω := cutoffH10 hΩ η U
  refine ⟨V,?_,?_⟩
  · filter_upwards [cutoffCLM_base_apply_ae η (U : WkpSpaceOn n 1 2 Ω),
      ae_restrict_mem hΩ.measurableSet] with x hx hmem
    change wkpBaseCoordinateCLM (V : WkpSpaceOn n 1 2 Ω) x =
      A x*wkpBaseCoordinateCLM (U : WkpSpaceOn n 1 2 Ω) x at hx
    exact hx.trans (congrArg (fun r : ℝ => r*wkpBaseCoordinateCLM (U : WkpSpaceOn n 1 2 Ω) x) (hValue x hmem))
  · intro k
    filter_upwards [cutoffCLM_singleDeriv_apply_ae η (U : WkpSpaceOn n 1 2 Ω) k,
      ae_restrict_mem hΩ.measurableSet] with x hx hmem
    change wkpCoordinateCLM (singleDerivIndex n k) (V : WkpSpaceOn n 1 2 Ω) x =
      A x*wkpCoordinateCLM (singleDerivIndex n k) (U : WkpSpaceOn n 1 2 Ω) x+
        PDE.partialDeriv k A x*wkpBaseCoordinateCLM (U : WkpSpaceOn n 1 2 Ω) x at hx
    simpa only [hValue x hmem,hDerivative k x hmem,add_comm] using! hx

end WeightedCalderon.CriticalRegularity
