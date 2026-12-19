module

public import NativeSuperlevelRestriction
public import NativePositiveMatrixEnergy

/-!
# Actual native restrictions preserve lower bounds, positivity and level measures

The true native scalar and matrix restrictions preserve lower bounds,
a.e. symmetry and pointwise positive semidefiniteness. Arbitrary literal
scalar-predicate measures, in particular lower superlevels, are identified
with the true ambient restricted measure. These are exact native graph
facts for the positive-strip nested-ball iteration.
Author: Codex AI; reuse pinned native restriction
representatives, real measure congruence and bounded matrix definitions.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem native_restricted_lower_bound {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} (hV : MeasurableSet V) (hsub : V ⊆ Ω)
    (u : WkpSpaceOn n 1 2 Ω) (H : ℝ)
    (hlower : ∀ᵐ x ∂domainMeasure n Ω, H ≤ wkpBaseCoordinateCLM u x) :
    ∀ᵐ x ∂domainMeasure n V,
      H ≤ wkpBaseCoordinateCLM (restrictCLM hV hsub u) x := by
  filter_upwards [restrictCLM_apply_ae hV hsub u (baseIndex n 1),
    hlower.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))] with x hx hux
  exact hux.trans_eq hx.symm

theorem native_restricted_matrix_symmetric {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} (hsub : V ⊆ Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (hA : AESymmetricCoefficient A) :
    AESymmetricCoefficient (fun i j => restrictDerivLp hsub (A i j)) := by
  intro i j
  filter_upwards [restrictDerivLp_apply_ae hsub (A i j),restrictDerivLp_apply_ae hsub (A j i),
    (hA i j).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))] with x hx hy hxy
  exact hx.trans (hxy.trans hy.symm)

theorem native_restricted_matrix_positive {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} (hsub : V ⊆ Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (hA : AEPositiveSemidefiniteCoefficient A) :
    AEPositiveSemidefiniteCoefficient (fun i j => restrictDerivLp hsub (A i j)) := by
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => restrictDerivLp_apply_ae hsub (A i j))),
    hA.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))] with x hx hAx
  intro ξ
  simpa only [hx] using hAx ξ

theorem native_restricted_base_predicate_real_measure {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} (hV : MeasurableSet V) (hsub : V ⊆ Ω)
    (u : WkpSpaceOn n 1 2 Ω) (P : ℝ → Prop) (O : Set (EuclideanSpace ℝ (Fin n))) :
    (domainMeasure n V).real (O ∩ {x | P (wkpBaseCoordinateCLM (restrictCLM hV hsub u) x)}) =
      volume.real (V ∩ O ∩ {x | P (wkpBaseCoordinateCLM u x)}) := by
  have hset : (O ∩ {x | P (wkpBaseCoordinateCLM (restrictCLM hV hsub u) x)}) =ᵐ[domainMeasure n V]
      (O ∩ {x | P (wkpBaseCoordinateCLM u x)}) := by
    filter_upwards [restrictCLM_apply_ae hV hsub u (baseIndex n 1)] with x hx
    change wkpBaseCoordinateCLM (restrictCLM hV hsub u) x=wkpBaseCoordinateCLM u x at hx
    simp only [mem_inter_iff,mem_setOf_eq,hx]
  have heq := congrArg ENNReal.toReal (measure_congr hset)
  change ((volume.restrict V) _).toReal = _ at heq ⊢
  rw [heq,Measure.restrict_apply' hV]
  congr 1
  congr 1
  ext x
  simp only [mem_inter_iff,mem_setOf_eq]
  tauto


end WeightedCalderon.CriticalRegularity
