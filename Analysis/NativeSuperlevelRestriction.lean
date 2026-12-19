module

public import NativeSuperlevelHeight
public import PDE.Elliptic.Regularity.Coefficients.Restriction
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.Cutoffs
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.BallGeometry

/-!
# Actual restriction preserves native positive-level matching and measures

The actual native restriction maps preserve the literal scalar state,
its upper bound and the true positive-level coefficient agreement. Real
superlevel measures are identified with the ambient restricted measures.
These are exact graph/representative identities used to construct the
nested-ball iteration; no recurrence is postulated.
Author: Codex AI; reuse pinned PDEAtlas actual
restriction and native constant/positive-part identities.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem native_shifted_base_ae {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (k : ℝ) :
    (wkpBaseCoordinateCLM (u-wkpConstant k) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n V] fun x => wkpBaseCoordinateCLM u x-k := by
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (wkpBaseCoordinateCLM u) (wkpBaseCoordinateCLM (wkpConstant k)),
    wkpConstant_base_ae (n := n) (p := 2) (Ω := V) k] with x hx hk
  exact hx.trans (congrArg (wkpBaseCoordinateCLM u x - ·) hk)

theorem native_restricted_upper_bound {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} (hV : MeasurableSet V) (hsub : V ⊆ Ω)
    (u : WkpSpaceOn n 1 2 Ω) (H : ℝ)
    (hupper : ∀ᵐ x ∂domainMeasure n Ω, wkpBaseCoordinateCLM u x ≤ H) :
    ∀ᵐ x ∂domainMeasure n V,
      wkpBaseCoordinateCLM (restrictCLM hV hsub u) x ≤ H := by
  filter_upwards [restrictCLM_apply_ae hV hsub u (baseIndex n 1),
    hupper.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))] with x hx hux
  exact hx.trans_le hux

theorem native_restricted_coefficient_match {n : ℕ} [Fact (0 < n)]
    {Ω V : Set (EuclideanSpace ℝ (Fin n))}
    [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (hsub : V ⊆ Ω) (u : WkpSpaceOn n 1 2 Ω) (k : ℝ)
    (A B : Fin n → Fin n → DerivLp n ∞ Ω)
    (hmatch : ∀ i j, ∀ᵐ x ∂domainMeasure n Ω,
      0 < wkpBaseCoordinateCLM (u-wkpConstant k) x → A i j x=B i j x) :
    ∀ i j, ∀ᵐ x ∂domainMeasure n V,
      0 < wkpBaseCoordinateCLM (restrictCLM hV.isOpen.measurableSet hsub u-wkpConstant k) x →
        restrictDerivLp hsub (A i j) x=restrictDerivLp hsub (B i j) x := by
  intro i j
  filter_upwards [restrictDerivLp_apply_ae hsub (A i j),restrictDerivLp_apply_ae hsub (B i j),
    restrictCLM_apply_ae hV.isOpen.measurableSet hsub u (baseIndex n 1),
    native_shifted_base_ae (restrictCLM hV.isOpen.measurableSet hsub u) k,
    (native_shifted_base_ae u k).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
    (hmatch i j).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))]
    with x hAx hBx hux hshiftV hshiftΩ hm hpos
  change wkpBaseCoordinateCLM (restrictCLM hV.isOpen.measurableSet hsub u) x =
    wkpBaseCoordinateCLM u x at hux
  have hposΩ : 0 < wkpBaseCoordinateCLM (u-wkpConstant k) x := by
    rw [hshiftΩ,← hux]
    rwa [hshiftV] at hpos
  exact hAx.trans ((hm hposΩ).trans hBx.symm)

theorem native_restricted_superlevel_real_measure {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} (hV : MeasurableSet V) (hsub : V ⊆ Ω)
    (u : WkpSpaceOn n 1 2 Ω) (k : ℝ) (O : Set (EuclideanSpace ℝ (Fin n))) :
    (domainMeasure n V).real (O ∩ {x | k < wkpBaseCoordinateCLM (restrictCLM hV hsub u) x}) =
      volume.real (V ∩ O ∩ {x | k < wkpBaseCoordinateCLM u x}) := by
  have hset : (O ∩ {x | k < wkpBaseCoordinateCLM (restrictCLM hV hsub u) x}) =ᵐ[domainMeasure n V]
      (O ∩ {x | k < wkpBaseCoordinateCLM u x}) := by
    filter_upwards [restrictCLM_apply_ae hV hsub u (baseIndex n 1)] with x hx
    change wkpBaseCoordinateCLM (restrictCLM hV hsub u) x = wkpBaseCoordinateCLM u x at hx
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
