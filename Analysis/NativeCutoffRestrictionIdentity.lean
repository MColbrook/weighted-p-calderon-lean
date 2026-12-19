module

public import NativePrimitiveRestriction
public import PDE.Elliptic.Regularity.Localization.CutoffEquation.ZeroBoundaryCutoff

/-!
# Actual native cutoff identity and norm domination on an inner open set

The genuine base product formula and eta=1 on the actual inner set
identify the two restricted H1 graphs by proved weak-graph uniqueness.
Restriction is a true contraction, hence the actual inner H1 graph norm
is bounded by the actual outer cutoff graph norm. No derivative-flatness,
coordinate-identification or localization certificate is supplied.
Reuse: pinned native H1 uniqueness, product and restriction CLMs.
New explicit interface: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem native_restricted_cutoff_H1_eq_of_one {n : ℕ}
    {Ω N : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hN : IsOpen N) (hsub : N ⊆ Ω)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ Ω)
    (hone : ∀ x ∈ N,η.toFun x=1) (u : WkpSpaceOn n 1 2 Ω) :
    restrictCLM hN.measurableSet hsub (cutoffH1ToH10 hΩ η hη u : WkpSpaceOn n 1 2 Ω)=
      restrictCLM hN.measurableSet hsub u := by
  apply WkpSpaceOn.ext_of_base_ae hN
  have hCut : (wkpBaseCoordinateCLM (cutoffH1ToH10 hΩ η hη u : WkpSpaceOn n 1 2 Ω) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => η.toFun x*wkpBaseCoordinateCLM u x := cutoffCLM_base_apply_ae η u
  filter_upwards [restrictCLM_apply_ae hN.measurableSet hsub
      (cutoffH1ToH10 hΩ η hη u : WkpSpaceOn n 1 2 Ω) (baseIndex n 1),
    restrictCLM_apply_ae hN.measurableSet hsub u (baseIndex n 1),
    hCut.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
    ae_restrict_mem hN.measurableSet] with x hLeft hRight hCx hx
  change wkpBaseCoordinateCLM (restrictCLM hN.measurableSet hsub (cutoffH1ToH10 hΩ η hη u :
    WkpSpaceOn n 1 2 Ω)) x=wkpBaseCoordinateCLM (restrictCLM hN.measurableSet hsub u) x
  change wkpBaseCoordinateCLM (restrictCLM hN.measurableSet hsub (cutoffH1ToH10 hΩ η hη u :
    WkpSpaceOn n 1 2 Ω)) x=wkpBaseCoordinateCLM (cutoffH1ToH10 hΩ η hη u : WkpSpaceOn n 1 2 Ω) x at hLeft
  change wkpBaseCoordinateCLM (restrictCLM hN.measurableSet hsub u) x=wkpBaseCoordinateCLM u x at hRight
  rw [hLeft,hRight,hCx,hone x hx,one_mul]

theorem native_H1_inner_norm_le_cutoff_norm_of_one {n : ℕ}
    {Ω N : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hN : IsOpen N) (hsub : N ⊆ Ω)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ Ω)
    (hone : ∀ x ∈ N,η.toFun x=1) (u : WkpSpaceOn n 1 2 Ω) :
    ‖restrictCLM hN.measurableSet hsub u‖ ≤ ‖(cutoffH1ToH10 hΩ η hη u : WkpSpaceOn n 1 2 Ω)‖ := by
  rw [← native_restricted_cutoff_H1_eq_of_one hΩ hN hsub η hη hone u]
  exact norm_restrictCLM_apply_le hN.measurableSet hsub _


end WeightedCalderon.CriticalRegularity
