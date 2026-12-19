module
public import ActualCommonSobolevScaledOperator
public import PDE.Spaces.Sobolev.Extension.HigherOrder.Cutoff
/-! Fixed smooth cutoff multiplication is uniformly bounded in the
literal full local Hh graph norm, at every finite order INCLUDING0.
Actual native higher-order product construction supplies a bounded
operator at every lower order with the SAME L2 base map. The uniform
scaled constant is derived; no multiplier norm certificate is an input.
Codex AI; pinned native weak Leibniz/closed
graph construction is reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Friedrichs
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.CompactSupportLocalization
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def actual_order_cutoffCLM {n : ℕ} (Ω : Set (ℝ^n)) (hΩ : IsOpen Ω)
    (ψ : NativeTest n) (k : ℕ) :
    WkpSpaceOn n k 2 Ω →L[ℝ] WkpSpaceOn n k 2 Ω :=
  (SobolevSpace.Extension.HigherOrder.relativeCutoffCLM
    (n:=n) (k:=k) (p:=2) (S:=univ) (T:=Ω)
    isOpen_univ hΩ ψ (subset_univ _)).comp
      (restrictCLM (isOpen_univ.inter hΩ).measurableSet
        (inter_subset_right : (univ : Set (ℝ^n)) ∩ Ω ⊆ Ω))

theorem actual_order_cutoffCLM_base_ae {n k : ℕ}
    (Ω : Set (ℝ^n)) (hΩ : IsOpen Ω) (ψ : NativeTest n)
    (U : WkpSpaceOn n k 2 Ω) :
    baseRepresentative (actual_order_cutoffCLM Ω hΩ ψ k U)
      =ᵐ[domainMeasure n Ω] fun x => ψ.toFun x*baseRepresentative U x := by
  let U' := restrictCLM (isOpen_univ.inter hΩ).measurableSet
    (inter_subset_right : (univ : Set (ℝ^n)) ∩ Ω ⊆ Ω) U
  have hTransfer : domainMeasure n Ω ≤ domainMeasure n ((univ : Set (ℝ^n)) ∩ Ω) :=
    domainMeasure_le (fun x hx => ⟨mem_univ x,hx⟩)
  have hr : baseRepresentative U'=ᵐ[domainMeasure n Ω] baseRepresentative U :=
    ae_mono hTransfer
      (restrictCLM_apply_ae (isOpen_univ.inter hΩ).measurableSet
        (inter_subset_right : (univ : Set (ℝ^n)) ∩ Ω ⊆ Ω) U (baseIndex n k))
  have hc := SobolevSpace.CompactSupportLocalization.HigherOrderLocalizedCutoff.interCutoff_base_ae
    (n:=n) (k:=k) (p:=2) isOpen_univ hΩ ψ (subset_univ _) U'
  have hc' : baseRepresentative (actual_order_cutoffCLM Ω hΩ ψ k U)
      =ᵐ[domainMeasure n Ω] fun x => ψ.toFun x*baseRepresentative U' x := hc
  filter_upwards [hc',hr] with x hx hy
  rw [hx,hy]

theorem actual_order_cutoffCLM_base {n k : ℕ}
    (Ω : Set (ℝ^n)) (hΩ : IsOpen Ω) (ψ : NativeTest n)
    (U : WkpSpaceOn n k 2 Ω) :
    wkpBaseCoordinateCLM (actual_order_cutoffCLM Ω hΩ ψ k U)=
      cutoffExtendLp (S:=Ω) (T:=Ω) hΩ.measurableSet ψ (wkpBaseCoordinateCLM U) := by
  apply Lp.ext
  exact (actual_order_cutoffCLM_base_ae Ω hΩ ψ U).trans
    (cutoffExtendLp_apply_ae hΩ.measurableSet hΩ.measurableSet ψ
      (fun _ hx => hx.2) (wkpBaseCoordinateCLM U)).symm

theorem exists_actual_uniform_scaled_cutoff_multiplier_bound {n m : ℕ}
    (Ω : Set (ℝ^n)) (hΩ : IsOpen Ω) (ψ : NativeTest n) :
    ∃ C : ℝ,0<C ∧ ∀ h : ℝ,0 ≤ h → h ≤ 1 → ∀ U : WkpSpaceOn n m 2 Ω,
      localScaledHilbertNorm h (actual_order_cutoffCLM Ω hΩ ψ m U) ≤
        C*localScaledHilbertNorm h U := by
  let T0 := cutoffExtendLp (n:=n) (p:=2) (S:=Ω) (T:=Ω) hΩ.measurableSet ψ
  let E := fun j : Fin (m+1) => actual_order_cutoffCLM Ω hΩ ψ j.val
  have hBase : ∀ j,wkpBaseCoordinateCLM.comp (E j)=T0.comp wkpBaseCoordinateCLM := by
    intro j
    apply ContinuousLinearMap.ext
    intro U
    exact actual_order_cutoffCLM_base Ω hΩ ψ U
  exact exists_actual_common_Sobolev_uniform_scaled_bound hΩ T0 E hBase

end WeightedCalderon.Friedrichs
end
