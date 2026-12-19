module
public import ActualNativeCutoffGraphPlateau
/-! True all-finite-order native graph locality. Base agreement on an actual
OPEN room determines every stored weak jet there by genuine weak-derivative
uniqueness. This transfers actual classical/native finite jet readings in the
Schauder induction without assuming higher regularity of the unknown.
Codex AI; PDEAtlas actual restriction and all-order weak uniqueness and the
attributed earlier H1 locality assembly are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_native_finite_graph_eq_on_open_room
    {n k : ℕ} {p : ENNReal} [Fact (1≤p)]
    {Ω S : Set (ℝ^n)} (hS : IsOpen S) (hSΩ : S⊆Ω)
    (U V : W^{k,p}(Ω))
    (hUV : ∀ᵐ x ∂domainMeasure n Ω,
      x∈S → wkpBaseCoordinateCLM U x=wkpBaseCoordinateCLM V x) :
    restrictCLM hS.measurableSet hSΩ U=
      restrictCLM hS.measurableSet hSΩ V := by
  apply WkpSpaceOn.ext_of_base_ae hS
  have hu := restrictCLM_apply_ae hS.measurableSet hSΩ U (baseIndex n k)
  have hv := restrictCLM_apply_ae hS.measurableSet hSΩ V (baseIndex n k)
  have hEq := ae_restrict_of_ae_restrict_of_subset hSΩ hUV
  filter_upwards [hu,hv,hEq,ae_restrict_mem hS.measurableSet] with x hx hy he hs
  simpa only [wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply] using
    hx.trans ((he hs).trans hy.symm)

theorem actual_native_finite_coordinate_eq_on_open_room
    {n k : ℕ} {p : ENNReal} [Fact (1≤p)]
    {Ω S : Set (ℝ^n)} (hS : IsOpen S) (hSΩ : S⊆Ω)
    (U V : W^{k,p}(Ω))
    (hUV : ∀ᵐ x ∂domainMeasure n Ω,
      x∈S → wkpBaseCoordinateCLM U x=wkpBaseCoordinateCLM V x)
    (α : DerivIndex n k) :
    (wkpCoordinateCLM α U : ℝ^n→ℝ)
      =ᵐ[domainMeasure n S] wkpCoordinateCLM α V := by
  have hId := actual_native_finite_graph_eq_on_open_room hS hSΩ U V hUV
  have hu := restrictCLM_apply_ae hS.measurableSet hSΩ U α
  have hv := restrictCLM_apply_ae hS.measurableSet hSΩ V α
  rw [hId] at hu
  exact hu.symm.trans hv

end WeightedCalderon.CriticalRegularity
