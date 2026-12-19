module
public import ActualLocalScalarCutoffEquation
public import PDE.Spaces.Sobolev.Approximation.Density.Global
public import PDE.Spaces.Sobolev.GraphSpace.Local.Restriction

/-! True native graph locality and cutoff plateau preservation.
Only equality of the actual base readings is assumed; uniqueness of weak
derivatives constructs the ENTIRE restricted graph equality. Codex AI;
PDEAtlas Team Apache-2.0 actual restriction/weak uniqueness and the
attributed physical CutoffReadoutLocality proof pattern are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_native_H1_graph_eq_on_open_room
    {n : ℕ} {Ω S : Set (ℝ^n)} (hS : IsOpen S) (hSΩ : S⊆Ω)
    (U V : H¹(Ω))
    (hUV : ∀ᵐ x ∂domainMeasure n Ω,
      x∈S → wkpBaseCoordinateCLM U x=wkpBaseCoordinateCLM V x) :
    restrictCLM hS.measurableSet hSΩ U=
      restrictCLM hS.measurableSet hSΩ V := by
  apply WkpSpaceOn.ext_of_base_ae hS
  have hu := restrictCLM_apply_ae hS.measurableSet hSΩ U (baseIndex n 1)
  have hv := restrictCLM_apply_ae hS.measurableSet hSΩ V (baseIndex n 1)
  have hEq := ae_restrict_of_ae_restrict_of_subset hSΩ hUV
  filter_upwards [hu,hv,hEq,ae_restrict_mem hS.measurableSet] with x hx hy he hs
  simpa only [wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply] using
    hx.trans ((he hs).trans hy.symm)

theorem actual_H10_cutoff_full_graph_on_plateau
    {n : ℕ} {Ω S : Set (ℝ^n)} (hΩ : IsOpen Ω)
    (hS : IsOpen S) (hSΩ : S⊆Ω)
    (ρ : 𝓓((⊤ : TopologicalSpace.Opens (ℝ^n)),ℝ))
    (hρ : EqOn ρ.toFun (fun _ => 1) S) (U : H¹₀(Ω)) :
    restrictCLM hS.measurableSet hSΩ (cutoffH10 hΩ ρ U : H¹(Ω))=
      restrictCLM hS.measurableSet hSΩ (U : H¹(Ω)) := by
  apply actual_native_H1_graph_eq_on_open_room hS hSΩ
  filter_upwards [cutoffCLM_base_apply_ae (n := n) (p := 2) (Ω := Ω)
    ρ (U : H¹(Ω))] with x hx
  intro hs
  change baseCoordCLM (cutoffH10 hΩ ρ U) x=baseCoordCLM U x
  change baseCoordCLM (cutoffH10 hΩ ρ U) x=
    ρ.toFun x*baseCoordCLM U x at hx
  rw [hx,hρ hs,one_mul]

end WeightedCalderon.CriticalRegularity
