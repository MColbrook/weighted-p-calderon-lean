module
public import CollarReadoutZeroTrace
public import PDE.Spaces.Sobolev.GraphSpace.Local.Restriction

/-! Actual H01 localization preserves the entire local weak derivative graph
where the constructed real cutoff is one. This applies to the genuine
bounded completed-space representative already built by dense weighted
tests; its H01 membership is proved in the imported source.
Codex AI; PDEAtlas graph restriction/uniqueness
and the earlier actual cutoff readout are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (D : SmoothBoundedDomain (m+1)) (V : Set (Space (m+1))) (hV : IsOpen V)
variable (ψ : Friedrichs.NativeTest (m+1)) (hψ : tsupport ψ.toFun ⊆ V)
variable (e : SmoothTest D.carrier →ₗ[ℝ] E) (he : DenseRange e)
variable (I : E →L[ℝ] HkSpaceOn (m+1) 1 V)
variable (hi : ∀ φ : SmoothTest D.carrier,I (e φ)=testRestriction D V hV φ)
variable (W : Opens (Space (m+1))) (hWD : (W : Set (Space (m+1)))⊆D.carrier)
variable (hWV : (W : Set (Space (m+1)))⊆V)
variable (hone : EqOn ψ.toFun (fun _ => 1) (W : Set (Space (m+1))))

include hWD hWV hone

theorem cutoffReadoutH10_restrict_on_one (z : E) :
    restrictCLM W.isOpen.measurableSet hWD
      (cutoffReadoutH10 D V hV ψ hψ e he I hi z :
        HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1)))) =
    restrictCLM W.isOpen.measurableSet hWV (I z) := by
  apply wkpBaseCoordinateCLM_injective W.isOpen
  apply Lp.ext
  have hL := restrictCLM_apply_ae W.isOpen.measurableSet hWD
    (cutoffReadoutH10 D V hV ψ hψ e he I hi z :
      HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1))))
    (baseIndex (m+1) 1)
  have hT := ae_restrict_of_ae_restrict_of_subset hWD
    (cutoffReadoutH10_base D V hV ψ hψ e he I hi z)
  have hR := restrictCLM_apply_ae W.isOpen.measurableSet hWV (I z)
    (baseIndex (m+1) 1)
  have hmem := ae_restrict_mem
    (μ := (volume : Measure (Space (m+1)))) W.isOpen.measurableSet
  filter_upwards [hL,hT,hR,hmem] with x hLx hTx hRx hx
  simp only [wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply] at hLx hTx hRx ⊢
  rw [hone hx,one_mul] at hTx
  exact hLx.trans (hTx.trans hRx.symm)

theorem cutoffReadoutH10_gradient_on_one (z : E) :
    (wkpGradientCLM
      (cutoffReadoutH10 D V hV ψ hψ e he I hi z :
        HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1)))) :
      Space (m+1) → Space (m+1))
      =ᵐ[SobolevSpace.domainMeasure (m+1) (W : Set (Space (m+1)))]
        wkpGradientCLM (I z) := by
  have h := cutoffReadoutH10_restrict_on_one D V hV ψ hψ e he I hi W hWD hWV hone z
  have hD := wkpGradientCLM_restrictCLM_ae W.isOpen.measurableSet hWD
    (cutoffReadoutH10 D V hV ψ hψ e he I hi z :
      HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1))))
  have hI := wkpGradientCLM_restrictCLM_ae W.isOpen.measurableSet hWV (I z)
  rw [h] at hD
  exact hD.symm.trans hI

end WeightedCalderon.PhysicalExterior
