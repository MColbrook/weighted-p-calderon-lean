module
public import ExteriorResponseKernelEquality
public import ActualDataEnlargedExteriorReadout
public import PhysicalKernelCoherence
/-! Actual supported-source graph equality supplies the compact
observation-room readout used by kernel reconstruction. The genuine
Lp zero extension of an actual compact test is proved equal to its
actual larger-domain source by all-L2 pairings. The full H1 graph
restriction equality then gives the true scalar AE readout on every
smaller exterior room. Codex AI; attributed
source extension/Riesz and native graph restriction proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.DistributionRegularity CalderonN
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem sourceExtension_actual_compact_test
    (Ω W : Opens E) (hΩb : Bornology.IsBounded (Ω : Set E)) (hWΩ : W≤Ω)
    (φ : SmoothTest W) :
    sourceExtension (Ω : Set E) (W : Set E) W.isOpen.measurableSet
      (compactTestSource W (hΩb.subset hWΩ) φ)=
      compactTestSource Ω hΩb
        ((TestFunction.monoCLM ℝ : 𝓓(W,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) φ) := by
  apply riesz_row_unique (Ω : Set E)
  intro u
  calc
    _ = ∫ x,compactTestSource W (hΩb.subset hWΩ) φ x*u x
        ∂SobolevSpace.domainMeasure (m+1) (W : Set E) :=
      sourceExtension_pairing (Ω : Set E) (W : Set E)
        W.isOpen.measurableSet hWΩ _ (u : E→ℝ)
    _ = ∫ x,φ x*u x ∂volume.restrict (W : Set E) := by
      apply integral_congr_ae
      filter_upwards [compactTestSource_ae W (hΩb.subset hWΩ) φ] with x hx
      rw [hx]
    _ = ⟪compactTestSource Ω hΩb
        ((TestFunction.monoCLM ℝ : 𝓓(W,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) φ),u⟫_ℝ :=
      (compactTestSource_inner_on_subdomain Ω W hΩb hWΩ φ u).symm
    _ = _ := by simp only [L2.inner_def,Real.inner_apply]

theorem compact_source_ae_of_exterior_graph_response_eq
    (D : SmoothBoundedDomain (m+1)) (O W : Opens E)
    (hOD : O≤D.carrier) (hWO : W≤O)
    (Q1 Q2 : DerivLp (m+1) 2 (D.carrier : Set E) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set E))
    (hQ : ∀ F : DerivLp (m+1) 2 (W : Set E),
      restrictCLM O.isOpen.measurableSet hOD
        (Q1 (sourceExtension (D.carrier : Set E) (W : Set E) W.isOpen.measurableSet F)).val=
      restrictCLM O.isOpen.measurableSet hOD
        (Q2 (sourceExtension (D.carrier : Set E) (W : Set E) W.isOpen.measurableSet F)).val)
    (f : SmoothTest W) :
    (baseCoordCLM (Q1 (compactTestSource D.carrier D.bounded
      ((TestFunction.monoCLM ℝ : 𝓓(W,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) f))) : E→ℝ)
      =ᵐ[volume.restrict (W : Set E)]
    (baseCoordCLM (Q2 (compactTestSource D.carrier D.bounded
      ((TestFunction.monoCLM ℝ : 𝓓(W,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) f))) : E→ℝ) := by
  let F := compactTestSource D.carrier D.bounded
    ((TestFunction.monoCLM ℝ : 𝓓(W,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) f)
  have hstate := hQ (compactTestSource W (D.bounded.subset (hWO.trans hOD)) f)
  rw [sourceExtension_actual_compact_test D.carrier W D.bounded (hWO.trans hOD)] at hstate
  have hr1 := restrictCLM_apply_ae O.isOpen.measurableSet hOD (Q1 F).val (baseIndex (m+1) 1)
  have hr2 := restrictCLM_apply_ae O.isOpen.measurableSet hOD (Q2 F).val (baseIndex (m+1) 1)
  have hae : (baseCoordCLM (Q1 F) : E→ℝ)
      =ᵐ[volume.restrict (O : Set E)] (baseCoordCLM (Q2 F) : E→ℝ) := by
    filter_upwards [hr1,hr2] with x hx hy
    have he := congrArg (fun u : WkpSpaceOn (m+1) 1 (2 : ENNReal) (O : Set E) =>
      wkpBaseCoordinateCLM u x) hstate
    exact hx.symm.trans (he.trans hy)
  exact hae.filter_mono (ae_mono (Measure.restrict_mono_set volume hWO))

end WeightedCalderon.PhysicalExterior
