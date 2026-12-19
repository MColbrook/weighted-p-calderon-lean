module
public import PartialDirichletSobolevSpace
public import PartialZeroAmbient
public import LocalGraphWeakDerivative
public import SobolevCutoffLocality
public import SourceExtension

/-! Genuine partial zero extension across the outer boundary only.
Every H1 field with actual zero outer trace, with its inner trace unrestricted,
extends by zero to an actual H1 field in the larger exterior room. For each
compact test, a constructed smooth cutoff avoids the inner face; the proved
full trace kernel theorem then supplies a genuine global zero extension.
No weak-extension or graph-membership certificate is assumed.
New proof assembly: Codex AI. Attributed PDEAtlas
trace, full-zero extension and weak uniqueness theorems are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GraphSpace.ZeroTrace
open SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem partialZeroAmbient_isWkp
    (A O : Opens (ℝ^(m+1))) (hAb : Bornology.IsBounded (A : Set (ℝ^(m+1))))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1))) (hS : MeasurableSet S)
    (hface : frontier (O : Set (ℝ^(m+1))) ∩ (A : Set (ℝ^(m+1))) ⊆ S)
    (u : partialDirichletH1 O S) :
    IsWkpOn (partialZeroAmbient A O (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))))) := by
  apply isWkpOn_of_actual_test_witness A hAb
  intro φ hφA
  obtain ⟨χ,V,hχ,hχc,hχA,hV,hKV,hVA,hχone,_hχrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      (tsupport φ.toFun) (A : Set (ℝ^(m+1))) φ.hasCompactSupport A.isOpen hφA
  let uχ : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))) :=
    compactScalarSobolevMultiplier O (2 : ENNReal) χ hχ hχc
      (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))))
  have huχ : uχ ∈ (h10SubmoduleOn (n := m+1) (Ω := (O : Set (ℝ^(m+1))))).toSubmodule :=
    cutoff_partialDirichlet_mem_H10 O (A : Set (ℝ^(m+1))) S hS hface χ hχ hχc hχA u
  let z : HkSpaceOn (m+1) 1 (univ : Set (ℝ^(m+1))) :=
    zeroExtendWkp0 O.isOpen.measurableSet ⟨uχ,huχ⟩
  let v : HkSpaceOn (m+1) 1 (A : Set (ℝ^(m+1))) :=
    restrictCLM A.isOpen.measurableSet (subset_univ (A : Set (ℝ^(m+1)))) z
  let W : Opens (ℝ^(m+1)) := ⟨(O : Set (ℝ^(m+1))) ∩ V,O.isOpen.inter hV⟩
  have hWO : (W : Set (ℝ^(m+1))) ⊆ O := inter_subset_left
  have hχW : EqOn χ (fun _ => 1) (W : Set (ℝ^(m+1))) :=
    fun _ hx => hχone hx.2
  refine ⟨v,?_⟩
  intro a
  have hp := partialZeroAmbient_coordinate_ae A O
    (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) a
  have hz := zeroExtendWkp0_coordinate_apply_ae O.isOpen.measurableSet ⟨uχ,huχ⟩ a
  have hzA :
      (((z : WkpAmbientOn (m+1) 1 2 (univ : Set (ℝ^(m+1)))) a) : ℝ^(m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (A : Set (ℝ^(m+1)))]
      (O : Set (ℝ^(m+1))).indicator
        (((uχ : WkpAmbientOn (m+1) 1 2 (O : Set (ℝ^(m+1)))) a) : ℝ^(m+1) → ℝ) :=
    ae_restrict_of_ae hz
  have hvr := restrictCLM_apply_ae A.isOpen.measurableSet
    (subset_univ (A : Set (ℝ^(m+1)))) z a
  have hv :
      (((v : WkpAmbientOn (m+1) 1 2 (A : Set (ℝ^(m+1)))) a) : ℝ^(m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (A : Set (ℝ^(m+1)))]
      (O : Set (ℝ^(m+1))).indicator
        (((uχ : WkpAmbientOn (m+1) 1 2 (O : Set (ℝ^(m+1)))) a) : ℝ^(m+1) → ℝ) :=
    hvr.trans hzA
  have hc := scalarMultiplier_coordinate_eq_on O W hWO χ hχ hχc hχW
    (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) a
  have hcVol := (ae_restrict_iff' W.isOpen.measurableSet).mp hc
  have hcA := ae_restrict_of_ae (s := (A : Set (ℝ^(m+1)))) hcVol
  filter_upwards [hp,hv,hcA] with x hpx hvx hcx
  intro hx
  rw [hpx,hvx]
  by_cases hxO : x ∈ (O : Set (ℝ^(m+1)))
  · rw [indicator_of_mem hxO,indicator_of_mem hxO]
    exact (hcx ⟨hxO,hKV hx⟩).symm
  · rw [indicator_of_notMem hxO,indicator_of_notMem hxO]

def partialZeroH1
    (A O : Opens (ℝ^(m+1))) (hAb : Bornology.IsBounded (A : Set (ℝ^(m+1))))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1))) (hS : MeasurableSet S)
    (hface : frontier (O : Set (ℝ^(m+1))) ∩ (A : Set (ℝ^(m+1))) ⊆ S) :
    partialDirichletH1 O S →L[ℝ] HkSpaceOn (m+1) 1 (A : Set (ℝ^(m+1))) :=
  ContinuousLinearMap.codRestrict
    ((partialZeroAmbient A O).comp (partialDirichletH1 O S).subtypeL)
    (wkpSubmoduleOn (m+1) 1 2 (A : Set (ℝ^(m+1))))
    (partialZeroAmbient_isWkp A O hAb S hS hface)

theorem partialZeroH1_mem_supported
    (A O : Opens (ℝ^(m+1))) (hAb : Bornology.IsBounded (A : Set (ℝ^(m+1))))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1))) (hS : MeasurableSet S)
    (hface : frontier (O : Set (ℝ^(m+1))) ∩ (A : Set (ℝ^(m+1))) ⊆ S)
    (u : partialDirichletH1 O S) :
    partialZeroH1 A O hAb S hS hface u ∈
      supportedH1 (A : Set (ℝ^(m+1))) (O : Set (ℝ^(m+1))) := by
  apply (mem_supportedH1_iff_coordinates_ae_zero _ _ _).mpr
  intro a
  have hp := partialZeroAmbient_coordinate_ae A O
    (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) a
  have hpOut := ae_restrict_of_ae_restrict_of_subset
    (sdiff_subset : (A : Set (ℝ^(m+1))) \ (O : Set (ℝ^(m+1))) ⊆ A) hp
  have hm : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      ((A : Set (ℝ^(m+1))) \ (O : Set (ℝ^(m+1)))),
      x ∈ (A : Set (ℝ^(m+1))) \ (O : Set (ℝ^(m+1))) :=
    ae_restrict_mem (A.isOpen.measurableSet.diff O.isOpen.measurableSet)
  filter_upwards [hpOut,hm] with x hx hxAO
  change ((partialZeroAmbient A O (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))))) a) x = 0
  rw [hx,indicator_of_notMem hxAO.2]

def partialZeroExtension
    (A O : Opens (ℝ^(m+1))) (hAb : Bornology.IsBounded (A : Set (ℝ^(m+1))))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1))) (hS : MeasurableSet S)
    (hface : frontier (O : Set (ℝ^(m+1))) ∩ (A : Set (ℝ^(m+1))) ⊆ S) :
    partialDirichletH1 O S →L[ℝ] supportedH1 (A : Set (ℝ^(m+1))) (O : Set (ℝ^(m+1))) :=
  ContinuousLinearMap.codRestrict (partialZeroH1 A O hAb S hS hface)
    (supportedH1 (A : Set (ℝ^(m+1))) (O : Set (ℝ^(m+1))))
    (partialZeroH1_mem_supported A O hAb S hS hface)

theorem norm_partialZeroExtension
    (A O : Opens (ℝ^(m+1))) (hAb : Bornology.IsBounded (A : Set (ℝ^(m+1))))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1))) (hS : MeasurableSet S)
    (hface : frontier (O : Set (ℝ^(m+1))) ∩ (A : Set (ℝ^(m+1))) ⊆ S)
    (hOA : (O : Set (ℝ^(m+1))) ⊆ A) (u : partialDirichletH1 O S) :
    ‖partialZeroExtension A O hAb S hS hface u‖ = ‖u‖ :=
  norm_partialZeroAmbient A O hOA (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))))

theorem restrict_partialZeroExtension
    (A O : Opens (ℝ^(m+1))) (hAb : Bornology.IsBounded (A : Set (ℝ^(m+1))))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1))) (hS : MeasurableSet S)
    (hface : frontier (O : Set (ℝ^(m+1))) ∩ (A : Set (ℝ^(m+1))) ⊆ S)
    (hOA : (O : Set (ℝ^(m+1))) ⊆ A) (u : partialDirichletH1 O S) :
    restrictionCLM (A : Set (ℝ^(m+1))) (O : Set (ℝ^(m+1)))
      O.isOpen.measurableSet hOA (partialZeroExtension A O hAb S hS hface u) =
      (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) := by
  apply Subtype.ext
  exact restrict_partialZeroAmbient A O hOA
    (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))))

end WeightedCalderon.PhysicalExterior
