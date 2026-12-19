module
public import GlobalPhysicalInterfaceTests
public import PDE.Spaces.Sobolev.GraphSpace.Local.Restriction

/-! Actual whole-space smooth tests have the classical physical gradient
after graph restriction, and that weak gradient vanishes off any set
containing their true support. The base coordinate is the same test.
Codex AI, reusing pinned Sobolev coordinate and
restriction identities and the genuine derivative support theorem. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open EllipticPdes SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem physicalTestRestriction_gradient_ae
    (O : Opens (Space (m+1)))
    (φ : TestFunctionOn (m+1) (univ : Set (Space (m+1)))) :
    (wkpGradientCLM ((restrictCLM O.isOpen.measurableSet
      (subset_univ (O : Set (Space (m+1)))))
        (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ)) :
          Space (m+1) → Space (m+1))
      =ᵐ[SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))]
        gradient φ.1.toFun := by
  let Φ := testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ
  have hrows : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (univ : Set (Space (m+1))),∀ i : Fin (m+1),
      ((Φ : WkpAmbientOn (m+1) 1 2 univ) (singleDerivIndex (m+1) i)) x =
        PDE.partialDeriv i φ.1.toFun x := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [testFunctionToWkp_coordinate_ae (k := 1) (p := (2 : ENNReal))
      φ (singleDerivIndex (m+1) i)] with x hx
    simpa only [Φ,singleDerivIndex_toList,PDE.iteratedPartialDeriv] using hx
  have hglobal : (wkpGradientCLM Φ : Space (m+1) → Space (m+1))
      =ᵐ[SobolevSpace.domainMeasure (m+1) (univ : Set (Space (m+1)))]
        gradient φ.1.toFun := by
    filter_upwards [wkpGradientCLM_apply_ae Φ,hrows] with x hx hrow
    ext i
    exact (hx i).trans ((hrow i).trans
      (PDE.gradient_apply_eq_partialDeriv φ.1.toFun x i).symm)
  have hlocal : (wkpGradientCLM Φ : Space (m+1) → Space (m+1))
      =ᵐ[SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))]
        gradient φ.1.toFun := by
    have h := ae_restrict_of_ae (s := (O : Set (Space (m+1)))) hglobal
    have h' := h
    simp only [SobolevSpace.domainMeasure,Measure.restrict_univ] at h'
    filter_upwards [h'] with x hx
    exact hx
  exact Filter.EventuallyEq.trans
    (wkpGradientCLM_restrictCLM_ae O.isOpen.measurableSet
      (subset_univ (O : Set (Space (m+1)))) Φ) hlocal

theorem physicalTestRestriction_gradient_zero_off_support
    (O : Opens (Space (m+1))) (W : Set (Space (m+1)))
    (φ : TestFunctionOn (m+1) (univ : Set (Space (m+1))))
    (hφ : tsupport φ.1.toFun ⊆ W) :
    ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1))),
      x∉W → wkpGradientCLM ((restrictCLM O.isOpen.measurableSet
        (subset_univ (O : Set (Space (m+1)))))
          (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ)) x=0 := by
  filter_upwards [physicalTestRestriction_gradient_ae O φ] with x hx hxW
  rw [hx]
  have hnot : x∉tsupport φ.1.toFun := fun hx => hxW (hφ hx)
  have hf : fderiv ℝ φ.1.toFun x=0 := fderiv_of_notMem_tsupport ℝ hnot
  ext i
  rw [PDE.gradient_apply_eq_partialDeriv]
  change PDE.partialDeriv i φ.1.toFun x=(0 : ℝ)
  unfold PDE.partialDeriv
  rw [hf]
  simp

theorem physicalTestRestriction_base_ae
    (O : Opens (Space (m+1)))
    (φ : TestFunctionOn (m+1) (univ : Set (Space (m+1)))) :
    (wkpBaseCoordinateCLM ((restrictCLM O.isOpen.measurableSet
      (subset_univ (O : Set (Space (m+1)))))
        (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ)) :
          Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))]
        φ.1.toFun := by
  let Φ := testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ
  have hg := testFunctionToWkp_coordinate_ae
    (k := 1) (p := (2 : ENNReal)) φ (baseIndex (m+1) 1)
  have hl : ((Φ : WkpAmbientOn (m+1) 1 2 univ) (baseIndex (m+1) 1) :
      Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))] φ.1.toFun := by
    have h := ae_restrict_of_ae (s := (O : Set (Space (m+1)))) hg
    have h' := h
    simp only [SobolevSpace.domainMeasure,Measure.restrict_univ] at h'
    filter_upwards [h'] with x hx
    simpa only [Φ,baseIndex_toList,PDE.iteratedPartialDeriv] using hx
  have hr := restrictCLM_apply_ae O.isOpen.measurableSet
    (subset_univ (O : Set (Space (m+1)))) Φ (baseIndex (m+1) 1)
  simpa only [wkpBaseCoordinateCLM_apply] using Filter.EventuallyEq.trans hr hl

end WeightedCalderon.PhysicalExterior
