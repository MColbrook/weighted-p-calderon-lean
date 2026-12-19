module
public import PDE.Spaces.Sobolev.GraphSpace.Operators.Restriction
public import PDE.Spaces.Sobolev.GraphSpace.Topology.Completeness
public import PDE.Spaces.Sobolev.Compactness.Rellich.ZeroExtension
import Mathlib.Tactic

/-! A genuine supported exterior H1 space. Its ambient domain is the actual
open exterior A=(closure Omega)^c in applications. Function AND actual weak
derivative coordinates vanish outside the physical strip O; no inner-boundary
zero trace is imposed. It is a constructed closed Hilbert subspace of the real
Sobolev graph, not a caller energy-space certificate. Restriction to O is
injective and bounded, and its actual L2 value readout is compact from the
proved C1-domain Rellich theorem. Partial-outer-trace equivalence and the
gradient Poincare inequality are further analytic obligations.
Codex AI; PDEAtlas Team Apache-2.0 graph restriction,
completeness and Rellich proofs and pinned Mathlib closed kernels reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set MeasureTheory
open SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

def outsideH1CLM (A O : Set (ℝ^n)) :
    HkSpaceOn n 1 A →L[ℝ] WkpAmbientOn n 1 2 (A \ O) :=
  (restrictAmbient (n := n) (k := 1) (p := 2) (sdiff_subset : A \ O⊆A)).comp
    (wkpSubmoduleOn n 1 2 A).subtypeL

def supportedH1 (A O : Set (ℝ^n)) : Submodule ℝ (HkSpaceOn n 1 A) :=
  (outsideH1CLM A O).ker

theorem supportedH1_isClosed (A O : Set (ℝ^n)) :
    IsClosed (supportedH1 A O : Set (HkSpaceOn n 1 A)) :=
  (outsideH1CLM A O).isClosed_ker

instance supportedH1_complete (A O : Set (ℝ^n)) :
    CompleteSpace (supportedH1 A O) :=
  (supportedH1_isClosed A O).completeSpace_coe

theorem mem_supportedH1_iff_coordinates_ae_zero
    (A O : Set (ℝ^n)) (u : HkSpaceOn n 1 A) :
    u∈supportedH1 A O ↔
      ∀ i : DerivIndex n 1,
        ((u : WkpAmbientOn n 1 2 A) i : ℝ^n → ℝ)
          =ᵐ[domainMeasure n (A \ O)] (fun _ => 0) := by
  constructor
  · intro hu i
    have hzero : outsideH1CLM A O u=0 := hu
    have hi := congrArg (fun U : WkpAmbientOn n 1 2 (A \ O) => U i) hzero
    have hz : restrictDerivLp (n := n) (p := 2) (sdiff_subset : A \ O⊆A)
        ((u : WkpAmbientOn n 1 2 A) i)=0 := by
      simpa [outsideH1CLM] using hi
    have hae := restrictDerivLp_apply_ae (n := n) (p := 2)
      (sdiff_subset : A \ O⊆A) ((u : WkpAmbientOn n 1 2 A) i)
    rw [hz] at hae
    exact hae.symm.trans (Lp.coeFn_zero ℝ 2 (domainMeasure n (A \ O)))
  · intro hu
    change outsideH1CLM A O u=0
    apply PiLp.ext
    intro i
    change restrictAmbient (n := n) (k := 1) (p := 2)
      (sdiff_subset : A \ O⊆A) (u : WkpAmbientOn n 1 2 A) i=0
    rw [restrictAmbient_apply]
    apply Lp.ext
    have hae := restrictDerivLp_apply_ae (n := n) (p := 2)
      (sdiff_subset : A \ O⊆A) ((u : WkpAmbientOn n 1 2 A) i)
    exact (hae.trans (hu i)).trans (Lp.coeFn_zero ℝ 2 (domainMeasure n (A \ O))).symm

def restrictionCLM (A O : Set (ℝ^n)) (hO : MeasurableSet O) (hOA : O⊆A) :
    supportedH1 A O →L[ℝ] HkSpaceOn n 1 O :=
  (restrictCLM (n := n) (k := 1) (p := 2) hO hOA).comp (supportedH1 A O).subtypeL

theorem norm_restrictionCLM_le
    (A O : Set (ℝ^n)) (hO : MeasurableSet O) (hOA : O⊆A)
    (u : supportedH1 A O) : ‖restrictionCLM A O hO hOA u‖≤‖u‖ := by
  exact norm_restrictCLM_apply_le hO hOA (u : HkSpaceOn n 1 A)

theorem restrictionCLM_eq_zero_iff
    (A O : Set (ℝ^n)) (hA : MeasurableSet A)
    (hO : MeasurableSet O) (hOA : O⊆A) (u : supportedH1 A O) :
    restrictionCLM A O hO hOA u=0 ↔ u=0 := by
  constructor
  · intro hzero
    apply Subtype.ext
    apply Subtype.ext
    apply PiLp.ext
    intro i
    have hz := congrArg
      (fun v : HkSpaceOn n 1 O => (v : WkpAmbientOn n 1 2 O) i) hzero
    have hi : restrictDerivLp (n := n) (p := 2) hOA
        (((u : HkSpaceOn n 1 A) : WkpAmbientOn n 1 2 A) i)=0 := by
      simpa [restrictionCLM] using hz
    have hInside := restrictDerivLp_apply_ae (n := n) (p := 2) hOA
      (((u : HkSpaceOn n 1 A) : WkpAmbientOn n 1 2 A) i)
    rw [hi] at hInside
    have hIn : ∀ᵐ x ∂domainMeasure n O,
        (((u : HkSpaceOn n 1 A) : WkpAmbientOn n 1 2 A) i) x=0 := by
      exact hInside.symm.trans (Lp.coeFn_zero ℝ 2 (domainMeasure n O))
    have hOut := (mem_supportedH1_iff_coordinates_ae_zero A O
      (u : HkSpaceOn n 1 A)).mp u.property i
    have hIn' := (ae_restrict_iff' hO).mp hIn
    have hOut' := (ae_restrict_iff' (hA.diff hO)).mp hOut
    apply Lp.ext
    have hWhole : ∀ᵐ x ∂domainMeasure n A,
        (((u : HkSpaceOn n 1 A) : WkpAmbientOn n 1 2 A) i) x=0 := by
      apply (ae_restrict_iff' hA).mpr
      filter_upwards [hIn',hOut'] with x hxI hxO
      intro hxA
      by_cases hx : x∈O
      · exact hxI hx
      · exact hxO ⟨hxA,hx⟩
    simpa using Filter.EventuallyEq.trans hWhole (Lp.coeFn_zero ℝ 2 (domainMeasure n A)).symm
  · rintro rfl
    exact map_zero _

theorem restrictionCLM_injective
    (A O : Set (ℝ^n)) (hA : MeasurableSet A)
    (hO : MeasurableSet O) (hOA : O⊆A) :
    Function.Injective (restrictionCLM A O hO hOA) := by
  intro u v huv
  have hz : restrictionCLM A O hO hOA (u-v)=0 := by
    rw [map_sub,huv,sub_self]
  exact sub_eq_zero.mp ((restrictionCLM_eq_zero_iff A O hA hO hOA (u-v)).mp hz)

theorem exterior_baseL2_isCompactOperator
    (A O : Set (ℝ^n)) (hO : MeasurableSet O) (hOA : O⊆A)
    [Fact (0<n)] [SobolevSpace.Boundary.C1ExtensionAtlas n O] :
    IsCompactOperator ((wkpBaseCoordinateCLM (n := n) (m := 1) (p := 2) (Ω := O)).comp
      (restrictionCLM A O hO hOA)) :=
  SobolevSpace.GraphSpace.Rellich.baseCoordinateL2_isCompactOperator_of_c1Domain.comp_clm
    (restrictionCLM A O hO hOA)

end WeightedCalderon.PhysicalExterior
