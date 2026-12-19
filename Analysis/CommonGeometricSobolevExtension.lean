module
public import FixedOrderGeometricSobolevExtension
public import PDE.Spaces.Sobolev.GraphSpace.VectorValued.Scalar
public import PDE.Spaces.Sobolev.GraphSpace.Operators.ZeroOrder
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
public import PDE.Spaces.Sobolev.GraphSpace.Operators.Restriction
/-! One L2 extension acts boundedly on EVERY graph order up to M. Order zero
uses the actual L2/zero-order isometry; positive orders use fixed weighted
reflection and the pinned genuine chart assembly. No extension family or scaled
bound is an input. Codex AI; PDEAtlas scalar isometry and
geometric extension are reused with attribution. -/
@[expose] public noncomputable section
open MeasureTheory TopologicalSpace Set
open scoped ENNReal Sobolev
namespace WeightedCalderon.CommonSobolevExtension
open SobolevSpace SobolevSpace.GraphSpace
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {n : ℕ} [Fact (0 < n)] {Ω : Opens ℝ^n}
  [hΩ : Boundary.C1ExtensionAtlas n (Ω : Set ℝ^n)]

theorem exists_common_geometric_Sobolev_extension (M : ℕ)
    (hE : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (hΩ.chart i))
    (hEi : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (hΩ.chart i).symm) :
    ∃ (T0 : DerivLp n 2 Ω →L[ℝ] DerivLp n 2 univ)
      (E : (j : Fin (M+1)) →
        WkpSpaceOn n j.val 2 Ω →L[ℝ] WkpSpaceOn n j.val 2 univ),
      (restrictDerivLp (subset_univ (Ω : Set ℝ^n))).comp T0 =
        ContinuousLinearMap.id ℝ (DerivLp n 2 Ω) ∧
      (∀ j,wkpBaseCoordinateCLM.comp (E j) = T0.comp wkpBaseCoordinateCLM) ∧
      (∀ j,(SobolevSpace.GraphSpace.restrictCLM Ω.isOpen.measurableSet
        (subset_univ (Ω : Set ℝ^n))).comp (E j) =
          ContinuousLinearMap.id ℝ (WkpSpaceOn n j.val 2 Ω)) := by
  classical
  let T0 : DerivLp n 2 Ω →L[ℝ] DerivLp n 2 univ :=
    SobolevSpace.VectorValued.GeometricExtension.extensionLp (F := ℝ) M
  have hT (u : DerivLp n 2 Ω) :
      restrictDerivLp (subset_univ (Ω : Set ℝ^n)) (T0 u) = u := by
    exact SobolevSpace.VectorValued.GeometricExtension.restrict_extensionLp M u
  have hOrder (j : ℕ) (hj : j ≤ M) :
      ∃ Ej : WkpSpaceOn n j 2 Ω →L[ℝ] WkpSpaceOn n j 2 univ,
        wkpBaseCoordinateCLM.comp Ej = T0.comp wkpBaseCoordinateCLM := by
    by_cases hj0 : j = 0
    · subst j
      refine ⟨(lpEquivZeroOrder (n := n) (p := 2) (Ω := univ)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (T0.comp wkpBaseCoordinateCLM),?_⟩
      apply ContinuousLinearMap.ext
      intro U
      rfl
    · have hjp : 0 < j := Nat.pos_of_ne_zero hj0
      let Vj := fixedPositiveGeometricExtension (n := n) (M := M)
        (Ω := Ω) (p := (2 : ℝ≥0∞)) (F := ℝ) hj hjp
        (fun i ↦ (hE i).of_le (by simp)) (fun i ↦ (hEi i).of_le (by simp))
      let Ej : WkpSpaceOn n j 2 Ω →L[ℝ] WkpSpaceOn n j 2 univ :=
        (SobolevSpace.VectorValued.scalarEquiv (n := n) (k := j)
          (p := 2) (Ω := ⊤)).toContinuousLinearEquiv.toContinuousLinearMap.comp
            (Vj.comp
              (SobolevSpace.VectorValued.scalarEquiv (n := n) (k := j)
                (p := 2) (Ω := Ω)).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      refine ⟨Ej,?_⟩
      apply ContinuousLinearMap.ext
      intro U
      change SobolevSpace.VectorValued.coordinateCLM (baseIndex n j)
        (Vj (SobolevSpace.VectorValued.scalarEquiv.symm U)) =
          T0 (SobolevSpace.VectorValued.coordinateCLM (baseIndex n j)
            (SobolevSpace.VectorValued.scalarEquiv.symm U))
      exact fixedPositiveGeometricExtension_base hj hjp
        (fun i ↦ (hE i).of_le (by simp)) (fun i ↦ (hEi i).of_le (by simp))
        (SobolevSpace.VectorValued.scalarEquiv.symm U)
  choose Ej hEj using hOrder
  let E := fun j : Fin (M+1) ↦ Ej j.val (Nat.le_of_lt_succ j.isLt)
  have hBase (j : Fin (M+1)) :
      wkpBaseCoordinateCLM.comp (E j) = T0.comp wkpBaseCoordinateCLM :=
    hEj j.val (Nat.le_of_lt_succ j.isLt)
  refine ⟨T0,E,?_,hBase,?_⟩
  · apply ContinuousLinearMap.ext
    intro u
    exact hT u
  · intro j
    apply ContinuousLinearMap.ext
    intro U
    apply wkpBaseCoordinateCLM_injective Ω.isOpen
    have hb := DFunLike.congr_fun (hBase j) U
    simp only [ContinuousLinearMap.comp_apply] at hb
    change restrictDerivLp (subset_univ (Ω : Set ℝ^n))
      (wkpBaseCoordinateCLM (E j U)) = wkpBaseCoordinateCLM U
    rw [hb]
    exact hT (wkpBaseCoordinateCLM U)
end WeightedCalderon.CommonSobolevExtension
