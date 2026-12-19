module
public import PartialDirichletZeroExtension
public import ExteriorSupportedPoincare
public import PDE.Spaces.Sobolev.GraphSpace.Operators.Gradient

/-! Actual Poincare inequality for the ENTIRE geometric H1 space with zero
trace on the specified outer face. Its inner trace remains unrestricted.
The proof constructs the partial zero extension and transfers the proved
supported-space inequality. The harmless dimension factor is explicit.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {m : ℕ}

theorem norm_partialZeroH1_coordinate_le
    (A O : Opens (ℝ^(m+1))) (hAb : Bornology.IsBounded (A : Set (ℝ^(m+1))))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1))) (hS : MeasurableSet S)
    (hface : frontier (O : Set (ℝ^(m+1))) ∩ (A : Set (ℝ^(m+1))) ⊆ S)
    (u : partialDirichletH1 O S) (a : DerivIndex (m+1) 1) :
    ‖((partialZeroH1 A O hAb S hS hface u :
        HkSpaceOn (m+1) 1 (A : Set (ℝ^(m+1)))) :
      WkpAmbientOn (m+1) 1 2 (A : Set (ℝ^(m+1)))) a‖ ≤
    ‖((u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) :
      WkpAmbientOn (m+1) 1 2 (O : Set (ℝ^(m+1)))) a‖ := by
  change ‖restrictDerivLp (subset_univ (A : Set (ℝ^(m+1))))
    (SobolevSpace.Extension.Lp.zeroExtendLp O.isOpen.measurableSet
      (((u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) :
        WkpAmbientOn (m+1) 1 2 (O : Set (ℝ^(m+1)))) a))‖ ≤ _
  calc
    _ ≤ ‖SobolevSpace.Extension.Lp.zeroExtendLp O.isOpen.measurableSet
      (((u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) :
        WkpAmbientOn (m+1) 1 2 (O : Set (ℝ^(m+1)))) a)‖ :=
      norm_restrictDerivLp_le _ _
    _ = _ := SobolevSpace.Extension.Lp.norm_zeroExtendLp _ _

theorem norm_partialZeroH1_gradient_le
    (A O : Opens (ℝ^(m+1))) (hAb : Bornology.IsBounded (A : Set (ℝ^(m+1))))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1))) (hS : MeasurableSet S)
    (hface : frontier (O : Set (ℝ^(m+1))) ∩ (A : Set (ℝ^(m+1))) ⊆ S)
    (u : partialDirichletH1 O S) :
    ‖wkpGradientCLM (partialZeroH1 A O hAb S hS hface u)‖ ≤
      (m+1 : ℕ) * ‖wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))))‖ := by
  apply (wkpGradientCLM_norm_le_sum (partialZeroH1 A O hAb S hS hface u)).trans
  calc
    _ ≤ ∑ i : Fin (m+1),
        ‖(((u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) :
          WkpAmbientOn (m+1) 1 2 (O : Set (ℝ^(m+1)))) (singleDerivIndex (m+1) i))‖ :=
      Finset.sum_le_sum fun i _ =>
        norm_partialZeroH1_coordinate_le A O hAb S hS hface u (singleDerivIndex (m+1) i)
    _ ≤ ∑ _i : Fin (m+1),
        ‖wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))))‖ :=
      Finset.sum_le_sum fun i _ => norm_derivCoordinate_le_wkpGradientCLM _ i
    _ = _ := by simp

theorem partialDirichlet_poincare_of_supported
    (A O : Opens (ℝ^(m+1))) (hAb : Bornology.IsBounded (A : Set (ℝ^(m+1))))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1))) (hS : MeasurableSet S)
    (hface : frontier (O : Set (ℝ^(m+1))) ∩ (A : Set (ℝ^(m+1))) ⊆ S)
    (hOA : (O : Set (ℝ^(m+1))) ⊆ A)
    (hP : ∃ C : ℝ,0<C ∧
      ∀ v : supportedH1 (A : Set (ℝ^(m+1))) (O : Set (ℝ^(m+1))),
        ‖v‖ ≤ C * ‖wkpGradientCLM
          (v : HkSpaceOn (m+1) 1 (A : Set (ℝ^(m+1))))‖) :
    ∃ C : ℝ,0<C ∧ ∀ u : partialDirichletH1 O S,
      ‖u‖ ≤ C * ‖wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))))‖ := by
  obtain ⟨C,hC,hP⟩ := hP
  refine ⟨C*(m+1 : ℕ),mul_pos hC (by exact_mod_cast Nat.zero_lt_succ m),?_⟩
  intro u
  calc
    ‖u‖ = ‖partialZeroExtension A O hAb S hS hface u‖ :=
      (norm_partialZeroExtension A O hAb S hS hface hOA u).symm
    _ ≤ C * ‖wkpGradientCLM
        (partialZeroExtension A O hAb S hS hface u :
          HkSpaceOn (m+1) 1 (A : Set (ℝ^(m+1))))‖ := hP _
    _ ≤ C * ((m+1 : ℕ) *
        ‖wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))))‖) :=
      mul_le_mul_of_nonneg_left
        (norm_partialZeroH1_gradient_le A O hAb S hS hface u) hC.le
    _ = _ := by ring

end WeightedCalderon.PhysicalExterior
