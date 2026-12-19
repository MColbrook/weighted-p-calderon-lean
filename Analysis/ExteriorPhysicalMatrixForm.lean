module
public import PartialDirichletPoincare
public import NativePositiveMatrixEnergy
public import PDE.Elliptic.Variational.DivergenceForm

/-! Literal bounded physical matrix energy on the entire exterior H1 class
with zero outer trace and free inner trace. Spatial ellipticity and the
proved partial-Dirichlet Poincare inequality give true form coercivity.
The coefficient is never squared or replaced by another energy.
Codex AI; PDEAtlas variableCoeffFormOf,
aeUniformlyElliptic_energy_le, genuine Lp tuple norm and the attributed
native integral/symmetry proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

def exteriorDerivativeCLM
    (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1))) (i : Fin (m+1)) :
    partialDirichletH1 O S →L[ℝ] DerivLp (m+1) 2 (O : Set (ℝ^(m+1))) :=
  (wkpCoordinateCLM (singleDerivIndex (m+1) i)).comp (partialDirichletH1 O S).subtypeL

theorem exteriorDerivativeCLM_norm_le
    (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1))) (i : Fin (m+1)) (u : partialDirichletH1 O S) :
    ‖exteriorDerivativeCLM O S i u‖ ≤ ‖u‖ :=
  wkpCoordinateCLM_norm_le (singleDerivIndex (m+1) i)
    (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))))

def exteriorMatrixForm
    (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1)))
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (ℝ^(m+1)))) :
    partialDirichletH1 O S →L[ℝ] partialDirichletH1 O S →L[ℝ] ℝ :=
  variableCoeffFormOf (partialDirichletH1 O S) (partialDirichletH1 O S)
    (exteriorDerivativeCLM O S) (exteriorDerivativeCLM_norm_le O S)
    (exteriorDerivativeCLM O S) (exteriorDerivativeCLM_norm_le O S)
    (multiplicationCoefficientOperator a)

theorem exteriorMatrixForm_apply
    (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1)))
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (ℝ^(m+1))))
    (u v : partialDirichletH1 O S) :
    exteriorMatrixForm O S a u v =
      nativeMatrixBilinear a (fun i => exteriorDerivativeCLM O S i u)
        (fun i => exteriorDerivativeCLM O S i v) := rfl

theorem exteriorMatrixForm_integral
    (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1)))
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (ℝ^(m+1))))
    (u v : partialDirichletH1 O S) :
    Integrable (fun x => ∑ i,∑ j,a i j x *
      (wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) x) j *
      (wkpGradientCLM (v : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) x) i)
        (SobolevSpace.domainMeasure (m+1) (O : Set (ℝ^(m+1)))) ∧
    exteriorMatrixForm O S a u v =
      ∫ x,∑ i,∑ j,a i j x *
        (wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) x) j *
        (wkpGradientCLM (v : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) x) i
          ∂SobolevSpace.domainMeasure (m+1) (O : Set (ℝ^(m+1))) := by
  classical
  have h := native_matrix_bilinear_integral a
    (fun i => exteriorDerivativeCLM O S i u) (fun i => exteriorDerivativeCLM O S i v)
  have heq : (fun x => ∑ i,∑ j,a i j x *
      exteriorDerivativeCLM O S j u x * exteriorDerivativeCLM O S i v x)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (O : Set (ℝ^(m+1)))]
    fun x => ∑ i,∑ j,a i j x *
      (wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) x) j *
      (wkpGradientCLM (v : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) x) i := by
    filter_upwards [wkpGradientCLM_apply_ae (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))),
      wkpGradientCLM_apply_ae (v : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))))] with x hu hv
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hu j,hv i]
    rfl
  exact ⟨h.1.congr heq,h.2.trans (integral_congr_ae heq)⟩

theorem exteriorMatrixForm_symmetric
    (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1)))
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (ℝ^(m+1))))
    (ha : AESymmetricCoefficient a) (u v : partialDirichletH1 O S) :
    exteriorMatrixForm O S a u v = exteriorMatrixForm O S a v u :=
  native_matrix_bilinear_symmetric a ha _ _

theorem exteriorMatrixForm_elliptic_gradient_bound
    (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1)))
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (ℝ^(m+1))))
    {α : ℝ} (ha : AEUniformlyElliptic a α) (u : partialDirichletH1 O S) :
    α * ‖wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))))‖^2 ≤
      exteriorMatrixForm O S a u u := by
  have h := aeUniformlyElliptic_energy_le a ha (fun i => exteriorDerivativeCLM O S i u)
  have hg :
      ‖wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))))‖^2 =
      ∑ i,‖exteriorDerivativeCLM O S i u‖^2 :=
    Lp.norm_euclideanTuple_sq (fun i => exteriorDerivativeCLM O S i u)
  rw [hg,exteriorMatrixForm_apply]
  simpa only [nativeMatrixBilinear,real_inner_self_eq_norm_sq] using h

theorem exteriorMatrixForm_isCoercive_of_poincare
    (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1)))
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (ℝ^(m+1))))
    {α : ℝ} (ha : AEUniformlyElliptic a α)
    (C : ℝ) (hC : 0<C)
    (hP : ∀ u : partialDirichletH1 O S,‖u‖ ≤
      C*‖wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))))‖) :
    IsCoercive (exteriorMatrixForm O S a) := by
  refine ⟨α/C^2,div_pos ha.1 (sq_pos_of_pos hC),?_⟩
  intro u
  have hsq := pow_le_pow_left₀ (norm_nonneg u) (hP u) 2
  rw [mul_pow] at hsq
  calc
    (α/C^2)*‖u‖*‖u‖ = (α/C^2)*‖u‖^2 := by ring
    _ ≤ (α/C^2)*(C^2 *
        ‖wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))))‖^2) :=
      mul_le_mul_of_nonneg_left hsq (div_nonneg ha.1.le (sq_nonneg _))
    _ = α * ‖wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))))‖^2 := by
      field_simp [hC.ne']
    _ ≤ _ := exteriorMatrixForm_elliptic_gradient_bound O S a ha u

end WeightedCalderon.PhysicalExterior
