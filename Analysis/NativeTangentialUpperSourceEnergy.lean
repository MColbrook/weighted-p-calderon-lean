module

public import NativeComponentOwnLoadEquation
public import TangentialDatumUpperTail
public import HalfspaceRelativeNormalEnergy

/-! True tangential upper-tail source testing and constitutive-scale energy.
The actual H2 affine datum constructs a genuine H10 hard-tail test on
the local face window. The differentiated H1 flux equation is tested
with that graph and its own load vanishes only on the proved source core.
The actual nonsymmetric one-test energy then cancels its common positive
constitutive scale. No ALL-H1 tangent equation, reflected PDE, unknown
gradient trace continuity or test/energy certificate is assumed.
The displayed coefficient/load bounds remain explicit at this generic
stage; actual source-native structural bounds are a later specialization.
Reuse attributed accepted native source/cutoff proofs by Codex AI
Codex AI and nonsymmetric energy by Codex AI
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient WeightedCalderon.Extension
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

theorem native_tangential_upper_source_cutoff_equation {m : ℕ}
    (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (hW : lowerOrderCLM (by omega : 1 ≤ 2) W ∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hH : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f)
    (l : Fin (m+1)) (hl : l ≠ PDE.Common.lastIndex (n := m+1))
    (η θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (k : ℝ) (hk : 0 ≤ k)
    (hθ : ∀ y : EuclideanSpace ℝ (Fin m),η.toFun (SobolevSpace.Trace.HalfSpace.joinTangentialNormal (y,0)) ≠ 0 →
      θ.toFun (SobolevSpace.Trace.HalfSpace.joinTangentialNormal (y,0))=1)
    (hdatum : ∀ y : EuclideanSpace ℝ (Fin m),η.toFun (SobolevSpace.Trace.HalfSpace.joinTangentialNormal (y,0)) ≠ 0 →
      PDE.partialDeriv l f (SobolevSpace.Trace.HalfSpace.joinTangentialNormal (y,0)) ≤ k)
    (Q : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (G : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hrow : ∀ i,wkpCoordinateCLM (singleDerivIndex (m+1) l) (Q i)=
      (∑ j,multiplicationCoefficientOperator A i j
        (wkpCoordinateCLM (singleDerivIndex (m+1) j) (partialDerivCLM l (W+H))))+G i)
    (hzero : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      η.toFun x ≠ 0 → nativeFluxOwnLoad Q x=0) :
    let N := partialDerivCLM l (W+H);
    let T := halfspaceUpperTailState k hk N;
    nativeMatrixBilinear A (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) N)
      (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i)
        (cutoffCLM (squaredCutoff η) T))=
      -(∑ i,⟪G i,wkpCoordinateCLM (singleDerivIndex (m+1) i)
        (cutoffCLM (squaredCutoff η) T)⟫_ℝ) := by
  intro N T
  obtain ⟨v,hv,hvd⟩ := exists_actual_tangential_datum_upper_cutoff_test
    W H hW f hf hH l hl η θ k hk hθ hdatum
  have he := native_component_source_core_cutoff_matrix_equation
    Q A G N T l η v hvd hrow hzero
  change nativeMatrixBilinear A
    (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) N)
    (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) v.val)=
    -(∑ i,⟪G i,wkpCoordinateCLM (singleDerivIndex (m+1) i) v.val⟫_ℝ) at he
  rw [hv] at he
  exact he

theorem native_tangential_upper_source_relative_caccioppoli {m : ℕ}
    (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (hW : lowerOrderCLM (by omega : 1 ≤ 2) W ∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hH : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f)
    (l : Fin (m+1)) (hl : l ≠ PDE.Common.lastIndex (n := m+1))
    (η θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (k : ℝ) (hk : 0 ≤ k)
    (hθ : ∀ y : EuclideanSpace ℝ (Fin m),η.toFun (SobolevSpace.Trace.HalfSpace.joinTangentialNormal (y,0)) ≠ 0 →
      θ.toFun (SobolevSpace.Trace.HalfSpace.joinTangentialNormal (y,0))=1)
    (hdatum : ∀ y : EuclideanSpace ℝ (Fin m),η.toFun (SobolevSpace.Trace.HalfSpace.joinTangentialNormal (y,0)) ≠ 0 →
      PDE.partialDeriv l f (SobolevSpace.Trace.HalfSpace.joinTangentialNormal (y,0)) ≤ k)
    (Q : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (G : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hrow : ∀ i,wkpCoordinateCLM (singleDerivIndex (m+1) l) (Q i)=
      (∑ j,multiplicationCoefficientOperator A i j
        (wkpCoordinateCLM (singleDerivIndex (m+1) j) (partialDerivCLM l (W+H))))+G i)
    (hzero : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      η.toFun x ≠ 0 → nativeFluxOwnLoad Q x=0)
    (E : Set (EuclideanSpace ℝ (Fin (m+1)))) (hE : MeasurableSet E)
    (hμE : domainMeasure (m+1) (HalfSpace.upper (m+1)) E ≠ (⊤ : ENNReal))
    (α Λ σ M μ : ℝ) (hα : 0 < α) (hΛ : 0 ≤ Λ) (hσ : 0 < σ)
    (hM : 0 ≤ M) (hμ : 0 ≤ μ)
    (hEll : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ E → k < wkpBaseCoordinateCLM (partialDerivCLM l (W+H)) x →
      ∀ ξ : Fin (m+1) → ℝ,(α*σ)*(∑ i,ξ i*ξ i) ≤ ∑ i,∑ j,A i j x*ξ j*ξ i)
    (hA : ∀ i j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ E → k < wkpBaseCoordinateCLM (partialDerivCLM l (W+H)) x → ‖A i j x‖ ≤ Λ*σ)
    (hG : ∀ i,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ E → k < wkpBaseCoordinateCLM (partialDerivCLM l (W+H)) x → ‖G i x‖ ≤ M*σ*(μ+1))
    (hη : ∀ x,0 ≤ η x ∧ η x ≤ 1) (hηE : tsupport η.toFun ⊆ E)
    (Kη : ℝ) (hKη : 0 ≤ Kη) (hDη : ∀ x,‖fderiv ℝ η.toFun x‖ ≤ Kη) :
    let N := partialDerivCLM l (W+H);
    let T := halfspaceUpperTailState k hk N;
    α^2*‖wkpGradientCLM (cutoffCLM η T)‖^2 ≤
      (16*((((m+1 : ℕ) : ℝ)^2)*max Λ α)^2+6*α^2)*(m+1)*Kη^2*
        (∫ x in E,‖wkpBaseCoordinateCLM T x‖^2 ∂domainMeasure (m+1) (HalfSpace.upper (m+1)))+
      8*(m+1)*M^2*(μ+1)^2*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (E ∩ {x | k < wkpBaseCoordinateCLM N x}) := by
  have he := native_tangential_upper_source_cutoff_equation
    W H hW f hf hH l hl η θ k hk hθ hdatum Q A G hrow hzero
  exact halfspace_window_relative_H1_normal_caccioppoli E hE hμE A G
    (partialDerivCLM l (W+H)) k hk α Λ σ M μ hα hΛ hσ hM hμ
    hEll hA η hη hηE he Kη hKη hDη hG

end WeightedCalderon.CriticalRegularity
