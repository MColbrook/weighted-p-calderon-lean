module

public import SourceAllGradientRows
public import NativeL2FluxDifferentiation
public import NativeComponentLoadZero
public import NativePositiveMatrixEnergy

/-! Genuine component equations from actual H1 flux rows.
The negative sum of the true weak divergence rows constructs the scalar
load. Native H10 density differentiates its equation in every coordinate.
The displayed matrix equation retains that load globally; it disappears
only for the actual cutoff test on an equality-zero source core.
No globally altered PDE, reflected equation or boundary trace is assumed.
Reuse: NativeFluxOwnLoad and actual graph/cutoff proofs by Codex AI
Codex AI; NativeL2FluxDifferentiation by Codex AI
Codex AI; pinned PDEAtlas native weak graphs and H10 density
(Apache-2.0, 5667695a5658fd715b2b0066e961f33fe056b258).
New assembly: Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

theorem native_component_own_load_H10_matrix_equation {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (Q : Fin n → WkpSpaceOn n 1 2 Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (G : Fin n → DerivLp n 2 Ω) (N : WkpSpaceOn n 1 2 Ω)
    (l : Fin n)
    (hrow : ∀ i,wkpCoordinateCLM (singleDerivIndex n l) (Q i)=
      (∑ j,multiplicationCoefficientOperator A i j
        (wkpCoordinateCLM (singleDerivIndex n j) N))+G i)
    (v : H10SpaceOn n Ω) :
    nativeMatrixBilinear A (fun j => wkpCoordinateCLM (singleDerivIndex n j) N)
      (fun i => derivCoordCLM i v)=
      -⟪nativeFluxOwnLoad Q,derivCoordCLM l v⟫_ℝ-
        ∑ i,⟪G i,derivCoordCLM i v⟫_ℝ := by
  have h := native_H1_L2_weak_pairing_differentiated Q (nativeFluxOwnLoad Q)
    (native_flux_own_load_weak_equation Q) l v
  simp_rw [hrow,inner_add_left,sum_inner] at h
  rw [Finset.sum_add_distrib] at h
  unfold nativeMatrixBilinear
  linarith only [h]

theorem native_component_source_core_cutoff_matrix_equation {m : ℕ}
    (Q : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (G : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (N T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (l : Fin (m+1))
    (η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
    (hv : ∀ i,derivCoordCLM i v=
      testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (squaredCutoff η) •
        wkpCoordinateCLM (singleDerivIndex (m+1) i) T+
      (2 : ℝ) • (testFunctionLpTop (Ω := HalfSpace.upper (m+1))
        (nativeCutoffDerivativeProduct η i) • wkpBaseCoordinateCLM T))
    (hrow : ∀ i,wkpCoordinateCLM (singleDerivIndex (m+1) l) (Q i)=
      (∑ j,multiplicationCoefficientOperator A i j
        (wkpCoordinateCLM (singleDerivIndex (m+1) j) N))+G i)
    (hzero : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      η.toFun x ≠ 0 → nativeFluxOwnLoad Q x=0) :
    nativeMatrixBilinear A
      (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) N)
      (fun i => derivCoordCLM i v)=
        -(∑ i,⟪G i,derivCoordCLM i v⟫_ℝ) := by
  have h := native_component_own_load_H10_matrix_equation Q A G N l hrow v
  obtain ⟨h1,h2⟩ :=
    native_component_strip_scalar_source_terms_zero (nativeFluxOwnLoad Q) T l η hzero
  have hz : ⟪nativeFluxOwnLoad Q,derivCoordCLM l v⟫_ℝ=0 := by
    rw [hv,inner_add_right,inner_smul_right,h1,h2]
    ring
  rw [hz,neg_zero,zero_sub] at h
  exact h

theorem native_all_gradient_source_core_cutoff_matrix_equation {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1)))
      (EuclideanSpace ℝ (Fin (m+1))))
    (p ε L : ℝ) (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin (m+1))))
    (θ η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) →
      EuclideanSpace ℝ (Fin (m+1))) (C : ℝ≥0)
    (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hsys : NativeAllGradientRowSystemOn E p ε L b K θ W H J C Q S A B GQ GS)
    (l : Fin (m+1)) (T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
    (hv : ∀ i,derivCoordCLM i v=
      testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (squaredCutoff η) •
        wkpCoordinateCLM (singleDerivIndex (m+1) i) T+
      (2 : ℝ) • (testFunctionLpTop (Ω := HalfSpace.upper (m+1))
        (nativeCutoffDerivativeProduct η i) • wkpBaseCoordinateCLM T))
    (hzero : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      η.toFun x ≠ 0 → nativeFluxOwnLoad Q x=0) :
    nativeMatrixBilinear A
      (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j)
        (partialDerivCLM l (W+H))) (fun i => derivCoordCLM i v)=
        -(∑ i,⟪GQ i l,derivCoordCLM i v⟫_ℝ) :=
  native_component_source_core_cutoff_matrix_equation Q A (fun i => GQ i l)
    (partialDerivCLM l (W+H)) T l η v hv (fun i => hsys.2 i l) hzero

end WeightedCalderon.CriticalRegularity
