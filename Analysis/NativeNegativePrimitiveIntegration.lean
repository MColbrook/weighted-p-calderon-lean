module

public import NativeNegativePrimitiveCross
public import NativeDerivativeCutoffPairing

/-!
# Exact transfer of the true negative-tail cross term onto flux primitives

The actual Sobolev truncation cross identity and actual compact H10
integration by parts replace every occurrence of the derivative matrix
in the cutoff cross term by the genuine primitive, its logarithmic drift,
and first/second derivatives of the cutoff. The displayed row equality
is an algebraic input already proved for the actual capped primitives
and native coefficients in CappedFluxPrimitiveNativeRows. No upper norm
bound for that derivative matrix is used by this transfer theorem.
This is an exact identity, not yet a singular energy or regularity bound.
Assembly: Codex AI; reused pinned identities are
attributed in the two imported adapters.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem native_negative_tail_cross_eq_primitive_terms {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (u : WkpSpaceOn n 1 2 Ω) (κ : ℝ)
    (H : Fin n → WkpSpaceOn n 1 2 Ω) (β : DerivLp n ∞ Ω) (k : Fin n)
    (hRow : ∀ i,(∑ j : Fin n,A i j • wkpCoordinateCLM (singleDerivIndex n j) u)=
      wkpCoordinateCLM (singleDerivIndex n k) (H i)-β • wkpBaseCoordinateCLM (H i))
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hη : tsupport η.toFun ⊆ Ω) :
    let T := nativeLowerTruncation u κ
    let q : DerivLp n ∞ Ω := testFunctionLpTop η
    let d (i : Fin n) : DerivLp n ∞ Ω := partialTestFunctionLpTop η i
    nativeMatrixBilinear A (fun j => q • wkpCoordinateCLM (singleDerivIndex n j) T)
      (fun i => d i • wkpBaseCoordinateCLM T)=
      ∑ i : Fin n,(
        ⟪wkpBaseCoordinateCLM (H i),
          q • (d i • wkpCoordinateCLM (singleDerivIndex n k) T)+
          (d k • (d i • wkpBaseCoordinateCLM T)+
          q • (partialTestFunctionLpTop (Ω := Ω)
            (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η) k • wkpBaseCoordinateCLM T))⟫_ℝ+
        ⟪β • wkpBaseCoordinateCLM (H i),q • (d i • wkpBaseCoordinateCLM T)⟫_ℝ) := by
  dsimp only
  rw [native_negative_tail_matrix_cross_eq_original_flux A u κ,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hh := native_flux_primitive_derivative_cutoff_pairing hΩ.isOpen (H i)
    (nativeLowerTruncation u κ) i k η hη
  rw [hRow i,inner_sub_left]
  linarith only [hh]


end WeightedCalderon.CriticalRegularity
