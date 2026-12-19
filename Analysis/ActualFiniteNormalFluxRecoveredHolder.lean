module
public import ActualFiniteLinearJetHolder
public import ActualFiniteOrderCoordinateJetHolder
public import ActualNativeNormalFluxClassicalScalar

/-! Actual finite Ck,alpha regularity of the recovered normal-flux VECTOR is
DERIVED from the literal scalar source and true tangential weak-row readings.
The normal slot is -f minus the tangential diagonal sum; the others are
H_{j,normal}. Only the actual scalar kth jets are inputs. No higher regularity
of a desired vector/normal derivative is postulated. Constants explicit,
same exponent, all k0 included. Codex AI;
attributed actual Mathlib derivative arithmetic and reviewed finite-coordinate
assembly reused; the original normal sign is retained literally. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_finite_normal_flux_recovered_vector_holder
    {n : ℕ} (k : ℕ) (normal : Fin n) (K : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (H : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ContDiff ℝ k f) (hHC : ∀ j,j≠normal → ∀ i,ContDiff ℝ k (H j i))
    (Cf CH a : ℝ≥0)
    (hF : HolderOnWith Cf a (iteratedFDeriv ℝ k f) K)
    (hHTop : ∀ j,j≠normal → ∀ i,HolderOnWith CH a (iteratedFDeriv ℝ k (H j i)) K) :
    ContDiff ℝ k (fun x => (WithLp.toLp 2
      (fun i => actualNormalFluxRecoveredGradient normal f H i x) : EuclideanSpace ℝ (Fin n))) ∧
    HolderOnWith ((n : ℝ≥0)*(Cf+(n : ℝ≥0)*CH+CH)) a (iteratedFDeriv ℝ k
      (fun x => (WithLp.toLp 2 (fun i => actualNormalFluxRecoveredGradient normal f H i x) :
        EuclideanSpace ℝ (Fin n)))) K := by
  classical
  let T (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) := if j=normal then 0 else H j j x
  have hTC : ∀ j,ContDiff ℝ k (T j) := by
    intro j
    by_cases hj : j=normal
    · simpa only [T,hj,ite_true] using
        (contDiff_const : ContDiff ℝ k (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)))
    · simpa only [T,hj,ite_false] using hHC j hj j
  have hTH : ∀ j,HolderOnWith CH a (iteratedFDeriv ℝ k (T j)) K := by
    intro j
    by_cases hj : j=normal
    · have heq : T j=(fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) := by
        funext x;exact if_pos hj
      rw [heq]
      intro x hx y hy
      simp
    · simpa only [T,hj,ite_false] using hHTop j hj j
  have hSumC : ContDiff ℝ k (fun x => ∑ j,T j x) :=
    ContDiff.sum (fun j _ => hTC j)
  have hSumH : HolderOnWith ((n : ℝ≥0)*CH) a
      (iteratedFDeriv ℝ k (fun x => ∑ j,T j x)) K := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      actual_holder_iteratedFDeriv_finite_sum k K T hTC (fun _ => CH) a hTH
  have hNegH := actual_holder_iteratedFDeriv_neg k K f Cf a hF
  have hNormalH := actual_holder_iteratedFDeriv_sub k K (fun x => -f x)
    (fun x => ∑ j,T j x) hf.neg hSumC Cf ((n : ℝ≥0)*CH) a hNegH hSumH
  let C0 : ℝ≥0 := Cf+(n : ℝ≥0)*CH+CH
  have hCoordinateC : ∀ i,ContDiff ℝ k
      (fun x => actualNormalFluxRecoveredGradient normal f H i x) := by
    intro i
    by_cases hi : i=normal
    · simpa only [actualNormalFluxRecoveredGradient,hi,ite_true,T] using hf.neg.sub hSumC
    · simpa only [actualNormalFluxRecoveredGradient,hi,ite_false] using hHC i hi normal
  have hCoordinateH : ∀ i,HolderOnWith C0 a (iteratedFDeriv ℝ k
      (fun x => actualNormalFluxRecoveredGradient normal f H i x)) K := by
    intro i
    by_cases hi : i=normal
    · have hC : Cf+(n : ℝ≥0)*CH≤C0 := le_add_of_nonneg_right (show (0 : ℝ≥0)≤CH from by positivity)
      simpa only [actualNormalFluxRecoveredGradient,hi,ite_true,T] using hNormalH.mono_const hC
    · have hC : CH≤C0 := le_add_of_nonneg_left (by positivity)
      simpa only [actualNormalFluxRecoveredGradient,hi,ite_false] using
        (hHTop i hi normal).mono_const hC
  have hVector := actual_finite_scalar_coordinate_Ck_holder_assembly k K
    (fun i x => actualNormalFluxRecoveredGradient normal f H i x)
    hCoordinateC (fun _ => C0) a hCoordinateH
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,C0] using hVector

end WeightedCalderon.CriticalRegularity
