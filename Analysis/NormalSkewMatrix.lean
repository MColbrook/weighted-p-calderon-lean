module

public import TensorProof

/-! The ACTUAL reference-normal skew correction preserves quadratic energy.
The displayed finite real matrix A_ij-delta_jk*K_i+delta_ik*K_j is defined
literally. Its full quadratic form equals A's, while its entry bound is
Lambda+2B from real bounds on A and K. Symmetry is NOT asserted. These
are proved algebraic identities, not an assumed ellipticity certificate.
Reuse Mathlib kernel-checked finite ordered ring algebra. New proof:
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000

def normalSkewAdjustedMatrix {n : ℕ} (A : Fin n → Fin n → ℝ)
    (K : Fin n → ℝ) (k : Fin n) (i j : Fin n) : ℝ :=
  A i j-(if j=k then K i else 0)+(if i=k then K j else 0)

theorem normalSkewAdjustedMatrix_quadratic {n : ℕ}
    (A : Fin n → Fin n → ℝ) (K : Fin n → ℝ) (k : Fin n) (ξ : Fin n → ℝ) :
    (∑ i,∑ j,normalSkewAdjustedMatrix A K k i j*ξ j*ξ i)=
      ∑ i,∑ j,A i j*ξ j*ξ i := by
  classical
  have hleft : (∑ i : Fin n,∑ j : Fin n,(if j=k then K i else 0)*ξ j*ξ i)=
      ∑ i : Fin n,K i*ξ k*ξ i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hright : (∑ i : Fin n,∑ j : Fin n,(if i=k then K j else 0)*ξ j*ξ i)=
      ∑ j : Fin n,K j*ξ j*ξ k := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [normalSkewAdjustedMatrix,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [hleft,hright]
  have heq : (∑ i : Fin n,K i*ξ k*ξ i)=∑ i : Fin n,K i*ξ i*ξ k :=
    Finset.sum_congr rfl (fun i hi => by ring)
  rw [heq]
  ring

theorem normalSkewAdjustedMatrix_entry_bound {n : ℕ}
    (A : Fin n → Fin n → ℝ) (K : Fin n → ℝ) (k : Fin n) (Λ B : ℝ)
    (hA : ∀ i j,|A i j| ≤ Λ) (hK : ∀ i,|K i| ≤ B) (hB : 0 ≤ B)
    (i j : Fin n) : |normalSkewAdjustedMatrix A K k i j| ≤ Λ+2*B := by
  have hu : |(if j=k then K i else 0)| ≤ B := by split_ifs;exact hK i;simpa only [abs_zero] using hB
  have hv : |(if i=k then K j else 0)| ≤ B := by split_ifs;exact hK j;simpa only [abs_zero] using hB
  have ht := abs_add_le (A i j-(if j=k then K i else 0)) (if i=k then K j else 0)
  have hs := abs_add_le (A i j) (-(if j=k then K i else 0))
  rw [abs_neg] at hs
  change |A i j-(if j=k then K i else 0)| ≤ |A i j|+|(if j=k then K i else 0)| at hs
  unfold normalSkewAdjustedMatrix
  linarith only [ht,hs,hA i j,hu,hv]

end WeightedCalderon.CriticalRegularity
