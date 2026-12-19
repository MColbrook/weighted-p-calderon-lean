module

public import NativeFullNormalMatrix

/-! Exact position-load algebra for the genuine two-level normal strip.
The actual full-normal load is regrouped into its true reference spatial
rows. A real finite-sum identity then identifies the mixed strip terms
with the reference-position curl. This is exact algebra, with no
ellipticity, numerical bound, trace or regularity assumption.
Codex AI; attributed actual native full-normal load.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

def nativeFullReferencePositionRow {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (B : Fin n → Fin n → DerivLp n ∞ Ω)
    (H : WkpSpaceOn n 2 2 Ω)
    (GS : Fin n → Fin n → DerivLp n 2 Ω) (k i l : Fin n) :
    DerivLp n 2 Ω :=
  (∑ j,multiplicationCoefficientOperator B i j (nativeTangentDatumRow H k l j))+GS i l

theorem nativeFullNormalLoad_eq_reference_position_rows {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (B : Fin n → Fin n → DerivLp n ∞ Ω)
    (H : WkpSpaceOn n 2 2 Ω) (f : DerivLp n 2 Ω)
    (GQ GS : Fin n → Fin n → DerivLp n 2 Ω) (k i : Fin n) :
    nativeFullNormalLoad B H f GQ GS k i=
      (if i=k then f+∑ l,nativeFullReferencePositionRow B H GS k l l else 0)+
        GQ i k-nativeFullReferencePositionRow B H GS k i k := by
  classical
  unfold nativeFullNormalLoad nativeFullReferencePositionRow
  simp only [Finset.sum_add_distrib]
  by_cases hi : i=k <;> simp only [hi,ite_true,ite_false] <;> abel

theorem normal_strip_load_dot_identity {n : ℕ}
    (k : Fin n) (U : Fin n → Fin n → ℝ) (G X : Fin n → ℝ) (f : ℝ)
    (active : Prop) [Decidable active] :
    (∑ i,((if i=k then f+∑ l,U l l else 0)+G i-U i k)*
      (if active then -X i else 0))=
      (∑ i,G i*(if active then -X i else 0))+
        f*(if active then -X k else 0)-
        ∑ i,(if active then X k*U i i-X i*U i k else 0) := by
  classical
  by_cases ha : active
  · simp only [if_pos ha]
    have hd : (∑ i,(if i=k then f+∑ l,U l l else 0)*(-X i))=
        (f+∑ l,U l l)*(-X k) := by
      simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    have hU : (∑ i,U i k*(-X i))= -(∑ i,X i*U i k) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    calc
      _=(∑ i,(if i=k then f+∑ l,U l l else 0)*(-X i))+
          (∑ i,G i*(-X i))-(∑ i,U i k*(-X i)) := by
        simp only [add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
      _=_ := by
        rw [hd,hU,Finset.sum_sub_distrib,← Finset.mul_sum]
        ring
  · simp only [if_neg ha,mul_zero,Finset.sum_const_zero,add_zero,sub_zero]

end WeightedCalderon.CriticalRegularity
