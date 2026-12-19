module

public import JointFullNormalMatrix
public import CappedChartPositionBounds

/-! Literal native full-normal vector load and its relative budget.
The exact AE representative of the CONSTRUCTED L2 load retains both
actual position-chain families and every transverse datum Hessian.
Finite scalar algebra derives the displayed dimension factors; no
uniform load estimate is supplied. The zero-source restriction is used
only on the actual Piola core, with no global zero-source fiction.
The subsequent source specialization supplies the literal coefficient,
position-derivative and smooth-datum bounds proved in earlier leaves.
Reuse attributed native Lp finite products/sums and actual full-normal
matrix construction. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option backward.isDefEq.respectTransparency false

def fullNormalLoadValue {n : ℕ} (B Z : Fin n → Fin n → ℝ)
    (f : ℝ) (GQ GS : Fin n → Fin n → ℝ) (k i : Fin n) : ℝ :=
  (if i=k then f+(∑ l,∑ j,B l j*Z l j)+(∑ l,GS l l) else 0)+GQ i k-GS i k-
    ∑ j,B i j*Z k j

theorem fullNormalLoadValue_bound {n : ℕ} (B Z : Fin n → Fin n → ℝ)
    (GQ GS : Fin n → Fin n → ℝ) (k i : Fin n)
    (Λ H G : ℝ) (hΛ : 0≤Λ) (hH : 0≤H) (hG : 0≤G)
    (hB : ∀ a b,|B a b|≤Λ) (hZ : ∀ a b,|Z a b|≤H)
    (hQ : ∀ a b,|GQ a b|≤G) (hS : ∀ a b,|GS a b|≤G) :
    |fullNormalLoadValue B Z 0 GQ GS k i|≤
      (((n : ℝ)^2+n)*Λ*H)+((n : ℝ)+2)*G := by
  classical
  have hrow (a l : Fin n) : |∑ j,B a j*Z l j|≤(n : ℝ)*Λ*H := by
    calc
      _ ≤ ∑ j,|B a j*Z l j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n,Λ*H := Finset.sum_le_sum (fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hB a j) (hZ l j) (abs_nonneg _) hΛ)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  have hsum : |∑ l,∑ j,B l j*Z l j|≤(n : ℝ)^2*Λ*H := by
    calc
      _ ≤ ∑ l,|∑ j,B l j*Z l j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin n,(n : ℝ)*Λ*H := Finset.sum_le_sum (fun l _ => hrow l l)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  have hdiag : |∑ l,GS l l|≤(n : ℝ)*G := by
    calc
      _ ≤ ∑ l,|GS l l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin n,G := Finset.sum_le_sum (fun l _ => hS l l)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hfirst : |if i=k then 0+(∑ l,∑ j,B l j*Z l j)+(∑ l,GS l l) else 0|≤
      (n : ℝ)^2*Λ*H+(n : ℝ)*G := by
    split_ifs
    · simpa only [zero_add] using (abs_add_le _ _).trans (add_le_add hsum hdiag)
    · simp only [abs_zero]
      positivity
  unfold fullNormalLoadValue
  have h1 := norm_sub_le
    ((if i=k then 0+(∑ l,∑ j,B l j*Z l j)+(∑ l,GS l l) else 0)+GQ i k-GS i k)
    (∑ j,B i j*Z k j)
  have h2 := norm_sub_le
    ((if i=k then 0+(∑ l,∑ j,B l j*Z l j)+(∑ l,GS l l) else 0)+GQ i k) (GS i k)
  have h3 := abs_add_le
    (if i=k then 0+(∑ l,∑ j,B l j*Z l j)+(∑ l,GS l l) else 0) (GQ i k)
  simp only [Real.norm_eq_abs] at h1 h2
  nlinarith only [h1,h2,h3,hfirst,hrow i k,hQ i k,hS i k]

private theorem nativeCoefficientRowSum_apply_ae {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (X : Fin n → DerivLp n 2 Ω) (i : Fin n) :
    ((∑ j,multiplicationCoefficientOperator B i j (X j) : DerivLp n 2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => ∑ j,B i j x*X j x := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun j => multiplicationCoefficientOperator B i j (X j)),
    ae_all_iff.mpr (fun j => multiplicationCoefficientOperator_apply_ae B i j (X j))]
    with x hs hm
  rw [hs]
  exact Finset.sum_congr rfl (fun j _ => hm j)

theorem nativeFullNormalLoad_apply_ae {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (H : WkpSpaceOn n 2 2 Ω)
    (f : DerivLp n 2 Ω) (GQ GS : Fin n → Fin n → DerivLp n 2 Ω) (k : Fin n) :
    ∀ᵐ x ∂domainMeasure n Ω,∀ i,
      nativeFullNormalLoad B H f GQ GS k i x=
        fullNormalLoadValue (fun a b => B a b x) (fun a b => nativeTangentDatumRow H k a b x)
          (f x) (fun a b => GQ a b x) (fun a b => GS a b x) k i := by
  classical
  let Z := nativeTangentDatumRow H k
  let Drow (l : Fin n) : DerivLp n 2 Ω := ∑ j,multiplicationCoefficientOperator B l j (Z l j)
  let D : DerivLp n 2 Ω := ∑ l,Drow l
  let R : DerivLp n 2 Ω := ∑ l,GS l l
  let V (i : Fin n) : DerivLp n 2 Ω := ∑ j,multiplicationCoefficientOperator B i j (Z k j)
  let A (i : Fin n) : DerivLp n 2 Ω := if i=k then f+D+R else 0
  have hD : (D : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
      fun x => ∑ l,∑ j,B l j x*Z l j x := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ Drow,
      ae_all_iff.mpr (fun l => nativeCoefficientRowSum_apply_ae B (Z l) l)] with x hs hm
    change D x=_
    rw [hs]
    exact Finset.sum_congr rfl (fun l _ => hm l)
  have hR : (R : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω] fun x => ∑ l,GS l l x :=
    Lp.coeFn_fun_finsetSum Finset.univ (fun l => GS l l)
  have hV (i : Fin n) : (V i : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
      fun x => ∑ j,B i j x*Z k j x := nativeCoefficientRowSum_apply_ae B (Z k) i
  have hA (i : Fin n) : (A i : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
      fun x => if i=k then f x+D x+R x else 0 := by
    by_cases hi : i=k
    · filter_upwards [Lp.coeFn_add (f+D) R,Lp.coeFn_add f D] with x ha hb
      simp only [A,hi,ite_true]
      change (f+D+R) x=_
      change (f+D+R) x=(f+D) x+R x at ha
      change (f+D) x=f x+D x at hb
      rw [ha,hb]
    · filter_upwards [Lp.coeFn_zero ℝ 2 (domainMeasure n Ω)] with x hx
      simpa only [A,hi,ite_false,Pi.zero_apply] using! hx
  have hF (i : Fin n) : (nativeFullNormalLoad B H f GQ GS k i : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => A i x+GQ i k x-GS i k x-V i x := by
    filter_upwards [Lp.coeFn_sub (A i+GQ i k-GS i k) (V i),
      Lp.coeFn_sub (A i+GQ i k) (GS i k),Lp.coeFn_add (A i) (GQ i k)] with x hs ht ha
    change (A i+GQ i k-GS i k-V i) x=_
    change (A i+GQ i k-GS i k-V i) x=(A i+GQ i k-GS i k) x-V i x at hs
    change (A i+GQ i k-GS i k) x=(A i+GQ i k) x-GS i k x at ht
    change (A i+GQ i k) x=A i x+GQ i k x at ha
    rw [hs,ht,ha]
  filter_upwards [hD,hR,ae_all_iff.mpr hV,ae_all_iff.mpr hA,ae_all_iff.mpr hF]
    with x hd hr hv ha hf i
  rw [hf i,ha i,hd,hr,hv i]
  rfl

end WeightedCalderon.CriticalRegularity
