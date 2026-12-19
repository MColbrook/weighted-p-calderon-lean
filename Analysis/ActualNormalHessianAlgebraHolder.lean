module
public import ActualNormalHessianHolderArithmetic
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

def actualTangentHessianFill
    (H : {i : Fin (m+1) // i≠Fin.last m}→Fin (m+1)→E→ℝ)
    (i j : Fin (m+1)) (x : E) : ℝ :=
  if hi : i=Fin.last m then
    if hj : j=Fin.last m then 0 else H ⟨j,hj⟩ (Fin.last m) x
  else H ⟨i,hi⟩ j x

theorem exists_actual_normal_hessian_algebra_holder
    (P : E) (hP : P∈SobolevSpace.HalfSpace.boundary (m+1))
    {R : ℝ} (hR : 0<R)
    (a da : Fin (m+1)→Fin (m+1)→E→ℝ)
    (G : Fin (m+1)→E→ℝ) (f : E→ℝ)
    (H : {i : Fin (m+1) // i≠Fin.last m}→Fin (m+1)→E→ℝ)
    {Ka Kd Kg Kf Kh γ : ℝ≥0}
    (ha : ∀ i j,HolderOnWith Ka γ (a i j) (nativeClosedUpperBall P R))
    (hda : ∀ i j,HolderOnWith Kd γ (da i j) (nativeClosedUpperBall P R))
    (hG : ∀ j,HolderOnWith Kg γ (G j) (nativeClosedUpperBall P R))
    (hf : HolderOnWith Kf γ f (nativeClosedUpperBall P R))
    (hH : ∀ i j,HolderOnWith Kh γ (H i j) (nativeClosedUpperBall P R))
    (c : ℝ) (hc : 0<c)
    (hLower : ∀ x∈nativeClosedUpperBall P R,c≤a (Fin.last m) (Fin.last m) x) :
    ∃ C : ℝ≥0,HolderOnWith C γ
      (fun x => (-f x-(∑ i,∑ j,da i j x*G j x)-
        (∑ i,∑ j,a i j x*actualTangentHessianFill H i j x))/
          a (Fin.last m) (Fin.last m) x)
      (nativeClosedUpperBall P R) := by
  classical
  let S := nativeClosedUpperBall P R
  let n := Fin.last m
  let FH := actualTangentHessianFill H
  have hFill (i j : Fin (m+1)) : HolderOnWith Kh γ (FH i j) S := by
    by_cases hi : i=Fin.last m
    · by_cases hj : j=Fin.last m
      · apply actual_holderOnWith_of_norm_distance_bound
        intro x hx y hy
        simp only [FH,actualTangentHessianFill,dif_pos hi,dif_pos hj,sub_self,norm_zero]
        positivity
      · have hEq : FH i j=H ⟨j,hj⟩ (Fin.last m) := by
          funext x
          simp only [FH,actualTangentHessianFill,dif_pos hi,dif_neg hj]
        rw [hEq]
        exact hH ⟨j,hj⟩ (Fin.last m)
    · have hEq : FH i j=H ⟨i,hi⟩ j := by
        funext x
        simp only [FH,actualTangentHessianFill,dif_neg hi]
      rw [hEq]
      exact hH ⟨i,hi⟩ j
  have hZero : HolderOnWith (0 : ℝ≥0) γ (fun _ : E => (0 : ℝ)) S := by
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    simp
  obtain ⟨Cd,hd⟩ := exists_actual_flat_scalar_commutator_holder
    P hP hR da G f hda hG hf n
  have hOff (i : Fin (m+1)) :
      ∃ C : ℝ≥0,HolderOnWith C γ (fun x => -(∑ j,a i j x*FH i j x)) S := by
    obtain ⟨C,hC⟩ := exists_actual_flat_scalar_commutator_holder
      P hP hR a (fun j => FH i j) (fun _ => 0) ha (hFill i) hZero n
    refine ⟨C,?_⟩
    simpa only [ite_self,sub_zero] using hC i
  choose Co hCo using hOff
  let D (i : Fin (m+1)) (x : E) :=
    -(∑ j,da i j x*G j x)-(if i=n then f x else 0)
  let O (i : Fin (m+1)) (x : E) := -(∑ j,a i j x*FH i j x)
  let Num (x : E) := -f x-(∑ i,∑ j,da i j x*G j x)-
    (∑ i,∑ j,a i j x*FH i j x)
  have hEach (i : Fin (m+1)) : HolderOnWith (Cd+Co i) γ
      (fun x => D i x+O i x) S :=
    actual_normal_hessian_holder_add S (D i) (O i) (hd i) (hCo i)
  let Cn : ℝ≥0 := ∑ i,(Cd+Co i)
  have hSum := actual_normal_hessian_holder_finite_sum S
    (fun i x => D i x+O i x) (fun i => Cd+Co i) γ hEach
  have hNum : HolderOnWith Cn γ Num S := by
    convert hSum using 1
    funext x
    simp only [Num,D,O,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
    simp
    ring
  let Ci : ℝ≥0 := Real.toNNReal ((Ka : ℝ)/(c*c))
  have hInv : HolderOnWith Ci γ
      (fun x => (a n n x)⁻¹) S :=
    actual_normal_hessian_holder_reciprocal S (a n n) (ha n n) c hc hLower
  let Mn : ℝ≥0 := Real.toNNReal (‖Num P‖+(Cn : ℝ)*R^(γ : ℝ))
  let Mi : ℝ≥0 := Real.toNNReal (‖(a n n P)⁻¹‖+(Ci : ℝ)*R^(γ : ℝ))
  have hMn (x : E) (hx : x∈S) : ‖Num x‖≤(Mn : ℝ) := by
    dsimp only [Mn]
    rw [Real.coe_toNNReal _ (by positivity)]
    exact actual_flat_holder_norm_le P hP hR Num hNum x hx
  have hMi (x : E) (hx : x∈S) : ‖(a n n x)⁻¹‖≤(Mi : ℝ) := by
    dsimp only [Mi]
    rw [Real.coe_toNNReal _ (by positivity)]
    exact actual_flat_holder_norm_le P hP hR (fun x => (a n n x)⁻¹) hInv x hx
  let B : ℝ→L[ℝ]ℝ→L[ℝ]ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  refine ⟨‖B‖₊*(Mn*Ci+Mi*Cn),?_⟩
  simpa only [Num,FH,n,div_eq_mul_inv,B,ContinuousLinearMap.lsmul_apply,smul_eq_mul] using
    holderOnWith_bilinear_of_bounds B S Num (fun x => (a n n x)⁻¹)
      Cn Ci Mn Mi γ hNum hInv hMn hMi
end WeightedCalderon.CriticalRegularity
