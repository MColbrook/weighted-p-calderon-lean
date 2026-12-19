module
public import ActualLocalNormalHessianReading
public import ActualNormalHessianAlgebraHolder
import Mathlib.Tactic
/-! The genuine scalar H2 PDE and all tangential Hessian rows construct the
ENTIRE Hessian with the unchanged prescribed Holder exponent on a true
closed halfball. The normal entry is derived by the literal scalar equation,
not supplied. Native mixed weak jets and actual positive diagonal division
are used; the scalar source is never differentiated. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_actual_local_full_hessian_holder
    (P : E) (hP : P∈HalfSpace.boundary (m+1)) {R : ℝ} (hR : 0<R)
    (A : Fin (m+1)→Fin (m+1)→WkpSpaceOn (m+1) 1 ∞ (HalfSpace.upper (m+1)))
    (U : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (hTrace : lowerOrderCLM (by omega : 1≤2) U∈
      wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := HalfSpace.upper (m+1)))
    (f0 : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hWeak : ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∉ball P R → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        ⟨lowerOrderCLM (by omega : 1≤2) U,hTrace⟩ V=⟪f0,baseCoordCLM V⟫_ℝ)
    (a da : Fin (m+1)→Fin (m+1)→E→ℝ)
    (G : Fin (m+1)→E→ℝ) (f : E→ℝ)
    (H : {i : Fin (m+1) // i≠Fin.last m}→Fin (m+1)→E→ℝ)
    (hA : ∀ i j,(wkpBaseCoordinateCLM (A i j) : E→ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P R)] a i j)
    (hDa : ∀ i j,(wkpCoordinateCLM (singleDerivIndex (m+1) i) (A i j) : E→ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P R)] da i j)
    (hG : ∀ j,(wkpBaseCoordinateCLM (h2FirstDerivativeFamily U j) : E→ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P R)] G j)
    (hf : (f0 : E→ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P R)] f)
    (hH : ∀ i j,H i j
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P R)]
        wkpCoordinateCLM (singleDerivIndex (m+1) j) (partialDerivCLM i.val U))
    {Ka Kd Kg Kf Kh γ : ℝ≥0} (hγ : 0<γ)
    (haH : ∀ i j,HolderOnWith Ka γ (a i j) (nativeClosedUpperBall P R))
    (hdaH : ∀ i j,HolderOnWith Kd γ (da i j) (nativeClosedUpperBall P R))
    (hGH : ∀ j,HolderOnWith Kg γ (G j) (nativeClosedUpperBall P R))
    (hfH : HolderOnWith Kf γ f (nativeClosedUpperBall P R))
    (hHH : ∀ i j,HolderOnWith Kh γ (H i j) (nativeClosedUpperBall P R))
    (c : ℝ) (hc : 0<c)
    (hLower : ∀ x∈nativeClosedUpperBall P R,c≤a (Fin.last m) (Fin.last m) x) :
    ∃ (C : ℝ≥0) (J : Fin (m+1)→Fin (m+1)→E→ℝ),
      (∀ i j,ContinuousOn (J i j) (closure (HalfSpace.upper (m+1)∩ball P (R/2)))) ∧
      (∀ i j,HolderOnWith C γ (J i j) (closure (HalfSpace.upper (m+1)∩ball P (R/2)))) ∧
      ∀ i j,J i j =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P (R/2))]
        wkpCoordinateCLM (singleDerivIndex (m+1) j) (h2FirstDerivativeFamily U i) := by
  classical
  let n := Fin.last m
  let N : E→ℝ := fun x => (-f x-(∑ i,∑ j,da i j x*G j x)-
    (∑ i,∑ j,a i j x*actualTangentHessianFill H i j x))/a n n x
  have hNormal (x : E) (hx : x∈HalfSpace.upper (m+1)∩ball P R) : a n n x≠0 := by
    apply ne_of_gt (hc.trans_le (hLower x ?_))
    refine ⟨?_,hx.2⟩
    change 0≤x (PDE.Common.lastIndex (n := m+1))
    exact le_of_lt hx.1
  have hNAE := actual_local_normal_hessian_reading A U hTrace f0
    (ball P R) isOpen_ball hWeak a da G f H hA hDa hG hf hH hNormal
  obtain ⟨Cn,hNH⟩ := exists_actual_normal_hessian_algebra_holder
    P hP hR a da G f H haH hdaH hGH hfH hHH c hc hLower
  let J (i j : Fin (m+1)) (x : E) :=
    if i=n ∧ j=n then N x else actualTangentHessianFill H i j x
  have hFill (i j : Fin (m+1)) :
      HolderOnWith Kh γ (actualTangentHessianFill H i j) (nativeClosedUpperBall P R) := by
    by_cases hi : i=Fin.last m
    · by_cases hj : j=Fin.last m
      · have hZero : actualTangentHessianFill H i j=(fun _ : E => (0 : ℝ)) := by
          funext x
          simp [actualTangentHessianFill,hi,hj]
        rw [hZero]
        apply actual_holderOnWith_of_norm_distance_bound
        intro x hx y hy
        simp only [sub_self,norm_zero]
        positivity
      · have hEq : actualTangentHessianFill H i j=H ⟨j,hj⟩ (Fin.last m) := by
          funext x
          simp [actualTangentHessianFill,hi,hj]
        rw [hEq]
        exact hHH ⟨j,hj⟩ (Fin.last m)
    · have hEq : actualTangentHessianFill H i j=H ⟨i,hi⟩ j := by
        funext x
        simp [actualTangentHessianFill,hi]
      rw [hEq]
      exact hHH ⟨i,hi⟩ j
  have hJH (i j : Fin (m+1)) :
      HolderOnWith (Cn+Kh) γ (J i j) (nativeClosedUpperBall P R) := by
    by_cases hij : i=n ∧ j=n
    · have he : J i j=N := by funext x; simp only [J,if_pos hij]
      rw [he]
      apply actual_holderOnWith_of_norm_distance_bound
      intro x hx y hy
      have ht : ‖N x-N y‖≤(Cn : ℝ)*dist x y^(γ : ℝ) := by
        simpa only [N,n,dist_eq_norm] using hNH.dist_le hx hy
      apply ht.trans
      exact mul_le_mul_of_nonneg_right
        (by
          change (Cn : ℝ)≤(Cn : ℝ)+(Kh : ℝ)
          exact le_add_of_nonneg_right Kh.coe_nonneg) (Real.rpow_nonneg dist_nonneg _)
    · have he : J i j=actualTangentHessianFill H i j := by
        funext x
        simp only [J,if_neg hij]
      rw [he]
      apply actual_holderOnWith_of_norm_distance_bound
      intro x hx y hy
      have ht : ‖actualTangentHessianFill H i j x-actualTangentHessianFill H i j y‖≤
          (Kh : ℝ)*dist x y^(γ : ℝ) := by
        simpa only [dist_eq_norm] using (hFill i j).dist_le hx hy
      apply ht.trans
      exact mul_le_mul_of_nonneg_right
        (by
          change (Kh : ℝ)≤(Cn : ℝ)+(Kh : ℝ)
          exact le_add_of_nonneg_left Cn.coe_nonneg) (Real.rpow_nonneg dist_nonneg _)
  have hClSub : closure (HalfSpace.upper (m+1)∩ball P (R/2))⊆
      nativeClosedUpperBall P R := by
    have hClosed : IsClosed {x : E | 0≤x (Fin.last m)} :=
      isClosed_le continuous_const (PiLp.continuous_apply (p := 2) (β := fun _ : Fin (m+1) => ℝ) (Fin.last m))
    have hUpper : closure (HalfSpace.upper (m+1)∩ball P (R/2))⊆
        {x : E | 0≤x (Fin.last m)} :=
      closure_minimal (by
        intro x hx
        change 0≤x (Fin.last m)
        exact le_of_lt hx.1) hClosed
    have hBall : closure (HalfSpace.upper (m+1)∩ball P (R/2))⊆closedBall P (R/2) :=
      closure_minimal (fun x hx => (mem_ball.mp hx.2).le) isClosed_closedBall
    intro x hx
    refine ⟨hUpper hx,?_⟩
    have hb : dist x P≤R/2 := hBall hx
    change dist x P<R
    linarith
  have hSub : HalfSpace.upper (m+1)∩ball P (R/2)⊆HalfSpace.upper (m+1)∩ball P R := by
    intro x hx
    refine ⟨hx.1,?_⟩
    have hb : dist x P<R/2 := hx.2
    change dist x P<R
    linarith
  have hMixed (i j : Fin (m+1)) :
      wkpCoordinateCLM (singleDerivIndex (m+1) i) (h2FirstDerivativeFamily U j)=
        wkpCoordinateCLM (singleDerivIndex (m+1) j) (h2FirstDerivativeFamily U i) := by
    change U.val (derivativeWordIndex [j] _ (singleDerivIndex (m+1) i))=
      U.val (derivativeWordIndex [i] _ (singleDerivIndex (m+1) j))
    rw [derivativeWordIndex_singleDerivIndex_comm (n := m+1) (m := 2) j i (by norm_num)]
  refine ⟨Cn+Kh,J,?_,?_,?_⟩
  · intro i j
    exact ((hJH i j).mono hClSub).continuousOn hγ
  · intro i j
    exact (hJH i j).mono hClSub
  · intro i j
    by_cases hi : i=n
    · subst i
      by_cases hj : j=n
      · subst j
        have he : J n n=N := by funext x; simp [J]
        rw [he]
        exact ae_restrict_of_ae_restrict_of_subset hSub hNAE
      · have he : J n j=H ⟨j,hj⟩ n := by
          funext x
          simp [J,actualTangentHessianFill,n,hj]
        rw [he,←hMixed n j]
        have ht := ae_restrict_of_ae_restrict_of_subset hSub (hH ⟨j,hj⟩ n)
        exact ht
    · have he : J i j=H ⟨i,hi⟩ j := by
        funext x
        simp [J,actualTangentHessianFill,n,hi]
      rw [he]
      exact ae_restrict_of_ae_restrict_of_subset hSub (hH ⟨i,hi⟩ j)
end WeightedCalderon.CriticalRegularity
