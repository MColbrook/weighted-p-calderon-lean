module
public import ActualNativeNormalFluxClassicalScalar
public import ActualCoordinateScalarJet
public import ActualAmbientScalarClosedJet
import Mathlib.Tactic
/-! True Holder closed-boundary jet and actual ambient scalar extension of the
normal flux. Its missing normal derivative comes from the original weak PDE,
not an arbitrary vector extension. The recovered gradient Holder constant is
derived from the scalar source and the genuine tangential weak rows. This is
a normal-flux component theorem, not yet a solution-normal-gradient theorem.
Attributed Mathlib/PDEAtlas and reviewed actual scalar-jet/reflection proofs
reused; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7500000

theorem actual_normal_flux_recovered_gradient_continuous {n : ℕ}
    (normal : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (H : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : Continuous f) (hH : ∀ k,k ≠ normal → ∀ i,Continuous (H k i)) :
    ∀ k,Continuous (actualNormalFluxRecoveredGradient normal f H k) := by
  classical
  have hTerms : ∀ i : Fin n,Continuous (fun x => if i=normal then 0 else H i i x) := by
    intro i
    by_cases hi : i=normal
    · simpa only [hi,ite_true] using
        (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)))
    · simpa only [hi,ite_false] using hH i hi i
  have hSum : Continuous (fun x => ∑ i : Fin n,if i=normal then 0 else H i i x) :=
    continuous_finsetSum _ (fun i hi => hTerms i)
  intro k
  by_cases hk : k=normal
  · have heq : actualNormalFluxRecoveredGradient normal f H k=
        (fun x => -f x-∑ i : Fin n,if i=normal then 0 else H i i x) := by
      funext x
      exact if_pos hk
    rw [heq]
    exact hf.neg.sub hSum
  · have heq : actualNormalFluxRecoveredGradient normal f H k=H k normal := by
      funext x
      exact if_neg hk
    rw [heq]
    exact hH k hk normal

theorem actual_normal_flux_recovered_gradient_holder {n : ℕ}
    (normal : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (H : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (Cf CH β : ℝ≥0)
    (hf : HolderOnWith Cf β f K)
    (hH : ∀ k,k ≠ normal → ∀ i,HolderOnWith CH β (H k i) K) :
    ∀ k,HolderOnWith (Cf+(n : ℝ≥0)*CH+CH) β
      (actualNormalFluxRecoveredGradient normal f H k) K := by
  classical
  let T (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) := if i=normal then 0 else H i i x
  have hTerms : ∀ i,HolderOnWith CH β (T i) K := by
    intro i
    by_cases hi : i=normal
    · intro x hx y hy
      simp only [T,hi,ite_true,edist_self]
      positivity
    · simpa only [T,hi,ite_false] using hH i hi i
  intro k
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  have hp : 0 ≤ dist x y^(β : ℝ) := Real.rpow_nonneg dist_nonneg _
  have hfxy : ‖f x-f y‖ ≤ (Cf : ℝ)*dist x y^(β : ℝ) := by
    simpa only [dist_eq_norm] using hf.dist_le hx hy
  have hSumxy : ‖(∑ i,T i x)-(∑ i,T i y)‖ ≤ (n : ℝ)*(CH : ℝ)*dist x y^(β : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i : Fin n,‖T i x-T i y‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n,(CH : ℝ)*dist x y^(β : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        simpa only [dist_eq_norm] using (hTerms i).dist_le hx hy
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  by_cases hk : k=normal
  · have heq : ∀ z,actualNormalFluxRecoveredGradient normal f H k z= -f z-∑ i,T i z :=
      fun z => if_pos hk
    rw [heq x,heq y]
    have hSplit : (-f x-(∑ i,T i x))-(-f y-(∑ i,T i y))=
        -(f x-f y)-((∑ i,T i x)-(∑ i,T i y)) := by ring
    rw [hSplit]
    calc
      _ ≤ ‖f x-f y‖+‖(∑ i,T i x)-(∑ i,T i y)‖ := by
        simpa only [norm_neg] using norm_sub_le (-(f x-f y)) ((∑ i,T i x)-(∑ i,T i y))
      _ ≤ (Cf : ℝ)*dist x y^(β : ℝ)+(n : ℝ)*(CH : ℝ)*dist x y^(β : ℝ) :=
        add_le_add hfxy hSumxy
      _ ≤ _ := by
        simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast]
        nlinarith only [mul_nonneg CH.coe_nonneg hp]
  · have heq : ∀ z,actualNormalFluxRecoveredGradient normal f H k z=H k normal z :=
      fun z => if_neg hk
    rw [heq x,heq y]
    have hxy : ‖H k normal x-H k normal y‖ ≤ (CH : ℝ)*dist x y^(β : ℝ) := by
      simpa only [dist_eq_norm] using (hH k hk normal).dist_le hx hy
    have hc : (CH : ℝ) ≤ ((Cf+(n : ℝ≥0)*CH+CH : ℝ≥0) : ℝ) := by
      have hh : CH ≤ (Cf+(n : ℝ≥0)*CH)+CH :=
        le_add_of_nonneg_left (show 0 ≤ Cf+(n : ℝ≥0)*CH by positivity)
      exact_mod_cast hh
    exact hxy.trans (mul_le_mul_of_nonneg_right hc hp)

theorem exists_actual_ambient_C1_normal_flux_scalar {m : ℕ}
    (P : EuclideanSpace ℝ (Fin (m+1))) (hP : P (Fin.last m)=0)
    {R : ℝ} (hR : 0 < R)
    (Q : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (f : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hWeak : ∀ V : Wkp0SpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∉ ball P R → baseCoordCLM V x=0) →
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i V⟫_ℝ)=⟪f,baseCoordCLM V⟫_ℝ)
    (v f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hv : Continuous v) (hf0 : Continuous f0)
    (hBase : (wkpBaseCoordinateCLM (Q (Fin.last m)) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P R)] v)
    (hF : (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P R)] f0)
    (H : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hHC : ∀ k,k ≠ Fin.last m → ∀ i,Continuous (H k i))
    (hTangential : ∀ k,k ≠ Fin.last m → ∀ i,
      (wkpCoordinateCLM (singleDerivIndex (m+1) k) (Q i) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P R)] H k i)
    (Cf CH β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hfHolder : HolderOnWith Cf β f0 (closure (HalfSpace.upper (m+1)∩ball P R)))
    (hHHolder : ∀ k,k ≠ Fin.last m → ∀ i,
      HolderOnWith CH β (H k i) (closure (HalfSpace.upper (m+1)∩ball P R))) :
    ∃ (Z : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (C : ℝ≥0),
      ContDiff ℝ 1 Z ∧ HolderWith C β (fderiv ℝ Z) ∧
      EqOn Z v (closedBall P (R/8)∩{x | 0 ≤ x (Fin.last m)}) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  let G := actualNormalFluxRecoveredGradient (Fin.last m) f0 H
  have hG : ∀ k,Continuous (G k) :=
    actual_normal_flux_recovered_gradient_continuous (Fin.last m) f0 H hf0 hHC
  have hHolder := actual_normal_flux_recovered_gradient_holder
    (Fin.last m) f0 H (closure (HalfSpace.upper (m+1)∩ball P R)) Cf CH β hfHolder hHHolder
  obtain ⟨_,hDeriv⟩ := actual_native_normal_flux_classical_of_tangential_rows
    (HalfSpace.isOpen_upper (m+1)) isOpen_ball Q f (Fin.last m) hWeak
      v f0 hv hf0 hBase hF H hHC hTangential
  let C0 : ℝ≥0 := Cf+((m+1 : ℕ) : ℝ≥0)*CH+CH
  have hJet := actual_closed_scalar_jet_of_actual_continuous_gradient v G hv hG P R C0 β hHolder hDeriv
  let J := fun x : EuclideanSpace ℝ (Fin (m+1)) =>
    innerSL ℝ (WithLp.toLp 2 (fun i => G i x))
  have hJ : Continuous J := by dsimp only [J]; fun_prop
  obtain ⟨Z,C,hZ,hEq,hZH,_⟩ := exists_actual_ambient_C1_scalar_of_closed_halfspace_jet
    P hP R hR v J hJ (((m+1 : ℕ) : ℝ≥0)*C0) β hβ0 hβ1 hJet.1 hJet.2
  exact ⟨Z,C,hZ,hZH,hEq⟩

end WeightedCalderon.CriticalRegularity
