module
public import NativeShearedOddMeanEnergy
public import ActualUniformLocalBoundaryFullMeanSquare
import Mathlib.Tactic

/-! ORIGINAL local linear Dirichlet PDE -> ORIGINAL physical boundary
mean-square gradient decay, with constants BEFORE ALL centres, Lp realizations,
states and forcings, controlled by ORIGINAL global gradient energy.
Actual compact SPD normalization, local reflection, finite forcing baseline,
true physical oscillation transport and true global energy bounds are composed.
No transformed PDE/Holder/oscillation/energy certificate is supplied.
This is a genuine original-gradient Campanato estimate, not yet its pointwise
closure-C1 reconstruction. Attributed pinned Mathlib/PDEAtlas and separately
AI-reviewed project comparison/shear/reflection proofs reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev InnerProductSpace
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem exists_actual_uniform_original_boundary_full_meanSquare_decay
    {q : ℝ≥0∞} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then Inequalities.pStar (m+1) 2 else 4 : ℝ≥0))
    (A : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (Kset : Set (EuclideanSpace ℝ (Fin (m+1)))) (hCompact : IsCompact Kset)
    (hCont : ContinuousOn (fun P => (fun i j => A i j P :
      Matrix (Fin (m+1)) (Fin (m+1)) ℝ)) Kset)
    (hPos : ∀ P ∈ Kset,Matrix.PosDef (fun i j => A i j P))
    (K M γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (B0 : ℝ) (hB0 : 0 ≤ B0)
    {R : ℝ} (hR : 0 < R)
    (hA : ∀ z : EuclideanSpace ℝ (Fin m),joinTangentialNormal (z,0) ∈ Kset →
      ∀ i j, ∀ y ∈
        {y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)} ∩
          ball (joinTangentialNormal (z,0)) R,
        ‖A i j y - A i j (joinTangentialNormal (z,0))‖ ≤
          (K : ℝ) * dist y (joinTangentialNormal (z,0)) ^ (γ : ℝ)) :
    ∃ τ C : ℝ, 0 < τ ∧ τ ≤ R ∧ 0 < C ∧
      ∀ z : EuclideanSpace ℝ (Fin m),joinTangentialNormal (z,0) ∈ Kset →
      ∀ a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)),
      (∀ i j, (a i j : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] A i j) →
      ∀ (U : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
        (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
        (f : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ),
      (∀ i, (F i : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f i) →
      (∀ i, ∀ y ∈
        {y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)} ∩
          ball (joinTangentialNormal (z,0)) R,
        ‖f i y - f i (joinTangentialNormal (z,0))‖ ≤
          (M : ℝ) * dist y (joinTangentialNormal (z,0)) ^ (γ : ℝ)) →
      (∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
        (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          x ∉ ball (joinTangentialNormal (z,0)) R →
            wkpBaseCoordinateCLM
              (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x = 0) →
        variableCoeffForm (multiplicationCoefficientOperator a) U V =
          ∑ i, ⟪F i,derivCoordCLM i V⟫_ℝ) →
      (∀ j : Fin (m+1),∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (z,0)) R →
          ‖wkpCoordinateCLM (singleDerivIndex (m+1) j)
            (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x‖ ≤ B0) →
      let P := joinTangentialNormal (z,0)
      ∀ t : ℝ,0 < t → t ≤ τ → ∀ k : Fin (m+1),
        (⨍ x in ball P t,
          ‖wkpCoordinateCLM (singleDerivIndex (m+1) k)
            (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x -
            ⨍ y in ball P t,wkpCoordinateCLM (singleDerivIndex (m+1) k)
              (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) y
                ∂domainMeasure (m+1) (HalfSpace.upper (m+1))‖^2
                  ∂domainMeasure (m+1) (HalfSpace.upper (m+1))) ≤
        C*t^(2*(γ : ℝ)) := by
  obtain ⟨Ld,ρ,C0,hLd,hρ,hρR,hC0,hDecay⟩ :=
    exists_actual_uniform_local_boundary_full_meanSquare_decay
      hq2 hq A Kset hCompact hCont hPos K M γ hγ0 hγ1 B0 hB0 hR hA
  obtain ⟨α,Λ,L,Wb,hα,hΛ,hL,hWb,hBounds⟩ :=
    exists_actual_compact_normalized_native_frozen_bounds
      Kset hCompact (fun P => (fun i j => A i j P)) hCont hPos
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let τ := ρ/L
  let D := 2*L^(m+3)*((m+1 : ℕ) : ℝ)*C0*L^(2*(γ : ℝ))
  let C := max D 1
  have hτ : 0 < τ := div_pos hρ hLp
  have hτR : τ ≤ R :=
    (div_le_self hρ.le hL).trans (hρR.trans (div_le_self hR.le hLd))
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨τ,C,hτ,hτR,hC,?_⟩
  intro z hz
  let P := joinTangentialNormal (z,0)
  let v := nativeFrozenNormalizingShear (fun i j => A i j P)
  have hvL : nativeNormalShearRadiusFactor v ≤ L := (hBounds P hz).2.2.2.1
  obtain ⟨hρRv,hHere⟩ := hDecay z hz
  intro a hArep U F f hF hf hU hGradBound
  have hRaw := hHere a hArep U F f hF hf hU hGradBound
  let W := nativeOddH10 (nativeNormalShearH10 v U)
  let Vloc := ball P (R/nativeNormalShearRadiusFactor v)
  let hsub : Vloc⊆(Set.univ : Set (EuclideanSpace ℝ (Fin (m+1)))) := subset_univ _
  let Zloc : H1SpaceOn (m+1) Vloc := restrictCLM isOpen_ball.measurableSet hsub W
  let Φ := fun t (k : Fin (m+1)) =>
    ⨍ x in ball P t,
      ‖wkpCoordinateCLM (singleDerivIndex (m+1) k)
        (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x -
        ⨍ y in ball P t,wkpCoordinateCLM (singleDerivIndex (m+1) k)
          (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) y
            ∂domainMeasure (m+1) (HalfSpace.upper (m+1))‖^2
              ∂domainMeasure (m+1) (HalfSpace.upper (m+1))
  let Ψ := fun r (j : Fin (m+1)) =>
    ⨍ x in ball P r,
      ‖wkpCoordinateCLM (singleDerivIndex (m+1) j) W x -
        ⨍ y in ball P r,wkpCoordinateCLM (singleDerivIndex (m+1) j) W y‖^2
  have hballρ : ball P ρ⊆Vloc := ball_subset_ball hρRv
  have hMean (s : Set (EuclideanSpace ℝ (Fin (m+1)))) (hs : s ⊆ Vloc)
      (j : Fin (m+1)) :
      (⨍ x in s,wkpCoordinateCLM (singleDerivIndex (m+1) j) Zloc x) =
        ⨍ x in s,wkpCoordinateCLM (singleDerivIndex (m+1) j) W x :=
    setAverage_comp_gradient_restrict isOpen_ball.measurableSet hsub W j hs (fun x => x)
  have hOsc (s : Set (EuclideanSpace ℝ (Fin (m+1)))) (hs : s ⊆ Vloc)
      (j : Fin (m+1)) :
      (⨍ x in s,‖wkpCoordinateCLM (singleDerivIndex (m+1) j) Zloc x -
        ⨍ y in s,wkpCoordinateCLM (singleDerivIndex (m+1) j) Zloc y‖^2) =
      (⨍ x in s,‖wkpCoordinateCLM (singleDerivIndex (m+1) j) W x -
        ⨍ y in s,wkpCoordinateCLM (singleDerivIndex (m+1) j) W y‖^2) := by
    rw [hMean s hs j]
    exact setAverage_comp_gradient_restrict isOpen_ball.measurableSet hsub W j hs
      (fun x => ‖x-⨍ y in s,wkpCoordinateCLM (singleDerivIndex (m+1) j) W y‖^2)
  dsimp only
  intro t ht htτ k
  let rActual := nativeNormalShearRadiusFactor v*t
  have hrActual : 0 < rActual := mul_pos (nativeNormalShearRadiusFactor_pos v) ht
  have hTprod : t*L ≤ ρ := (le_div_iff₀ hLp).mp htτ
  have hrLe : rActual ≤ ρ :=
    (mul_le_mul_of_nonneg_right hvL ht.le).trans (by nlinarith only [hTprod])
  have hballr : ball P rActual⊆Vloc := (ball_subset_ball hrLe).trans hballρ
  have hEach (j : Fin (m+1)) : Ψ rActual j ≤ C0*rActual^(2*(γ : ℝ)) := by
    calc
      _ = (⨍ x in ball P rActual,
        ‖wkpCoordinateCLM (singleDerivIndex (m+1) j) Zloc x-
          ⨍ y in ball P rActual,wkpCoordinateCLM (singleDerivIndex (m+1) j) Zloc y‖^2) :=
        (hOsc (ball P rActual) hballr j).symm
      _ ≤ _ := hRaw rActual hrActual hrLe j
  have hSum : (∑ j : Fin (m+1),Ψ rActual j) ≤
      ((m+1 : ℕ) : ℝ)*(C0*rActual^(2*(γ : ℝ))) := by
    calc
      _ ≤ ∑ _ : Fin (m+1),C0*rActual^(2*(γ : ℝ)) :=
        Finset.sum_le_sum (fun j _ => hEach j)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hRadius : rActual/nativeNormalShearRadiusFactor v=t := by
    dsimp only [rActual]
    field_simp [(nativeNormalShearRadiusFactor_pos v).ne']
  have hPhys : Φ t k ≤
      2*nativeNormalShearRadiusFactor v^(m+3)*∑ j : Fin (m+1),Ψ rActual j := by
    have hh := native_original_gradient_halfball_meanSquare_uniform_geometry
      v z hrActual U k
    rw [hRadius] at hh
    exact hh
  have hPow : rActual^(2*(γ : ℝ)) ≤ L^(2*(γ : ℝ))*t^(2*(γ : ℝ)) := by
    have hh := Real.rpow_le_rpow hrActual.le
      (mul_le_mul_of_nonneg_right hvL ht.le) (by positivity : 0 ≤ 2*(γ : ℝ))
    rw [Real.mul_rpow hLp.le ht.le] at hh
    exact hh
  have hFactor : 2*nativeNormalShearRadiusFactor v^(m+3) ≤ 2*L^(m+3) :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (nativeNormalShearRadiusFactor_pos v).le hvL (m+3)) (by norm_num)
  change Φ t k ≤ C*t^(2*(γ : ℝ))
  calc
    _ ≤ (2*nativeNormalShearRadiusFactor v^(m+3))*
        (((m+1 : ℕ) : ℝ)*(C0*rActual^(2*(γ : ℝ)))) :=
      hPhys.trans (mul_le_mul_of_nonneg_left hSum
        (mul_nonneg (by norm_num) (pow_nonneg (nativeNormalShearRadiusFactor_pos v).le _)))
    _ ≤ (2*L^(m+3))*(((m+1 : ℕ) : ℝ)*(C0*rActual^(2*(γ : ℝ)))) :=
      mul_le_mul_of_nonneg_right hFactor (by positivity)
    _ ≤ (2*L^(m+3))*(((m+1 : ℕ) : ℝ)*(C0*(L^(2*(γ : ℝ))*t^(2*(γ : ℝ))))) := by
      gcongr
    _ = D*t^(2*(γ : ℝ)) := by dsimp only [D]; ring
    _ ≤ C*t^(2*(γ : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left D 1) (Real.rpow_nonneg ht.le _)

end WeightedCalderon.CriticalRegularity
end
