module
public import NativeShearedOddMeanEnergy
public import ActualUniformLocalBoundaryMeanSquare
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

theorem exists_actual_uniform_original_boundary_meanSquare_decay
    {q : ℝ≥0∞} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then Inequalities.pStar (m+1) 2 else 4 : ℝ≥0))
    (A : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (Kset : Set (EuclideanSpace ℝ (Fin (m+1)))) (hCompact : IsCompact Kset)
    (hCont : ContinuousOn (fun P => (fun i j => A i j P :
      Matrix (Fin (m+1)) (Fin (m+1)) ℝ)) Kset)
    (hPos : ∀ P ∈ Kset,Matrix.PosDef (fun i j => A i j P))
    (K M γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ < 1)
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
      let P := joinTangentialNormal (z,0)
      ∀ t : ℝ,0 < t → t ≤ τ → ∀ k : Fin (m+1),
        (⨍ x in ball P t,
          ‖wkpCoordinateCLM (singleDerivIndex (m+1) k)
            (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x -
            ⨍ y in ball P t,wkpCoordinateCLM (singleDerivIndex (m+1) k)
              (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) y
                ∂domainMeasure (m+1) (HalfSpace.upper (m+1))‖^2
                  ∂domainMeasure (m+1) (HalfSpace.upper (m+1))) ≤
        C * t^(γ : ℝ) *
          ((∑ j : Fin (m+1),‖wkpCoordinateCLM (singleDerivIndex (m+1) j)
            (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))‖^2) + 1) := by
  obtain ⟨Ld,ρ,C0,hLd,hρ,hρR,hC0,hDecay⟩ :=
    exists_actual_uniform_local_boundary_meanSquare_decay
      hq2 hq A Kset hCompact hCont hPos K M γ hγ0 hγ1 hR hA
  obtain ⟨α,Λ,L,Wb,hα,hΛ,hL,hWb,hBounds⟩ :=
    exists_actual_compact_normalized_native_frozen_bounds
      Kset hCompact (fun P => (fun i j => A i j P)) hCont hPos
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let τ := ρ/L
  let Apre := (volume.real (ball (0 : EuclideanSpace ℝ (Fin (m+1))) ρ))⁻¹ *
    nativeParityL2OperatorBound (m+1)^2 * ((m+1 : ℕ) : ℝ)^2
  let Cen := Apre * L^2
  let D := 2 * L^(m+3) * ((m+1 : ℕ) : ℝ) * C0 *
    (L/ρ)^(γ : ℝ) * (Cen+1)
  let C := max D 1
  have hτ : 0 < τ := div_pos hρ hLp
  have hτR : τ ≤ R :=
    (div_le_self hρ.le hL).trans (hρR.trans (div_le_self hR.le hLd))
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hApre : 0 ≤ Apre :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (sq_nonneg _)) (sq_nonneg _)
  have hCen : 0 ≤ Cen := mul_nonneg hApre (sq_nonneg _)
  refine ⟨τ,C,hτ,hτR,hC,?_⟩
  intro z hz
  let P := joinTangentialNormal (z,0)
  let v := nativeFrozenNormalizingShear (fun i j => A i j P)
  have hvL : nativeNormalShearRadiusFactor v ≤ L := (hBounds P hz).2.2.2.1
  obtain ⟨hρRv,hHere⟩ := hDecay z hz
  intro a hArep U F f hF hf hU
  have hRaw := hHere a hArep U F f hF hf hU
  let W := nativeOddH10 (nativeNormalShearH10 v U)
  let Vloc := ball P (R/nativeNormalShearRadiusFactor v)
  let hsub : Vloc ⊆ (Set.univ : Set (EuclideanSpace ℝ (Fin (m+1)))) := Set.subset_univ _
  let Zloc : H1SpaceOn (m+1) Vloc := restrictCLM isOpen_ball.measurableSet hsub W
  let Eold := ∑ j : Fin (m+1),‖wkpCoordinateCLM (singleDerivIndex (m+1) j)
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))‖^2
  let Enew := ∑ j : Fin (m+1),⨍ x in ball P ρ,
    ‖wkpCoordinateCLM (singleDerivIndex (m+1) j) W x‖^2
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
  have hEold : 0 ≤ Eold := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEnew : 0 ≤ Enew := by
    apply Finset.sum_nonneg
    intro j _
    rw [setAverage_eq,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (integral_nonneg fun _ => sq_nonneg _)
  have hEraw : Enew ≤ Apre * nativeNormalShearRadiusFactor v ^ 2 * Eold := by
    have hh := nativeOddNormalShearH10_mean_gradient_energy_le v U P ρ
    rw [Measure.addHaar_real_ball_center volume P ρ] at hh
    exact hh
  have hLvSq : nativeNormalShearRadiusFactor v ^ 2 ≤ L^2 :=
    pow_le_pow_left₀ (nativeNormalShearRadiusFactor_pos v).le hvL 2
  have hEbound : Enew ≤ Cen*Eold :=
    hEraw.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLvSq hApre) hEold)
  have hPlus : Enew+1 ≤ (Cen+1)*(Eold+1) := by
    nlinarith only [hEbound,hCen,hEold]
  have hballρ : ball P ρ ⊆ Vloc := ball_subset_ball hρRv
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
  have hEn (j : Fin (m+1)) :
      (⨍ x in ball P ρ,‖wkpCoordinateCLM (singleDerivIndex (m+1) j) Zloc x‖^2) =
        ⨍ x in ball P ρ,‖wkpCoordinateCLM (singleDerivIndex (m+1) j) W x‖^2 :=
    setAverage_comp_gradient_restrict isOpen_ball.measurableSet hsub W j hballρ (fun x => ‖x‖^2)
  dsimp only
  intro t ht htτ k
  let rActual := nativeNormalShearRadiusFactor v * t
  have hrActual : 0 < rActual := mul_pos (nativeNormalShearRadiusFactor_pos v) ht
  have hTprod : t*L ≤ ρ := (le_div_iff₀ hLp).mp htτ
  have hrLe : rActual ≤ ρ := by
    exact (mul_le_mul_of_nonneg_right hvL ht.le).trans (by nlinarith only [hTprod])
  have hballr : ball P rActual ⊆ Vloc := (ball_subset_ball hrLe).trans hballρ
  have hEach (j : Fin (m+1)) :
      Ψ rActual j ≤ C0*(rActual/ρ)^(γ : ℝ)*(Enew+1) := by
    calc
      _ = (⨍ x in ball P rActual,
          ‖wkpCoordinateCLM (singleDerivIndex (m+1) j) Zloc x -
            ⨍ y in ball P rActual,wkpCoordinateCLM (singleDerivIndex (m+1) j) Zloc y‖^2) :=
        (hOsc (ball P rActual) hballr j).symm
      _ ≤ C0*(rActual/ρ)^(γ : ℝ)*
          ((∑ l : Fin (m+1),⨍ x in ball P ρ,
            ‖wkpCoordinateCLM (singleDerivIndex (m+1) l) Zloc x‖^2)+1) :=
        hRaw rActual hrActual hrLe j
      _ = _ := by simp only [hEn]; rfl
  have hSum : (∑ j : Fin (m+1),Ψ rActual j) ≤
      ((m+1 : ℕ) : ℝ)*(C0*(rActual/ρ)^(γ : ℝ)*(Enew+1)) := by
    calc
      _ ≤ ∑ _ : Fin (m+1),C0*(rActual/ρ)^(γ : ℝ)*(Enew+1) :=
        Finset.sum_le_sum fun j _ => hEach j
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hRadius : rActual/nativeNormalShearRadiusFactor v = t := by
    dsimp only [rActual]
    field_simp [(nativeNormalShearRadiusFactor_pos v).ne']
  have hPhys : Φ t k ≤
      2*nativeNormalShearRadiusFactor v^(m+3) * ∑ j : Fin (m+1),Ψ rActual j := by
    have hh : Φ (rActual/nativeNormalShearRadiusFactor v) k ≤
        2*nativeNormalShearRadiusFactor v^(m+3) * ∑ j : Fin (m+1),Ψ rActual j :=
      native_original_gradient_halfball_meanSquare_uniform_geometry v z hrActual U k
    rw [hRadius] at hh
    exact hh
  have hBase : rActual/ρ ≤ (L/ρ)*t := by
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hvL ht.le) hρ.le
    exact hh.trans_eq (by ring)
  have hPow : (rActual/ρ)^(γ : ℝ) ≤ (L/ρ)^(γ : ℝ)*t^(γ : ℝ) := by
    have hh := Real.rpow_le_rpow (div_nonneg hrActual.le hρ.le) hBase γ.coe_nonneg
    rw [Real.mul_rpow (div_nonneg hLp.le hρ.le) ht.le] at hh
    exact hh
  have hPair : (rActual/ρ)^(γ : ℝ)*(Enew+1) ≤
      ((L/ρ)^(γ : ℝ)*t^(γ : ℝ))*((Cen+1)*(Eold+1)) :=
    mul_le_mul hPow hPlus (by linarith only [hEnew])
      (mul_nonneg (Real.rpow_nonneg (div_nonneg hLp.le hρ.le) _)
        (Real.rpow_nonneg ht.le _))
  have hFactor : 2*nativeNormalShearRadiusFactor v^(m+3) ≤ 2*L^(m+3) :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (nativeNormalShearRadiusFactor_pos v).le hvL (m+3)) (by norm_num)
  have hRightNN : 0 ≤ ((m+1 : ℕ) : ℝ)*(C0*(rActual/ρ)^(γ : ℝ)*(Enew+1)) := by
    positivity
  have hOuterNN : 0 ≤ 2*L^(m+3)*((m+1 : ℕ) : ℝ)*C0 := by
    positivity
  change Φ t k ≤ C*t^(γ : ℝ)*(Eold+1)
  calc
    _ ≤ (2*nativeNormalShearRadiusFactor v^(m+3)) *
        (((m+1 : ℕ) : ℝ)*(C0*(rActual/ρ)^(γ : ℝ)*(Enew+1))) :=
      hPhys.trans (mul_le_mul_of_nonneg_left hSum
        (mul_nonneg (by norm_num) (pow_nonneg (nativeNormalShearRadiusFactor_pos v).le _)))
    _ ≤ (2*L^(m+3)) * (((m+1 : ℕ) : ℝ)*(C0*(rActual/ρ)^(γ : ℝ)*(Enew+1))) :=
      mul_le_mul_of_nonneg_right hFactor hRightNN
    _ = (2*L^(m+3)*((m+1 : ℕ) : ℝ)*C0) * ((rActual/ρ)^(γ : ℝ)*(Enew+1)) := by ring
    _ ≤ (2*L^(m+3)*((m+1 : ℕ) : ℝ)*C0) *
        (((L/ρ)^(γ : ℝ)*t^(γ : ℝ))*((Cen+1)*(Eold+1))) :=
      mul_le_mul_of_nonneg_left hPair hOuterNN
    _ = D*t^(γ : ℝ)*(Eold+1) := by dsimp only [D]; ring
    _ ≤ C*t^(γ : ℝ)*(Eold+1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left D 1) (Real.rpow_nonneg ht.le _))
        (by linarith only [hEold])

end WeightedCalderon.CriticalRegularity
