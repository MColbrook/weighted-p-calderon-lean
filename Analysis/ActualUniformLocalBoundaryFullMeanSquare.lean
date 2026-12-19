module
public import NativeNormalShearCompactNormalization
public import ActualUniformLocalBoundaryMeanSquare
public import NativeReflectedBoundedGradientMeanSquareDecay
public import NativeOddShearLocalGradientBound
public import PDE.Elliptic.Regularity.Interior.Schauder.Campanato.Bounds
import Mathlib.Tactic

/-! Uniform boundary-centred mean-square decay from the ORIGINAL LOCAL equation.
Compact continuous SPD coefficient data construct common frozen ellipticity,
canonical shear radius and radial budgets BEFORE all boundary centres, Lp
realizations, states and forcings. The true local reflected-ball equation and
nonzero forcing-centre baseline are derived by the separately reviewed leaves.
The SAME actual sheared/odd weak graph is estimated, not an abstract surrogate.
Reuses attributed pinned Mathlib/PDEAtlas and the accepted project radial,
reflection and normalization proofs. New uniform assembly: Codex AI.
This is mean-square decay; no pointwise C1 or nonlinear-PDE bootstrap claimed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open PDE.Elliptic.Regularity.Campanato
open scoped ENNReal NNReal Sobolev InnerProductSpace
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem exists_actual_uniform_local_boundary_full_meanSquare_decay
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
    ∃ L ρ C : ℝ, 1 ≤ L ∧ 0 < ρ ∧ ρ ≤ R/L ∧ 0 < C ∧
      ∀ z : EuclideanSpace ℝ (Fin m),joinTangentialNormal (z,0) ∈ Kset →
      let v := nativeFrozenNormalizingShear (fun i j => A i j (joinTangentialNormal (z,0)))
      ρ ≤ R/nativeNormalShearRadiusFactor v ∧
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
      let Z := nativeOddH10 (nativeNormalShearH10 v U)
      let Zloc : H1SpaceOn (m+1) (ball P (R/nativeNormalShearRadiusFactor v)) :=
        restrictCLM isOpen_ball.measurableSet (Set.subset_univ _) Z
      ∀ r : ℝ, 0 < r → r ≤ ρ → ∀ i : Fin (m+1),
        (⨍ x in ball P r, ‖wkpCoordinateCLM (singleDerivIndex (m+1) i) Zloc x -
          ⨍ y in ball P r, wkpCoordinateCLM (singleDerivIndex (m+1) i) Zloc y‖^2) ≤
        C*r^(2*(γ : ℝ)) := by
  let B := fun P => (fun i j => A i j P :
    Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
  obtain ⟨α,Λ,L,W,hα,hΛ,hL,hW,hBounds⟩ :=
    exists_actual_compact_normalized_native_frozen_bounds Kset hCompact B hCont hPos
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let R0 := R/L
  have hR0 : 0 < R0 := div_pos hR hLpos
  let K1 : ℝ≥0 := ⟨W * (K : ℝ) * L ^ (γ : ℝ),
    mul_nonneg (mul_nonneg hW K.coe_nonneg) (Real.rpow_nonneg hLpos.le _)⟩
  let M1 : ℝ≥0 := ⟨W * (M : ℝ) * L ^ (γ : ℝ),
    mul_nonneg (mul_nonneg hW M.coe_nonneg) (Real.rpow_nonneg hLpos.le _)⟩
  let Bz := ((m+1 : ℕ) : ℝ)*L*B0
  have hBz : 0 ≤ Bz := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hLpos.le) hB0
  obtain ⟨C0,hC0,hDecay⟩ :=
    exists_actual_reflected_forcing_bounded_gradient_meanSquare_decay
      hq2 hq hα hΛ hBz (K := K1) (M := M1) hγ1
  let D := C0*(Bz^2+R0^(2*(γ : ℝ)))/R0^(2*(γ : ℝ))
  have hPower : 0 < R0^(2*(γ : ℝ)) := Real.rpow_pos_of_pos hR0 _
  have hD : 0 < D :=
    div_pos (mul_pos hC0 (add_pos_of_nonneg_of_pos (sq_nonneg Bz) hPower)) hPower
  have hρR0 : R0 ≤ R0 := le_rfl
  refine ⟨L,R0,D,hL,hR0,le_rfl,hD,?_⟩
  intro z hz
  let P := joinTangentialNormal (z,0)
  let v := nativeFrozenNormalizingShear (B P)
  obtain ⟨hcross,hBound,hEll,hLv,hWv⟩ := hBounds P hz
  let R1 := R/nativeNormalShearRadiusFactor v
  have hR1 : 0 < R1 := div_pos hR (nativeNormalShearRadiusFactor_pos v)
  have hR0R1 : R0 ≤ R1 :=
    div_le_div_of_nonneg_left hR.le (nativeNormalShearRadiusFactor_pos v) hLv
  have hρR1 : R0 ≤ R1 := hρR0.trans hR0R1
  refine ⟨hρR1,?_⟩
  let A1 := nativeNormalShearPointCoefficients v A
  let A2 := nativeReflectedCoefficientPoint A1
  have hP : P (Fin.last m) = 0 := by simp [P]
  have hCross1 (i : Fin m) :
      A1 i.castSucc (Fin.last m) P = 0 ∧ A1 (Fin.last m) i.castSucc P = 0 := by
    simpa only [A1,P,nativeNormalShearPointCoefficients_frozen_face] using hcross i
  have hA2P (i j : Fin (m+1)) :
      A2 i j P = nativeNormalShearCongruence v (B P) i j :=
    (nativeReflectedCoefficientPoint_at_center A1 P hP hCross1 i j).trans
      (nativeNormalShearPointCoefficients_frozen_face v A z i j)
  have hKbudget : (nativeNormalShearRadialConstant v K γ : ℝ) ≤ (K1 : ℝ) :=
    nativeNormalShearRadialConstant_le_uniform v K γ hW hLv hWv
  have hMbudget : (nativeNormalShearRadialConstant v M γ : ℝ) ≤ (M1 : ℝ) :=
    nativeNormalShearRadialConstant_le_uniform v M γ hW hLv hWv
  have hArad (i j : Fin (m+1)) :
      ∀ x ∈ ball P R1, ‖A2 i j x - A2 i j P‖ ≤
        (K1 : ℝ) * dist x P ^ (γ : ℝ) := by
    intro x hx
    have hh := nativeReflectedCoefficientPoint_radial A1 P hP hCross1 R1
      (nativeNormalShearRadialConstant v K γ) γ
      (nativeNormalShearPointCoefficients_radial v K γ z hR A (hA z hz)) i j x hx
    exact hh.trans (mul_le_mul_of_nonneg_right hKbudget
      (Real.rpow_nonneg dist_nonneg _))
  intro a hArep U F f hF hf hU hGradBound
  let Z := nativeOddH10 (nativeNormalShearH10 v U)
  let aGlob := nativeOddCoefficientReflection (nativeNormalShearCoefficients v a)
  let FGlob := nativeOddFluxReflection (nativeNormalShearForcing v F)
  let f1 := nativeNormalShearPointForcing v f
  have hCoeffGlob (i j : Fin (m+1)) :
      (aGlob i j : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) Set.univ] A2 i j := by
    have hh := nativeOddCoefficientReflection_ae_of_ae_eq
      (nativeNormalShearCoefficients v a) A1
      (nativeNormalShearCoefficients_ae_of_ae_eq v a A hArep) i j
    simpa only [domainMeasure,Measure.restrict_univ] using hh
  have hForceGlob (i : Fin (m+1)) :
      (FGlob i : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) Set.univ]
          nativeParityScalarReflection (decide (i = Fin.last m)) (f1 i) := by
    have hh := nativeParityScalarReflection_ae (nativeNormalParity i)
      (nativeNormalShearForcing v F i) (f1 i)
      (nativeNormalShearForcing_ae_of_ae_eq v F f hF i)
    simpa only [FGlob,nativeOddFluxReflection_parity,nativeNormalParity_eq_decide_last,
      domainMeasure,Measure.restrict_univ] using hh
  let hsub : ball P R1 ⊆ (Set.univ : Set (EuclideanSpace ℝ (Fin (m+1)))) :=
    Set.subset_univ _
  let Zloc : H1SpaceOn (m+1) (ball P R1) :=
    restrictCLM isOpen_ball.measurableSet hsub Z
  let aLoc := fun i j => restrictDerivLp hsub (aGlob i j)
  let FLoc := fun i => restrictDerivLp hsub (FGlob i)
  letI := isFiniteMeasure_domainMeasure_of_isBounded (isBounded_ball (x := P) (r := R1))
  have hCoeffLoc (i j : Fin (m+1)) :
      (aLoc i j : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (ball P R1)] A2 i j :=
    (restrictDerivLp_apply_ae hsub (aGlob i j)).trans
      ((hCoeffGlob i j).filter_mono (ae_mono (domainMeasure_le hsub)))
  have hForceLoc (i : Fin (m+1)) :
      (FLoc i : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (ball P R1)]
          nativeParityScalarReflection (decide (i = Fin.last m)) (f1 i) :=
    (restrictDerivLp_apply_ae hsub (FGlob i)).trans
      ((hForceGlob i).filter_mono (ae_mono (domainMeasure_le hsub)))
  have hWeakLoc :
      ∀ V : H10SpaceOn (m+1) (ball P R1),
        interiorVariableCoeffForm (multiplicationCoefficientOperator aLoc) Zloc V =
          ∑ i, ⟪FLoc i,derivCoordCLM i V⟫_ℝ :=
    actual_sheared_odd_local_divergence_equation v z hR a U F hU
  have hball : ball P R0 ⊆ ball P R1 := ball_subset_ball hρR1
  have hForcingRad (i : Fin (m+1)) :
      ∀ y ∈ {y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)} ∩ ball P R0,
        ‖f1 i y - f1 i P‖ ≤ (M1 : ℝ) * dist y P ^ (γ : ℝ) := by
    intro y hy
    have hh := nativeNormalShearPointForcing_radial v M γ z hR f hf i y
      ⟨hy.1,hball hy.2⟩
    exact hh.trans (mul_le_mul_of_nonneg_right hMbudget
      (Real.rpow_nonneg dist_nonneg _))
  have hBound2 (i j : Fin (m+1)) : ‖A2 i j P‖ ≤ Λ := by
    rw [hA2P]
    exact hBound i j
  have hEll2 (ξ : Fin (m+1) → ℝ) :
      α * ∑ i, ξ i * ξ i ≤ ∑ i, ∑ j, A2 i j P * ξ j * ξ i := by
    simpa only [hA2P] using hEll ξ
  have hZBound := nativeOddNormalShearH10_local_gradient_bound
    v z R B0 hR hB0 U hGradBound
  have hBv : ((m+1 : ℕ) : ℝ)*nativeNormalShearRadiusFactor v*B0 ≤ Bz :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLv (Nat.cast_nonneg _)) hB0
  have hBoundLoc (i : Fin (m+1)) :
      ∀ᵐ x ∂volume.restrict (ball P R0),
        ‖wkpCoordinateCLM (singleDerivIndex (m+1) i) Zloc x‖ ≤ Bz := by
    have hResFull :
        (wkpCoordinateCLM (singleDerivIndex (m+1) i) Zloc :
          EuclideanSpace ℝ (Fin (m+1))→ℝ)
          =ᵐ[domainMeasure (m+1) (ball P R1)]
            wkpCoordinateCLM (singleDerivIndex (m+1) i) Z := by
      simpa only [wkpCoordinateCLM_apply] using
        (restrictCLM_apply_ae isOpen_ball.measurableSet hsub Z
          (singleDerivIndex (m+1) i))
    have hRes := hResFull.filter_mono (ae_mono (domainMeasure_le hball))
    have hi0 : ∀ᵐ x ∂volume,x∈ball P R0 →
        ‖wkpCoordinateCLM (singleDerivIndex (m+1) i) Z x‖ ≤ Bz :=
      (hZBound i).mono (fun x hx hx0 => (hx (hball hx0)).trans hBv)
    have hi : ∀ᵐ x ∂domainMeasure (m+1) (ball P R0),
        ‖wkpCoordinateCLM (singleDerivIndex (m+1) i) Z x‖ ≤ Bz :=
      (ae_restrict_iff' isOpen_ball.measurableSet).2 hi0
    filter_upwards [hRes,hi] with x he hx
    simpa only [he] using hx
  have hMem (i : Fin (m+1)) :
      MemLp (wkpCoordinateCLM (singleDerivIndex (m+1) i) Zloc) 2
        (volume.restrict (ball P R0)) :=
    (Lp.memLp _).mono_measure (domainMeasure_le hball)
  have hOuter (i : Fin (m+1)) :
      (⨍ x in ball P R0,
        ‖wkpCoordinateCLM (singleDerivIndex (m+1) i) Zloc x-
          ⨍ y in ball P R0,wkpCoordinateCLM (singleDerivIndex (m+1) i) Zloc y‖^2) ≤ Bz^2 := by
    have hAvg : (⨍ x in ball P R0,
        ‖wkpCoordinateCLM (singleDerivIndex (m+1) i) Zloc x‖^2) ≤ Bz^2 := by
      apply setAverage_le_of_ae_bound (measure_ball_pos volume P hR0).ne'
        measure_ball_lt_top.ne (hMem i).norm.integrable_sq
      filter_upwards [hBoundLoc i] with x hx
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    have hm := setAverage_norm_sub_average_sq_le (hMem i) 0
    simp only [sub_zero] at hm
    exact hm.trans hAvg
  dsimp only
  intro r hr hrR0 i
  have hd := hDecay isOpen_ball aLoc A2 hCoeffLoc Zloc FLoc f1
    hForceLoc hWeakLoc P hP R0 hR0 hball
    (fun i j x hx => hArad i j x (hball hx)) hForcingRad
    hBound2 hEll2 hBoundLoc r hr hrR0 i
  calc
    _ ≤ C0*(r/R0)^(2*(γ : ℝ))*(Bz^2+R0^(2*(γ : ℝ))) := by
      exact hd.trans (mul_le_mul_of_nonneg_left
        (add_le_add (hOuter i) le_rfl) (by positivity))
    _ = D*r^(2*(γ : ℝ)) := by
      rw [Real.div_rpow hr.le hR0.le]
      dsimp only [D]
      ring

end WeightedCalderon.CriticalRegularity
end
