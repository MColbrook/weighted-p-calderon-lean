module
public import NativeNormalShearUniformRadial
public import NativeNormalShearFrozenEllipticity
public import NativeReflectedCoefficientRadial
public import NativeReflectedMeanSquareDecay
public import ActualLocalShearedOddDivergenceReflection

/-! Boundary-centred mean-square decay from the ORIGINAL LOCAL halfspace
Dirichlet equation: only actual H10 tests whose scalar representative vanishes
AE outside the true core ball are required. The actual smaller-ball reflected
all-H10 equation is DERIVED, with genuine zero-face test membership, support,
inverse-shear support and reflection/density all checked.
The shear, coefficients, forcing representatives, frozen ellipticity and radial
bounds are constructed exactly as in the separately reviewed global equation
theorem, whose attributed proof is reused. A nonzero forcing centre is handled
by the actual finite-domain divergence-free parity baseline.
Constants precede every Lp realization, solution and forcing. This is one-centre
mean-square decay, not a pointwise closure-C1 or family theorem.
Pinned PDEAtlas/Mathlib/OpenAI imports retain their source attribution.
New local assembly and reuse of project proof: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev InnerProductSpace
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem exists_actual_local_normalized_sheared_boundary_meanSquare_decay
    {q : ℝ≥0∞} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then Inequalities.pStar (m+1) 2 else 4 : ℝ≥0))
    (A : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin m))
    (hPos : Matrix.PosDef (fun i j => A i j (joinTangentialNormal (z,0))))
    (K M γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {R : ℝ} (hR : 0 < R)
    (hA : ∀ i j, ∀ y ∈
      {y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)} ∩
        ball (joinTangentialNormal (z,0)) R,
      ‖A i j y - A i j (joinTangentialNormal (z,0))‖ ≤
        (K : ℝ) * dist y (joinTangentialNormal (z,0)) ^ (γ : ℝ)) :
    ∃ (v : EuclideanSpace ℝ (Fin m)) (ρ C : ℝ),
      0 < ρ ∧ ρ ≤ R/nativeNormalShearRadiusFactor v ∧ 0 < C ∧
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
      let Z := nativeOddH10 (nativeNormalShearH10 v U)
      let Zloc : H1SpaceOn (m+1) (ball P (R/nativeNormalShearRadiusFactor v)) :=
        restrictCLM isOpen_ball.measurableSet (Set.subset_univ _) Z
      ∀ r : ℝ, 0 < r → r ≤ ρ → ∀ i : Fin (m+1),
        (⨍ x in ball P r, ‖wkpCoordinateCLM (singleDerivIndex (m+1) i) Zloc x -
          ⨍ y in ball P r, wkpCoordinateCLM (singleDerivIndex (m+1) i) Zloc y‖^2) ≤
        C * (r/ρ)^(γ : ℝ) *
          ((∑ j, ⨍ x in ball P ρ,
            ‖wkpCoordinateCLM (singleDerivIndex (m+1) j) Zloc x‖^2) + 1) := by
  let P := joinTangentialNormal (z,0)
  let B : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := fun i j => A i j P
  obtain ⟨v,α,Λ,hα,hΛ,hcross,hBound,hEll⟩ :=
    exists_actual_normalized_native_frozen_elliptic_matrix B hPos
  let R1 := R/nativeNormalShearRadiusFactor v
  have hR1 : 0 < R1 := div_pos hR (nativeNormalShearRadiusFactor_pos v)
  let K1 := nativeNormalShearRadialConstant v K γ
  let M1 := nativeNormalShearRadialConstant v M γ
  let A1 := nativeNormalShearPointCoefficients v A
  let A2 := nativeReflectedCoefficientPoint A1
  have hP : P (Fin.last m) = 0 := by simp [P]
  have hCross1 (i : Fin m) :
      A1 i.castSucc (Fin.last m) P = 0 ∧ A1 (Fin.last m) i.castSucc P = 0 := by
    simpa only [A1,P,nativeNormalShearPointCoefficients_frozen_face] using hcross i
  have hA2P (i j : Fin (m+1)) :
      A2 i j P = nativeNormalShearCongruence v B i j :=
    (nativeReflectedCoefficientPoint_at_center A1 P hP hCross1 i j).trans
      (nativeNormalShearPointCoefficients_frozen_face v A z i j)
  have hArad (i j : Fin (m+1)) :
      ∀ x ∈ ball P R1, ‖A2 i j x - A2 i j P‖ ≤
        (K1 : ℝ) * dist x P ^ (γ : ℝ) :=
    nativeReflectedCoefficientPoint_radial A1 P hP hCross1 R1 K1 γ
      (nativeNormalShearPointCoefficients_radial v K γ z hR A hA) i j
  obtain ⟨ρ,C,hρ,hρR1,hC,hDecay⟩ :=
    exists_actual_reflected_forcing_meanSquare_gradient_decay hq2 hq hα hΛ
      (K := K1) (M := M1) hγ0 hγ1 hR1
  refine ⟨v,ρ,C,hρ,hρR1,hC,?_⟩
  intro a hArep U F f hF hf hU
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
  have hball : ball P ρ ⊆ ball P R1 := ball_subset_ball hρR1
  have hForcingRad (i : Fin (m+1)) :
      ∀ y ∈ {y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)} ∩ ball P ρ,
        ‖f1 i y - f1 i P‖ ≤ (M1 : ℝ) * dist y P ^ (γ : ℝ) := by
    intro y hy
    exact nativeNormalShearPointForcing_radial v M γ z hR f hf i y
      ⟨hy.1,hball hy.2⟩
  have hBound2 (i j : Fin (m+1)) : ‖A2 i j P‖ ≤ Λ := by
    rw [hA2P]
    exact hBound i j
  have hEll2 (ξ : Fin (m+1) → ℝ) :
      α * ∑ i, ξ i * ξ i ≤ ∑ i, ∑ j, A2 i j P * ξ j * ξ i := by
    simpa only [hA2P] using hEll ξ
  exact hDecay isOpen_ball aLoc A2 hCoeffLoc Zloc FLoc f1 hForceLoc hWeakLoc P hP
    hball (fun i j x hx => hArad i j x (hball hx)) hForcingRad hBound2 hEll2

end WeightedCalderon.CriticalRegularity
