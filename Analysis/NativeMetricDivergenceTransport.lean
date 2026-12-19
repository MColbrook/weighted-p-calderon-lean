module
public import InteriorVectorBallPullback
public import NativePrimitiveRestriction
public import NativeMetricVectorEnergy

/-! Literal native matrix loads and their true domain/ball transport.
A V is an actual L2 row sum. Restriction commutes with the actual coefficient
products. The affine ball pullback has V'=a V∘Phi, and the already proved
vector divergence change of variables supplies the genuine scaled equation.
No scaled PDE certificate is assumed. Reuse: attributed actual vector ball
transport and pinned native restriction/Lp products; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.MeanScaling
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

def nativeMatrixLoad {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (V : Fin n → DerivLp n 2 Ω)
    (i : Fin n) : DerivLp n 2 Ω := ∑ j : Fin n,A i j • V j

theorem nativeMatrixLoad_ae {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (V : Fin n → DerivLp n 2 Ω)
    (i : Fin n) :
    (nativeMatrixLoad A V i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => ∑ j : Fin n,A i j x*V j x := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin n => A i j • V j),
    ae_all_iff.mpr (fun j : Fin n => Lp.coeFn_lpSMul (r := (2 : ENNReal)) (A i j) (V j))]
    with x hs hm
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply] at hm
  exact hs.trans (Finset.sum_congr rfl (fun j _ => hm j))

theorem nativeMatrixLoad_pairing {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (V Z : Fin n → DerivLp n 2 Ω) :
    (∑ i : Fin n,⟪nativeMatrixLoad A V i,Z i⟫_ℝ)=nativeMatrixBilinear A V Z := by
  simp only [nativeMatrixLoad,sum_inner]
  rfl

theorem actual_matrix_divergence_equation_restrict
    {n : ℕ} {Ω S : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hS : IsOpen S) (hsub : S ⊆ Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (V : Fin n → DerivLp n 2 Ω) (u : WkpSpaceOn n 1 2 Ω)
    (hEq : ∀ w : H10SpaceOn n Ω,
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) u w =
        -nativeMatrixBilinear A V (fun i => derivCoordCLM i w)) :
    ∀ w : H10SpaceOn n S,
      interiorVariableCoeffForm
        (multiplicationCoefficientOperator (fun i j => restrictDerivLp hsub (A i j)))
        (restrictCLM hS.measurableSet hsub u) w =
      -nativeMatrixBilinear (fun i j => restrictDerivLp hsub (A i j))
        (fun i => restrictDerivLp hsub (V i)) (fun i => derivCoordCLM i w) := by
  have hv : ∀ w : H10SpaceOn n Ω,
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) u w =
        -(∑ i,⟪nativeMatrixLoad A V i,derivCoordCLM i w⟫_ℝ) := by
    intro w
    rw [nativeMatrixLoad_pairing]
    exact hEq w
  have hr := actual_vector_divergence_equation_restrict hΩ hS hsub A
    (nativeMatrixLoad A V) u hv
  have hLoad (i : Fin n) : restrictDerivLp hsub (nativeMatrixLoad A V i) =
      nativeMatrixLoad (fun i j => restrictDerivLp hsub (A i j))
        (fun i => restrictDerivLp hsub (V i)) i := by
    simp only [nativeMatrixLoad,map_sum,restrictDerivLp_lpSMul hS.measurableSet hsub]
  intro w
  simpa only [hLoad,nativeMatrixLoad_pairing] using hr w

theorem actual_matrix_divergence_equation_scaled_ball
    {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) {a : ℝ} (ha : 0 < a) (r : ℝ)
    (A : Fin n → Fin n → DerivLp n ∞ (ball z (a*r)))
    (V : Fin n → DerivLp n 2 (ball z (a*r)))
    (u : WkpSpaceOn n 1 2 (ball z (a*r)))
    (hEq : ∀ w : H10SpaceOn n (ball z (a*r)),
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) u w =
        -nativeMatrixBilinear A V (fun i => derivCoordCLM i w))
    (B : Fin n → Fin n → DerivLp n ∞ (ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (W : Fin n → DerivLp n 2 (ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (v : WkpSpaceOn n 1 2 (ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (hB : ∀ i j,(B i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball 0 r)]
      fun y => A i j (ballHomeomorph z ha y))
    (hW : ∀ i,(W i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball 0 r)]
      fun y => a*V i (ballHomeomorph z ha y))
    (hv : ∀ i,(wkpCoordinateCLM (singleDerivIndex n i) v :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball 0 r)]
        fun y => a*wkpCoordinateCLM (singleDerivIndex n i) u (ballHomeomorph z ha y)) :
    ∀ w : H10SpaceOn n (ball (0 : EuclideanSpace ℝ (Fin n)) r),
      interiorVariableCoeffForm (multiplicationCoefficientOperator B) v w =
        -nativeMatrixBilinear B W (fun i => derivCoordCLM i w) := by
  have hSource : ∀ w : H10SpaceOn n (ball z (a*r)),
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) u w =
        -(∑ i,⟪nativeMatrixLoad A V i,derivCoordCLM i w⟫_ℝ) := by
    intro w
    rw [nativeMatrixLoad_pairing]
    exact hEq w
  have hScaled (i : Fin n) :
      (nativeMatrixLoad B W i : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n (ball 0 r)]
      fun y => a*nativeMatrixLoad A V i (ballHomeomorph z ha y) := by
    have hOrig := (ae_comp_ballHomeomorph_iff z ha r _).mpr (nativeMatrixLoad_ae A V i)
    filter_upwards [nativeMatrixLoad_ae B W i,hOrig,
      ae_all_iff.mpr (hB i),ae_all_iff.mpr hW] with y hy ho hb hw
    rw [hy,ho,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hb j,hw j]
    ring
  have hFinal := actual_vector_divergence_equation_scaled_ball z ha r A
    (nativeMatrixLoad A V) u hSource B (nativeMatrixLoad B W) v hB hScaled hv
  intro w
  simpa only [nativeMatrixLoad_pairing] using hFinal w

end WeightedCalderon.CriticalRegularity
