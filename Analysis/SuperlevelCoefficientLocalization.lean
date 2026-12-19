module
public import HalfspaceSuperlevelLoad
public import PDE.Analysis.MeasureTheory.Lp.EssentialSupremum

/-! Genuine L-infinity matrix replacement outside a measurable active set.
The original matrix is retained on E; outside E it is replaced by kappa I.
Only actual bounds and ellipticity ON E are needed. The native form agrees
with the original form for any genuine H10 test whose actual weak rows
vanish off E. This is a one-test identity, not an altered all-test PDE.
It is intended for actual boundary hard tails, without gradient continuity
or an assumed energy estimate. No coefficient smoothness is asserted.
Reuse: Mathlib actual Lp piecewise/toLp calculus; PDEAtlas Apache-2.0 native
coefficient/weak-form definitions at pinned immutable commit
5667695a5658fd715b2b0066e961f33fe056b258. New proof: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000

 def indicatorMatrix {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (E : Set (EuclideanSpace ℝ (Fin n))) (hE : MeasurableSet E)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (κ : ℝ) (i j : Fin n) : DerivLp n ∞ Ω := by
  classical
  exact (MemLp.piecewise hE.nullMeasurableSet ((Lp.memLp (A i j)).restrict E)
    (memLp_top_const (μ := (domainMeasure n Ω).restrict Eᶜ)
      (if i = j then κ else 0))).toLp _

 theorem indicatorMatrix_ae {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (E : Set (EuclideanSpace ℝ (Fin n))) (hE : MeasurableSet E)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (κ : ℝ) (i j : Fin n) :
    (indicatorMatrix E hE A κ i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => if x ∈ E then A i j x else (if i = j then κ else 0) := by
  classical
  unfold indicatorMatrix
  exact MemLp.coeFn_toLp _

 theorem indicatorMatrix_norm_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (E : Set (EuclideanSpace ℝ (Fin n))) (hE : MeasurableSet E)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (κ Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hA : ∀ i j,∀ᵐ x ∂domainMeasure n Ω,x ∈ E → ‖A i j x‖ ≤ Λ) :
    ∀ i j,‖indicatorMatrix E hE A κ i j‖ ≤ max Λ |κ| := by
  classical
  intro i j
  apply Lp.norm_top_le_of_ae_bound (hΛ.trans (le_max_left _ _))
  filter_upwards [indicatorMatrix_ae E hE A κ i j,hA i j] with x hx hAx
  rw [hx]
  by_cases he : x ∈ E
  · rw [ite_eq_left he]
    exact (hAx he).trans (le_max_left _ _)
  · rw [ite_eq_right he]
    by_cases hij : i = j
    · simpa only [ite_eq_left hij,Real.norm_eq_abs] using le_max_right Λ |κ|
    · simp only [ite_eq_right hij,norm_zero]
      exact hΛ.trans (le_max_left _ _)

 theorem indicatorMatrix_symmetric {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (E : Set (EuclideanSpace ℝ (Fin n))) (hE : MeasurableSet E)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (κ : ℝ)
    (hA : ∀ᵐ x ∂domainMeasure n Ω,x ∈ E → ∀ i j,A i j x = A j i x) :
    AESymmetricCoefficient (indicatorMatrix E hE A κ) := by
  classical
  have hrep := ae_all_iff.mpr (fun i => ae_all_iff.mpr (indicatorMatrix_ae E hE A κ i))
  intro i j
  filter_upwards [hrep,hA] with x hx hs
  rw [hx i j,hx j i]
  by_cases he : x ∈ E
  · simp only [ite_eq_left he]
    exact hs he i j
  · simp only [ite_eq_right he]
    simp only [eq_comm]

 theorem indicatorMatrix_elliptic {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (E : Set (EuclideanSpace ℝ (Fin n))) (hE : MeasurableSet E)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (κ α : ℝ) (hα : 0 < α) (hκ : α ≤ κ)
    (hA : ∀ᵐ x ∂domainMeasure n Ω,x ∈ E → ∀ ξ : Fin n → ℝ,
      α*(∑ i,ξ i*ξ i) ≤ ∑ i,∑ j,A i j x*ξ j*ξ i) :
    AEUniformlyElliptic (indicatorMatrix E hE A κ) α := by
  classical
  refine ⟨hα,?_⟩
  have hrep := ae_all_iff.mpr (fun i => ae_all_iff.mpr (indicatorMatrix_ae E hE A κ i))
  filter_upwards [hrep,hA] with x hx hell
  intro ξ
  by_cases he : x ∈ E
  · simpa only [hx,ite_eq_left he] using hell he ξ
  · have hd : (∑ i : Fin n,∑ j : Fin n,(if i = j then κ else 0)*ξ j*ξ i) =
        κ*(∑ i,ξ i*ξ i) := by
      simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      simp only [Finset.mul_sum,mul_assoc]
    rw [show (∑ i,∑ j,indicatorMatrix E hE A κ i j x*ξ j*ξ i) =
      ∑ i,∑ j,(if i = j then κ else 0)*ξ j*ξ i from by simp only [hx,ite_eq_right he],hd]
    exact mul_le_mul_of_nonneg_right hκ (Finset.sum_nonneg fun i _ => mul_self_nonneg (ξ i))

 theorem interior_form_eq_indicatorMatrix_of_test_rows_zero_off {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (E : Set (EuclideanSpace ℝ (Fin n))) (hE : MeasurableSet E)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (κ : ℝ)
    (U : WkpSpaceOn n 1 2 Ω) (v : H10SpaceOn n Ω)
    (hv : ∀ i,∀ᵐ x ∂domainMeasure n Ω,x ∉ E → derivCoordCLM i v x = 0) :
    interiorVariableCoeffForm (multiplicationCoefficientOperator (indicatorMatrix E hE A κ)) U v =
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) U v := by
  classical
  simp only [interiorVariableCoeffForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplicationCoefficientOperator_apply_ae (indicatorMatrix E hE A κ) i j
      (wkpCoordinateCLM (singleDerivIndex n j) U),
    multiplicationCoefficientOperator_apply_ae A i j (wkpCoordinateCLM (singleDerivIndex n j) U),
    indicatorMatrix_ae E hE A κ i j,hv i] with x hm ha hx hz
  by_cases he : x ∈ E
  · rw [hm,ha,hx,ite_eq_left he]
  · simp only [hz he,inner_zero_right]

end WeightedCalderon.Extension
