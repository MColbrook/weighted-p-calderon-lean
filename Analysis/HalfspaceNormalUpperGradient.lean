module

public import NativeH1WindowRows
public import HalfspaceRelativeNormalEnergy
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.BallGeometry

/-! True no-trace upper-level gradient energy retaining the vector load.
The original all-H1 nonsymmetric equation is tested with its genuine cutoff
hard tail. Actual local weak rows identify the full inner-superlevel gradient,
and real L2/finite-ball bounds retain (1-k)^2/R^2 + M^2. All constants precede
the positive constitutive scale, nonzero vector load, state and radius.
No trace, symmetry, reflected PDE or desired energy estimate is supplied.
Codex AI; attributed native H1 energy and cutoff calculus. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

theorem exists_halfspace_normal_upper_gradient_height_budget {m : ℕ}
    (α Λ : ℝ) (hα : 0 < α) (hΛ : 0 ≤ Λ) :
    ∃ G : ℝ,0 < G ∧
      ∀ (P : EuclideanSpace ℝ (Fin (m+1))) (R : ℝ),0 < R →
      ∀ (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
        (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (σ M k0 : ℝ),
      0 < σ → 0 ≤ M → 0 ≤ k0 →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball P (2*R) →
        wkpBaseCoordinateCLM U x ≤ 1) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball P (2*R) →
        k0 < wkpBaseCoordinateCLM U x → ∀ ξ : Fin (m+1) → ℝ,
          (α*σ)*(∑ i,ξ i*ξ i) ≤ ∑ i,∑ j,A i j x*ξ j*ξ i) →
      (∀ i j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball P (2*R) →
        k0 < wkpBaseCoordinateCLM U x → ‖A i j x‖ ≤ Λ*σ) →
      (∀ j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball P (2*R) →
        k0 < wkpBaseCoordinateCLM U x → ‖F j x‖ ≤ M*σ) →
      (∀ V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
        nativeMatrixBilinear A (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) U)
          (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) V)=
            -(∑ j,⟪F j,wkpCoordinateCLM (singleDerivIndex (m+1) j) V⟫_ℝ)) →
      ∀ k : ℝ,k0 ≤ k → k < 1 →
      (∑ i : Fin (m+1),∫ x in ball P R ∩ {x | k < wkpBaseCoordinateCLM U x},
        (wkpCoordinateCLM (singleDerivIndex (m+1) i) U x)^2
          ∂domainMeasure (m+1) (HalfSpace.upper (m+1))) ≤
        G*((1-k)^2/R^2+M^2)*
          (domainMeasure (m+1) (HalfSpace.upper (m+1))).real (ball P (2*R)) := by
  obtain ⟨D,hD,hCutoff⟩ := PDE.Elliptic.Regularity.DeGiorgi.exists_ball_cutoffs_with_derivative_bound
    (n := m+1)
  let n : ℝ := (m+1 : ℕ)
  let K0 : ℝ := (16*(n^2*max Λ α)^2+6*α^2)*n
  let B : ℝ := K0*D^2+8*n+1
  let G : ℝ := B/α^2
  have hK0 : 0 ≤ K0 := by dsimp only [K0,n];positivity
  have hB : 0 < B := by dsimp only [B,n];positivity
  refine ⟨G,by dsimp only [G];positivity,?_⟩
  intro P R hR A F U σ M k0 hσ hM hk0 hupper hEll hA hF hEq k hk0k hk1
  have hk : 0 ≤ k := hk0.trans hk0k
  let μ0 := domainMeasure (m+1) (HalfSpace.upper (m+1))
  let E := ball P (2*R)
  let T := halfspaceUpperTailState k hk U
  obtain ⟨η,hη,hone,hη01,hηD⟩ := hCutoff P R (2*R) hR (by linarith)
  have hDη : ∀ x,‖fderiv ℝ η.toFun x‖ ≤ D/R := by
    intro x
    simpa only [show (2*R)-R=R by ring] using hηD x
  have hμE : μ0 E ≠ ⊤ := measure_ball_lt_top.ne
  have hEllk := hEll.mono (fun x hx hy hu => hx hy (hk0k.trans_lt hu))
  have hAk := fun i j => (hA i j).mono (fun x hx hy hu => hx hy (hk0k.trans_lt hu))
  have hFk := fun j => (hF j).mono (fun x hx hy hu => hx hy (hk0k.trans_lt hu))
  have he := halfspace_window_relative_H1_normal_caccioppoli E isOpen_ball.measurableSet
    hμE A F U k hk α Λ σ M 0 hα hΛ hσ hM le_rfl hEllk hAk η hη01 hη
    (hEq (cutoffCLM (squaredCutoff η) T)) (D/R) (by positivity) hDη
    (fun j => by simpa only [zero_add,mul_one] using hFk j)
  have hGrad := native_halfspace_upper_window_gradient_le_cutoff U (ball P R) isOpen_ball
    k hk η (fun x hx => hone x (ball_subset_closedBall hx))
  have hTail : ∀ᵐ x ∂μ0,x ∈ E → ‖wkpBaseCoordinateCLM T x‖^2 ≤ (1-k)^2 := by
    filter_upwards [halfspaceUpperTailState_base_ae k hk U,hupper] with x ht hu hx
    change wkpBaseCoordinateCLM T x=max (wkpBaseCoordinateCLM U x-k) 0 at ht
    rw [ht,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    apply pow_le_pow_left₀ (le_max_right _ _)
    exact max_le (by linarith only [hu hx]) (sub_nonneg.mpr hk1.le)
  have hInt : Integrable (fun x => ‖wkpBaseCoordinateCLM T x‖^2) μ0 := by
    simpa only [Real.norm_eq_abs,sq_abs] using (Lp.memLp (wkpBaseCoordinateCLM T)).integrable_sq
  letI : IsFiniteMeasure (μ0.restrict E) := isFiniteMeasure_restrict.mpr hμE
  have hI : (∫ x in E,‖wkpBaseCoordinateCLM T x‖^2 ∂μ0) ≤ (1-k)^2*μ0.real E := by
    have hh : (∫ x in E,‖wkpBaseCoordinateCLM T x‖^2 ∂μ0) ≤
        ∫ _x in E,(1-k)^2 ∂μ0 := by
      apply integral_mono_ae hInt.integrableOn (integrable_const _)
      filter_upwards [hTail.filter_mono (ae_mono Measure.restrict_le_self),
        ae_restrict_mem isOpen_ball.measurableSet] with x hx he
      exact hx he
    exact hh.trans_eq (by simp [integral_const,Measure.real,smul_eq_mul,mul_comm])
  have hVol : μ0.real (E ∩ {x | k < wkpBaseCoordinateCLM U x}) ≤ μ0.real E :=
    ENNReal.toReal_mono hμE (measure_mono inter_subset_left)
  have hG := mul_le_mul_of_nonneg_left hGrad (sq_nonneg α)
  have hFirst := mul_le_mul_of_nonneg_left hI (show 0 ≤ K0*(D/R)^2 by positivity)
  have hLoad := mul_le_mul_of_nonneg_left hVol (show 0 ≤ 8*n*M^2 by dsimp [n];positivity)
  have hraw : α^2*(∑ i : Fin (m+1),∫ x in ball P R ∩ {x | k < wkpBaseCoordinateCLM U x},
      (wkpCoordinateCLM (singleDerivIndex (m+1) i) U x)^2 ∂μ0) ≤
      (K0*D^2*((1-k)^2/R^2)+8*n*M^2)*μ0.real E := by
    dsimp only [K0,n] at hFirst hLoad
    norm_num only [Nat.cast_add,Nat.cast_one,zero_add,one_pow,mul_one] at he hFirst hLoad
    have hh := hG.trans (he.trans (add_le_add hFirst hLoad))
    dsimp only [K0,n] at hh ⊢
    norm_num only [Nat.cast_add,Nat.cast_one] at hh ⊢
    convert! hh using 1 <;> ring
  have hcoeff : K0*D^2*((1-k)^2/R^2)+8*n*M^2 ≤ B*((1-k)^2/R^2+M^2) := by
    have hx : 0 ≤ (1-k)^2/R^2 := by positivity
    have hy : 0 ≤ M^2 := sq_nonneg _
    have hc : 0 ≤ K0*D^2 := mul_nonneg hK0 (sq_nonneg _)
    have hn : 0 ≤ 8*n := by dsimp [n];positivity
    dsimp only [B]
    nlinarith only [hx,hy,mul_nonneg hc hy,mul_nonneg hn hx]
  have hbound := hraw.trans (mul_le_mul_of_nonneg_right hcoeff measureReal_nonneg)
  calc
    _ ≤ (B*((1-k)^2/R^2+M^2)*μ0.real E)/α^2 :=
      (le_div_iff₀ (sq_pos_of_pos hα)).mpr (by nlinarith only [hbound])
    _ = _ := by dsimp only [G,E,μ0];ring

end WeightedCalderon.CriticalRegularity
