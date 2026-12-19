module

public import FirstLogActualSourceTangentialUpperCaccioppoli
public import NativeH1WindowRows
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.BallGeometry
public import NativeComponentActiveBandBounds

/-! First-log uniform adaptation by Codex AI; the following attributed source proof is retained.
 True source-native tangential upper-gradient height/radius budget.
Actual smooth ball cutoffs, the already derived source Caccioppoli,
true local weak-row agreement and genuine finite-ball L2 bounds derive
the literal ((Hmax-k)^2/R^2 + mu^2)*volume estimate. One outside
constant precedes all caps, states, amplitudes, levels and radii.
No energy, matrix/load or tail-admissibility certificate is supplied.
The actual source rows/local physical and component amplitudes remain
explicit. Codex AI; attributed source graph/trace/
constitutive bounds and pinned PDEAtlas/Mathlib cutoff-integral calculus. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open PDE.Elliptic.Regularity.Quasilinear SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_source_tangential_upper_gradient_height_budget {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1)))
      (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K)
    (hKt : K ⊆ E.target) (hV : IsOpen V) (hKV : K ⊆ V)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p B0 a : ℝ) (hp : 1 < p) (ha : 0 < a) :
    ∃ G0 : ℝ,0 < G0 ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈K →
        |b (E.symm x)|≤J0 ∧ ‖gradient b (E.symm x)‖≤J1) →
      ∀ μ ε L : ℝ,(hμ : 0 < μ) → μ ≤ B0 → 0 < ε → 1 ≤ L →
      ∀ (θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤),
      EqOn θ.toFun (fun _ => 1) V →
      ∀ W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)),
      lowerOrderCLM (by omega : 1 ≤ 2) W ∈
        (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule →
      ((wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f) →
      ∀ (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) →
          EuclideanSpace ℝ (Fin (m+1))) (CJ : ℝ≥0)
        (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      NativeAllGradientRowSystemOn E p ε L b K θ W H J CJ Q S A B GQ GS →
      ∀ l : Fin (m+1),l ≠ Fin.last m →
      ∀ (z : EuclideanSpace ℝ (Fin (m+1))) (R k Hmax : ℝ),0 < R →
      a*μ ≤ k → k < Hmax → ball z (2*R) ⊆ K →
      (∀ y : EuclideanSpace ℝ (Fin m),joinTangentialNormal (y,0) ∈ ball z (2*R) →
        PDE.partialDeriv l f (joinTangentialNormal (y,0)) ≤ k) →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩;
      let P := nativeH1GradientField D (W+H);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball z (2*R) →
        ‖chartGradientMap E x (P.val (baseIndex (m+1) 1) x)‖ ≤ μ) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball z (2*R) → nativeFluxOwnLoad Q x=0) →
      let N := partialDerivCLM l (W+H);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball z (2*R) →
        wkpBaseCoordinateCLM N x ≤ Hmax) →
      (∑ i : Fin (m+1),∫ x in ball z R ∩ {x | k < wkpBaseCoordinateCLM N x},
        (wkpCoordinateCLM (singleDerivIndex (m+1) i) N x)^2
          ∂domainMeasure (m+1) (HalfSpace.upper (m+1))) ≤
        G0*((Hmax-k)^2/R^2+μ^2)*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
          (ball z (2*R)) := by
  obtain ⟨C,hC,hEnergy⟩ := exists_first_log_uniform_source_tangential_upper_caccioppoli
    E hE hEi K V hK hKt hV hKV f hf J0 J1 hJ1 p B0 a hp ha
  obtain ⟨D1,hD1,hCutoff⟩ :=
    PDE.Elliptic.Regularity.DeGiorgi.exists_ball_cutoffs_with_derivative_bound (n := m+1)
  let G0 : ℝ := C*(D1^2+1)
  refine ⟨G0,by dsimp only [G0];positivity,?_⟩
  intro b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hW hH J CJ Q S A B GQ GS hsys
    l hl z R k Hmax hR hka hkH hBall hdatum D P hupper hzero N hNupper
  have hk : 0 ≤ k := (mul_pos ha hμ).le.trans hka
  let T := halfspaceUpperTailState k hk N
  let μ0 := domainMeasure (m+1) (HalfSpace.upper (m+1))
  let O := ball z (2*R)
  obtain ⟨η,hη,hone,hη01,hηD⟩ := hCutoff z R (2*R) hR (by linarith)
  have hDη : ∀ x,‖fderiv ℝ η.toFun x‖ ≤ D1/R := by
    intro x
    simpa only [show (2*R)-R=R by ring] using hηD x
  have hz : ∀ᵐ x ∂μ0,η.toFun x ≠ 0 → nativeFluxOwnLoad Q x=0 := by
    filter_upwards [hzero] with x hx he
    exact hx (hη (subset_tsupport η.toFun he))
  have he := hEnergy b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hW hH J CJ Q S A B GQ GS hsys
    l hl k hka O isOpen_ball.measurableSet measure_ball_lt_top.ne hBall η hη hη01
    (D1/R) (by positivity) hDη
    (fun y hy => hdatum y (hη (subset_tsupport η.toFun hy))) hupper hz
  have hgrad := native_halfspace_upper_window_gradient_le_cutoff N (ball z R) isOpen_ball
    k hk η (fun x hx => hone x (ball_subset_closedBall hx))
  have htail : ∀ᵐ x ∂μ0,x ∈ O →
      ‖wkpBaseCoordinateCLM T x‖^2 ≤ (Hmax-k)^2 := by
    filter_upwards [halfspaceUpperTailState_base_ae k hk N,hNupper] with x ht hu hx
    change wkpBaseCoordinateCLM T x=max (wkpBaseCoordinateCLM N x-k) 0 at ht
    rw [ht,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    apply pow_le_pow_left₀ (le_max_right _ _)
    exact max_le (by linarith only [hu hx]) (sub_nonneg.mpr hkH.le)
  have hint : Integrable (fun x => ‖wkpBaseCoordinateCLM T x‖^2) μ0 := by
    simpa only [Real.norm_eq_abs,sq_abs] using (Lp.memLp (wkpBaseCoordinateCLM T)).integrable_sq
  letI : IsFiniteMeasure (μ0.restrict O) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hI : (∫ x in O,‖wkpBaseCoordinateCLM T x‖^2 ∂μ0) ≤ (Hmax-k)^2*μ0.real O := by
    have hh : (∫ x in O,‖wkpBaseCoordinateCLM T x‖^2 ∂μ0) ≤
        ∫ _x in O,(Hmax-k)^2 ∂μ0 := by
      apply integral_mono_ae hint.integrableOn (integrable_const _)
      filter_upwards [htail.filter_mono (ae_mono Measure.restrict_le_self),
        ae_restrict_mem isOpen_ball.measurableSet] with x hx ho
      exact hx ho
    exact hh.trans_eq (by simp only [integral_const,Measure.real,
      Measure.restrict_apply_univ,smul_eq_mul];ring)
  have hvol : μ0.real (O ∩ {x | k < wkpBaseCoordinateCLM N x}) ≤ μ0.real O :=
    ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono inter_subset_left)
  have hraw := he.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hI (sq_nonneg (D1/R)))
      (mul_le_mul_of_nonneg_left hvol (sq_nonneg μ))) hC.le)
  have hraw0 :
      (∑ i : Fin (m+1),∫ x in ball z R ∩ {x | k < wkpBaseCoordinateCLM N x},
        (wkpCoordinateCLM (singleDerivIndex (m+1) i) N x)^2 ∂μ0) ≤
        C*(D1^2*((Hmax-k)^2/R^2)+μ^2)*μ0.real O := by
    convert! hgrad.trans hraw using 1 <;> ring
  have hx : 0 ≤ (Hmax-k)^2/R^2 := by positivity
  have hy : 0 ≤ μ^2 := sq_nonneg _
  have hcoef : D1^2*((Hmax-k)^2/R^2)+μ^2 ≤
      (D1^2+1)*((Hmax-k)^2/R^2+μ^2) := by
    nlinarith only [hx,mul_nonneg (sq_nonneg D1) hy]
  exact hraw0.trans (by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcoef hC.le) (show 0 ≤ μ0.real O from measureReal_nonneg)
    simpa only [G0,mul_assoc,μ0,O] using hh)

end WeightedCalderon.CriticalRegularity
