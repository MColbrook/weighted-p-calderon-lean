module

public import FirstLogActualSourceTangentialUpperGradient
public import TangentialDatumUpperLevelSeparation
public import UpperStripHeightCancellation
public import ExteriorBallMeasure
public import NativeH1WindowRows
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.BallGeometry
public import NativeComponentActiveBandBounds

/-! First-log uniform adaptation by Codex AI; the following attributed source proof is retained.
 Actual source upper-strip measure with no initial lower-mass premise.
The real H2 tangential datum constructs genuine H10 cutoff tails and
therefore the exterior-anchored level separation. True source-native
height/radius energy, actual L2 band monotonicity, the displayed forcing
radius condition and exact Haar scaling derive the strip-measure bound.
One constant precedes caps/state/amplitude/component/levels/radius.
No energy, ellipticity, load, test, exterior-density or strip-estimate
certificate is an input. Native source rows, actual local amplitudes and
face datum bound remain explicit. Codex AI; reuse
attributed actual source, trace, Poincare and ordered-field proofs. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open PDE.Elliptic.Regularity.Quasilinear SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_source_tangential_upper_strip_measure {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1)))
      (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K)
    (hKt : K ⊆ E.target) (hV : IsOpen V) (hKV : K ⊆ V)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p B0 a : ℝ) (hp : 1 < p) (ha : 0 < a) :
    ∃ C0 : ℝ,0 < C0 ∧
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
      ∀ (z : EuclideanSpace ℝ (Fin (m+1))),z ∈ HalfSpace.boundary (m+1) →
      ∀ R k Hmax : ℝ,0 < R →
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
      μ*R ≤ Hmax-k →
      ((domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball z R ∩ {x | (Hmax+k)/2 ≤ wkpBaseCoordinateCLM N x}))^2 ≤
        C0*R^(m+1)*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
          (ball z R ∩ {x | k < wkpBaseCoordinateCLM N x ∧
            wkpBaseCoordinateCLM N x < (Hmax+k)/2}) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨G,hG,hGrad⟩ := exists_first_log_uniform_source_tangential_upper_gradient_height_budget
    E hE hEi K V hK hKt hV hKV f hf J0 J1 hJ1 p B0 a hp ha
  obtain ⟨Cs,hCs,hSep⟩ := exists_actual_tangential_datum_upper_level_separation (m := m)
  obtain ⟨D1,hD1,hCutoff⟩ :=
    PDE.Elliptic.Regularity.DeGiorgi.exists_ball_cutoffs_with_derivative_bound (n := m+1)
  let V0 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin (m+1))) 1)
  have hV0 : 0 < V0 :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  let Bv : ℝ := 2^(m+1)*V0
  let C0 : ℝ := 8*Cs*G*Bv
  refine ⟨C0,by dsimp only [C0,Bv];positivity,?_⟩
  intro b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hW hH J CJ Q S A B GQ GS hsys
    l hl z hz R k Hmax hR hka hkH hBall hdatum D P hupper hzero N hNupper hForce
  let μ0 := domainMeasure (m+1) (HalfSpace.upper (m+1))
  let b1 : ℝ := (Hmax+k)/2
  have hk : 0 ≤ k := (mul_pos ha hμ).le.trans hka
  obtain ⟨η,hη,hone,hη01,_hηD⟩ := hCutoff z R (2*R) hR (by linarith)
  have hs := hSep W H hW f hf hH l hl η θ k hk
    (fun y hy => hθ (hKV (hBall (hη (subset_tsupport η.toFun hy)))))
    (fun y hy => hdatum y (hη (subset_tsupport η.toFun hy)))
    z hz R hR (fun x hx => hone x (ball_subset_closedBall hx)) k b1 le_rfl
    (by dsimp only [b1];linarith only [hkH])
  let Eband : ℝ := ∑ i : Fin (m+1),∫ x in ball z R ∩
    {x | k < wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < b1},
      (wkpCoordinateCLM (singleDerivIndex (m+1) i) N x)^2 ∂μ0
  let Sband : ℝ := μ0.real (ball z R ∩
    {x | k < wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < b1})
  let Hmass : ℝ := μ0.real (ball z R ∩ {x | b1 ≤ wkpBaseCoordinateCLM N x})
  have hgap : b1-k=(Hmax-k)/2 := by dsimp only [b1];ring
  have hsep : ((Hmax-k)/2)^2*Hmass^2 ≤ Cs*R^2*Eband*Sband := by
    simpa only [hgap] using! hs
  have hband : Eband ≤ ∑ i : Fin (m+1),∫ x in ball z R ∩
      {x | k < wkpBaseCoordinateCLM N x},
        (wkpCoordinateCLM (singleDerivIndex (m+1) i) N x)^2 ∂μ0 := by
    apply Finset.sum_le_sum
    intro i hi
    apply setIntegral_mono_set (Lp.memLp _).integrable_sq.integrableOn
      (.of_forall fun _ => sq_nonneg _)
    exact .of_forall (fun x hx => ⟨hx.1,hx.2.1⟩)
  have henergy := hband.trans (hGrad b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hW hH
    J CJ Q S A B GQ GS hsys l hl z R k Hmax hR hka hkH hBall hdatum
    hupper hzero hNupper)
  have hnum := upper_strip_height_measure_cancel Cs G R (Hmax-k) μ
    (μ0.real (ball z (2*R))) Eband Sband Hmass hCs.le hG.le hR (sub_pos.mpr hkH)
    hμ.le measureReal_nonneg measureReal_nonneg hForce henergy hsep
  have hvol : μ0.real (ball z (2*R)) ≤ Bv*R^(m+1) := by
    have hr := WeightedCalderon.WeakProblem.euclidean_real_ball_mul z (show 0 < (2 : ℝ) by norm_num) R
    have hRscale := WeightedCalderon.WeakProblem.euclidean_real_ball_mul
      (0 : EuclideanSpace ℝ (Fin (m+1))) hR 1
    simp only [mul_one] at hRscale
    rw [hRscale] at hr
    have hm : μ0.real (ball z (2*R)) ≤ volume.real (ball z (2*R)) :=
      ENNReal.toReal_mono measure_ball_lt_top.ne (Measure.restrict_apply_le _ _)
    exact hm.trans_eq (by dsimp only [Bv,V0];rw [hr];ring)
  have hout := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hvol (show 0 ≤ 8*Cs*G by positivity))
    (show 0 ≤ Sband from measureReal_nonneg)
  calc
    _ ≤ 8*Cs*G*μ0.real (ball z (2*R))*Sband := hnum
    _ ≤ 8*Cs*G*(Bv*R^(m+1))*Sband := hout
    _ = _ := by dsimp only [C0];ring

end WeightedCalderon.CriticalRegularity
