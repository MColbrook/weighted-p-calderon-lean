module

public import FirstLogActualSourceTangentialUpperCaccioppoli
public import HalfspaceUpperTailSobolevMeasure
public import NativeFiniteStripCounting
public import TangentialDatumUpperLevelSeparation
public import UpperStripHeightCancellation
public import ExteriorBallMeasure
public import NativeH1WindowRows
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.BallGeometry
public import NativeComponentActiveBandBounds

/-! First-log uniform adaptation by Codex AI; the following attributed source proof is retained.
 Actual relative-height source-native tangential measure recurrence. The genuine source energy retains the terminal-height gap instead of discarding it. If R <= Hamp-k0, both forcing and cutoff terms share (Hamp-k0)^2; the resulting outside constant precedes ALL terminal heights and base levels as well as caps/states/amplitudes/radii. This enables a height-independent small-measure threshold after normalizing that gap. No reflected/all-H1 tangential PDE or assumed estimate is inserted. Codex AI; reuse attributed actual source Caccioppoli and native function-only Sobolev/height. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open PDE.Elliptic.Regularity.Quasilinear SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_source_tangential_relative_ball_measure_decay {m : ℕ}
    {q : ENNReal} (hq2 : 2 ≤ q)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (hqtop : q ≠ (⊤ : ENNReal))
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1)))
      (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K)
    (hKt : K ⊆ E.target) (hV : IsOpen V) (hKV : K ⊆ V)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p B0 a : ℝ) (hp : 1 < p) (ha : 0 < a)
     :
    ∃ C : ℝ,0 < C ∧
      ∀ Hamp k0 : ℝ,a ≤ k0 → k0 < Hamp →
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
      ∀ R : ℝ,0 < R → R ≤ Hamp-k0 →
      ball z R ⊆ K →
      (∀ y : EuclideanSpace ℝ (Fin m),joinTangentialNormal (y,0) ∈ ball z R →
        PDE.partialDeriv l f (joinTangentialNormal (y,0)) ≤ a*μ) →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩;
      let P := nativeH1GradientField D (W+H);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball z R →
        ‖chartGradientMap E x (P.val (baseIndex (m+1) 1) x)‖ ≤ μ) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball z R → nativeFluxOwnLoad Q x=0) →
      let N := partialDerivCLM l (W+H);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball z R →
        wkpBaseCoordinateCLM N x ≤ Hamp*μ) →
      ∀ r ρ k h : ℝ,0 < r → r < ρ → ρ ≤ R → k0 ≤ k → k < h → h ≤ Hamp →
      let ar := ((2*R)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball z r ∩ {x | h*μ < wkpBaseCoordinateCLM N x})
      let er := ((2*R)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball z ρ ∩ {x | k*μ < wkpBaseCoordinateCLM N x})
      ar ≤ (C*(Hamp-k0)^2*(1+(R/(ρ-r))^2)/(h-k)^2)^(q.toReal/2)*er^(q.toReal/2) := by
  classical
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨Ca,hCa,hEnergy⟩ := exists_first_log_uniform_source_tangential_upper_caccioppoli
    E hE hEi K V hK hKt hV hKV f hf J0 J1 hJ1 p B0 a hp ha
  obtain ⟨Cs,hCs,hDecay⟩ := exists_halfspace_H1_tail_measure_decay_of_gradient_bound
    (m := m) hq2 hq hqtop
  obtain ⟨D,hD,hcut⟩ := PDE.Elliptic.Regularity.DeGiorgi.exists_ball_cutoffs_with_derivative_bound
    (n := m+1)
  let C : ℝ := (4*Cs^2*Ca)*(D^2+1)
  have hC : 0 < C := by dsimp only [C];positivity
  refine ⟨C,hC,?_⟩
  intro Hamp k0 hak0 hk0H b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hW hH J CJ Q S A Bmat GQ GS hsys
    l hl z hz R hR hRgap hBall hdatum Dom P hupper hzero N hNupper
    r ρ k h hr hrρ hρR hak hkh hhH ar er
  have hk : 0 ≤ k*μ := mul_nonneg (ha.le.trans (hak0.trans hak)) hμ.le
  have hkH : k*μ ≤ Hamp*μ :=
    mul_le_mul_of_nonneg_right (hkh.le.trans hhH) hμ.le
  have hka : a*μ ≤ k*μ := mul_le_mul_of_nonneg_right (hak0.trans hak) hμ.le
  obtain ⟨η,hη,hone,hη01,hηD⟩ := hcut z r ρ hr hrρ
  have hρball : ball z ρ ⊆ ball z R := ball_subset_ball hρR
  have hμρ : domainMeasure (m+1) (HalfSpace.upper (m+1)) (ball z ρ) ≠ (⊤ : ENNReal) :=
    measure_ball_lt_top.ne
  have hdatumη : ∀ y : EuclideanSpace ℝ (Fin m),
      η.toFun (joinTangentialNormal (y,0)) ≠ 0 →
      PDE.partialDeriv l f (joinTangentialNormal (y,0)) ≤ k*μ := by
    intro y hy
    exact (hdatum y (hρball (hη (subset_tsupport η.toFun hy)))).trans hka
  have hupperρ : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball z ρ →
      ‖chartGradientMap E x (P.val (baseIndex (m+1) 1) x)‖ ≤ μ :=
    hupper.mono (fun x hx hy => hx (hρball hy))
  have hzeroη : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      η.toFun x ≠ 0 → nativeFluxOwnLoad Q x=0 :=
    hzero.mono (fun x hx hy => hx (hρball (hη (subset_tsupport η.toFun hy))))
  have he := hEnergy b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hW hH J CJ Q S A Bmat GQ GS hsys
    l hl (k*μ) hka (ball z ρ) isOpen_ball.measurableSet hμρ (hρball.trans hBall)
    η hη hη01 (D/(ρ-r)) (div_nonneg hD.le (sub_pos.mpr hrρ).le) hηD
    hdatumη hupperρ hzeroη
  let T := halfspaceUpperTailState (k*μ) hk N
  let e0 := (domainMeasure (m+1) (HalfSpace.upper (m+1))).real
    (ball z ρ ∩ {x | k*μ < wkpBaseCoordinateCLM N x})
  have hmoment := halfspace_H1_upper_tail_local_moment N (ball z ρ)
    isOpen_ball.measurableSet hμρ (Hamp*μ) (k*μ) hk hkH
    (hNupper.mono (fun x hx hy => hx (hρball hy)))
  let G : ℝ := Ca*((D/(ρ-r))^2*(Hamp*μ-k*μ)^2+μ^2)
  have hG : 0 ≤ G := by dsimp only [G];positivity
  have hgrad : ‖wkpGradientCLM (cutoffCLM η T)‖^2 ≤ G*e0 := by
    have hh := mul_le_mul_of_nonneg_left hmoment (by positivity : 0 ≤ (D/(ρ-r))^2)
    have hh' := mul_le_mul_of_nonneg_left (add_le_add_right hh (μ^2*e0)) hCa.le
    change ‖wkpGradientCLM (cutoffCLM η T)‖^2 ≤
      Ca*((D/(ρ-r))^2*(∫ x in ball z ρ,‖wkpBaseCoordinateCLM T x‖^2
        ∂domainMeasure (m+1) (HalfSpace.upper (m+1)))+μ^2*e0) at he
    exact he.trans (by
      convert! hh' using 1 <;> dsimp only [G,e0,T] <;> ring)
  have hd := hDecay z hz R hR (ball z ρ) isOpen_ball.measurableSet hμρ hρball
    N (k*μ) hk η hη G hG hgrad (h*μ) (mul_lt_mul_of_pos_right hkh hμ)
    (ball z r) isOpen_ball.measurableSet (ball_subset_ball hrρ.le)
    (fun x hx => hone x (ball_subset_closedBall hx))
  have hheight : (Hamp-k)^2 ≤ (Hamp-k0)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr (hkh.le.trans hhH)) (sub_le_sub_left hak Hamp) 2
  have hR2 : R^2 ≤ (Hamp-k0)^2 := pow_le_pow_left₀ hR.le hRgap 2
  have hbracket : D^2*(Hamp-k)^2*(R/(ρ-r))^2+R^2 ≤
      (D^2+1)*(Hamp-k0)^2*(1+(R/(ρ-r))^2) := by
    have hh := mul_le_mul_of_nonneg_left hheight
      (mul_nonneg (sq_nonneg D) (sq_nonneg (R/(ρ-r))))
    have ha0 : 0 ≤ D^2*(Hamp-k0)^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hr0 : 0 ≤ (R/(ρ-r))^2*(Hamp-k0)^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith only [hh,hR2,ha0,hr0]
  have hraw : Cs^2*(2*R)^2*G/(h*μ-k*μ)^2 ≤
      C*(Hamp-k0)^2*(1+(R/(ρ-r))^2)/(h-k)^2 := by
    calc
      _ = (4*Cs^2*Ca)*(D^2*(Hamp-k)^2*(R/(ρ-r))^2+R^2)/(h-k)^2 := by
        dsimp only [G]
        field_simp [hμ.ne',(sub_pos.mpr hkh).ne',(sub_pos.mpr hrρ).ne']
        <;> ring
      _ ≤ (4*Cs^2*Ca)*((D^2+1)*(Hamp-k0)^2*(1+(R/(ρ-r))^2))/(h-k)^2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hbracket (by positivity)) (sq_nonneg _)
      _ = _ := by dsimp only [C];ring
  have hd' : ar ≤ (Cs^2*(2*R)^2*G/(h*μ-k*μ)^2)^(q.toReal/2)*er^(q.toReal/2) := hd
  exact hd'.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) hraw (by positivity))
    (Real.rpow_nonneg (by dsimp only [er];positivity) _))

end WeightedCalderon.CriticalRegularity
