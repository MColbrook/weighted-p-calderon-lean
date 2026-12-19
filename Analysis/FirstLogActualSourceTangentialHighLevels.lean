module

public import FirstLogActualSourceTangentialUpperStripMeasure
public import NativeFiniteStripCounting
public import TangentialDatumUpperLevelSeparation
public import UpperStripHeightCancellation
public import ExteriorBallMeasure
public import NativeH1WindowRows
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.BallGeometry
public import NativeComponentActiveBandBounds

/-! First-log uniform adaptation by Codex AI; the following attributed source proof is retained.
 Actual source-native finite high-level initialization.
Every strip estimate is derived from the genuine source weak equation,
actual H10 smooth-datum tail and its proved exterior-density Poincare step.
Finite disjoint-band counting selects a positive terminal radius and a
level BEFORE all caps, states, amplitudes, components and centers. No
initial small upper/lower-set measure, test/energy or strip certificate
is supplied. The source-native row system, genuine H2 affine trace,
local physical/component amplitudes and smooth face bound remain explicit.
This is initialization, not yet the strict pointwise upper-drop or full
original boundary C1-alpha theorem. Codex AI;
reuse attributed native source/Poincare proofs and actual finite counting. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open PDE.Elliptic.Regularity.Quasilinear SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_source_tangential_high_level_small_measure {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1)))
      (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K)
    (hKt : K ⊆ E.target) (hV : IsOpen V) (hKV : K ⊆ V)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p B0 a : ℝ) (hp : 1 < p) (ha : 0 < a)
    (Hamp ηsmall : ℝ) (haH : a < Hamp) (hηsmall : 0 < ηsmall) :
    ∃ δ k : ℝ,0 < δ ∧ a ≤ k ∧ k < Hamp ∧ δ=Hamp-k ∧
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
      ∀ R : ℝ,0 < R → R ≤ δ →
      ball z (2*R) ⊆ K →
      (∀ y : EuclideanSpace ℝ (Fin m),joinTangentialNormal (y,0) ∈ ball z (2*R) →
        PDE.partialDeriv l f (joinTangentialNormal (y,0)) ≤ a*μ) →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩;
      let P := nativeH1GradientField D (W+H);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball z (2*R) →
        ‖chartGradientMap E x (P.val (baseIndex (m+1) 1) x)‖ ≤ μ) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball z (2*R) → nativeFluxOwnLoad Q x=0) →
      let N := partialDerivCLM l (W+H);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball z (2*R) →
        wkpBaseCoordinateCLM N x ≤ Hamp*μ) →
      (domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball z R ∩ {x | k*μ < wkpBaseCoordinateCLM N x}) ≤ ηsmall*R^(m+1) := by
  classical
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨C,hC,hStrip⟩ := exists_first_log_uniform_source_tangential_upper_strip_measure
    E hE hEi K V hK hKt hV hKV f hf J0 J1 hJ1 p B0 a hp ha
  let V0 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin (m+1))) 1)
  have hV0 : 0 < V0 :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  let B : ℝ := C*V0+1
  have hB : 0 < B := by dsimp only [B];positivity
  obtain ⟨Nt,hNt⟩ := exists_nat_gt (B/ηsmall^2)
  have hNtpos : (0 : ℝ) < Nt := (div_pos hB (sq_pos_of_pos hηsmall)).trans hNt
  let Lev (j : ℕ) : ℝ := Hamp-(Hamp-a)*(1/2 : ℝ)^j
  have hLev : StrictMono Lev := fun i j hij =>
    sub_lt_sub_left (mul_lt_mul_of_pos_left
      (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hij) (sub_pos.mpr haH)) Hamp
  have hLev0 : Lev 0=a := by simp [Lev]
  have hLevLow (j : ℕ) : a ≤ Lev j := by
    simpa only [hLev0] using hLev.monotone (Nat.zero_le j)
  have hLevH (j : ℕ) : Lev j < Hamp :=
    sub_lt_self Hamp (mul_pos (sub_pos.mpr haH) (pow_pos (by norm_num) j))
  have hNext (j : ℕ) : (Hamp+Lev j)/2=Lev (j+1) := by
    dsimp only [Lev];rw [pow_succ];ring
  refine ⟨Hamp-Lev Nt,Lev Nt,sub_pos.mpr (hLevH Nt),hLevLow Nt,hLevH Nt,rfl,?_⟩
  intro b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hW hH J CJ Q S A Bmat GQ GS hsys
    l hl z hz R hR hRδ hBall hdatum D P hupper hzero N hNupper
  let μ0 := domainMeasure (m+1) (HalfSpace.upper (m+1))
  let ν := μ0.restrict (ball z R)
  have hfin : μ0 (ball z R) ≠ (⊤ : ENNReal) := measure_ball_lt_top.ne
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hfin
  have hmureal (S0 : Set (EuclideanSpace ℝ (Fin (m+1)))) (hS0 : MeasurableSet S0) :
      ν.real S0=μ0.real (ball z R ∩ S0) := by
    simp only [ν,Measure.real,Measure.restrict_apply hS0,inter_comm]
  have hmeas : Measurable (wkpBaseCoordinateCLM N) :=
    (Lp.stronglyMeasurable _).measurable
  let Levels (j : ℕ) : ℝ := Lev j*μ
  have hLevels : StrictMono Levels :=
    fun i j hij => mul_lt_mul_of_pos_right (hLev hij) hμ
  have hstep (j : ℕ) (hj : j < Nt) :
      ν.real {x | Levels (j+1) ≤ wkpBaseCoordinateCLM N x}^2 ≤
        (C*R^(m+1))*ν.real {x | Levels j < wkpBaseCoordinateCLM N x ∧
          wkpBaseCoordinateCLM N x < Levels (j+1)} := by
    have hRj : R ≤ Hamp-Lev j :=
      hRδ.trans (sub_le_sub_left (hLev.monotone hj.le) Hamp)
    have hForce : μ*R ≤ Hamp*μ-Levels j := by
      have hh := mul_le_mul_of_nonneg_left hRj hμ.le
      dsimp only [Levels]
      nlinarith only [hh]
    have hka : a*μ ≤ Levels j :=
      mul_le_mul_of_nonneg_right (hLevLow j) hμ.le
    have hkH : Levels j < Hamp*μ :=
      mul_lt_mul_of_pos_right (hLevH j) hμ
    have hh := hStrip b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hW hH J CJ Q S A Bmat GQ GS hsys
      l hl z hz R (Levels j) (Hamp*μ) hR hka hkH hBall
      (fun y hy => (hdatum y hy).trans hka) hupper hzero hNupper hForce
    have hNextScaled : (Hamp*μ+Levels j)/2=Levels (j+1) := by
      dsimp only [Levels]
      rw [← hNext]
      ring
    rw [hNextScaled] at hh
    have hS0 : MeasurableSet {x | Levels j < wkpBaseCoordinateCLM N x ∧
        wkpBaseCoordinateCLM N x < Levels (j+1)} := by
      change MeasurableSet ({x | Levels j < wkpBaseCoordinateCLM N x} ∩
        {x | wkpBaseCoordinateCLM N x < Levels (j+1)})
      exact (measurableSet_lt measurable_const hmeas).inter
        (measurableSet_lt hmeas measurable_const)
    rw [hmureal _ (measurableSet_le measurable_const hmeas),hmureal _ hS0]
    exact hh
  have hd := finite_level_measure_sq_le_of_strip_control ν (wkpBaseCoordinateCLM N)
    hmeas Levels hLevels (by positivity : 0 ≤ C*R^(m+1)) Nt hstep
  have hVol : ν.real univ ≤ V0*R^(m+1) := by
    have heq : ν.real univ=μ0.real (ball z R) := by
      simp only [ν,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    rw [heq]
    have hh := WeightedCalderon.WeakProblem.euclidean_real_ball_mul z hR 1
    have hv : μ0.real (ball z R) ≤ volume.real (ball z R) :=
      ENNReal.toReal_mono measure_ball_lt_top.ne (Measure.restrict_apply_le _ _)
    exact hv.trans_eq (by simpa only [mul_one,mul_comm,V0] using hh)
  have hbound : (Nt : ℝ)*ν.real {x | Levels Nt ≤ wkpBaseCoordinateCLM N x}^2 ≤
      B*(R^(m+1))^2 := by
    have hh := hd.trans (mul_le_mul_of_nonneg_left hVol (by positivity : 0 ≤ C*R^(m+1)))
    have hCB : C*V0 ≤ B := by dsimp only [B];linarith
    exact hh.trans (by
      calc C*R^(m+1)*(V0*R^(m+1)) = (C*V0)*(R^(m+1))^2 := by ring
           _ ≤ B*(R^(m+1))^2 := mul_le_mul_of_nonneg_right hCB (sq_nonneg _))
  have hsmall : ν.real {x | Levels Nt ≤ wkpBaseCoordinateCLM N x} ≤ ηsmall*R^(m+1) := by
    by_contra h
    have hlt := lt_of_not_ge h
    have hRn : 0 < R^(m+1) := pow_pos hR _
    have hsq := (sq_lt_sq₀ (mul_nonneg hηsmall.le hRn.le) measureReal_nonneg).mpr hlt
    have hNB : B < (Nt : ℝ)*ηsmall^2 :=
      (div_lt_iff₀ (sq_pos_of_pos hηsmall)).mp hNt
    have hstrict := mul_lt_mul_of_pos_right hNB (sq_pos_of_pos hRn)
    have hlarge := mul_lt_mul_of_pos_left hsq hNtpos
    nlinarith only [hbound,hstrict,hlarge]
  have hs : {x | Levels Nt < wkpBaseCoordinateCLM N x} ⊆
      {x | Levels Nt ≤ wkpBaseCoordinateCLM N x} := by
    intro x hx
    change Levels Nt < wkpBaseCoordinateCLM N x at hx
    change Levels Nt ≤ wkpBaseCoordinateCLM N x
    exact hx.le
  have hout := (measureReal_mono (μ := ν) hs).trans hsmall
  rw [hmureal _ (measurableSet_lt measurable_const hmeas)] at hout
  exact hout

end WeightedCalderon.CriticalRegularity
