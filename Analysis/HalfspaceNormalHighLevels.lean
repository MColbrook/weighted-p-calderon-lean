module

public import HalfspaceNormalUpperStripMeasure
public import NativeFiniteStripCounting

/-! A genuine terminal high level for the no-trace halfspace normal law.
The finite disjoint-strip count is applied to the actual half-ball measure,
after proving every strip estimate from the actual vector-load equation.
The terminal forcing threshold is positive and precedes all radii/states.
No initial high-level smallness, reflected PDE or upper-drop is assumed.
Codex AI; finite counting attributed to PDEAtlas. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

theorem exists_halfspace_normal_high_level_small_measure {m : ℕ}
    (α Λ β η k0 : ℝ) (hα : 0<α) (hΛ : 0≤Λ) (hβ : 0<β)
    (hη : 0<η) (hk0 : 0≤k0) (hk01 : k0<1) :
    ∃ δ k : ℝ,0<δ ∧ k0≤k ∧ k<1 ∧ δ=1-k ∧
      ∀ (P : EuclideanSpace ℝ (Fin (m+1))),P ∈ HalfSpace.boundary (m+1) →
      ∀ R : ℝ,0 < R →
      ∀ (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
        (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (σ M : ℝ),
      0 < σ → 0 ≤ M →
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
      β*R^(m+1) ≤ (domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball P R ∩ {x | wkpBaseCoordinateCLM U x ≤ k0}) →
      M*R≤δ →
      (domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball P R∩{x | k<wkpBaseCoordinateCLM U x})≤η*R^(m+1) := by
  classical
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨C,hC,hstrip⟩ := exists_halfspace_normal_upper_strip_measure_bound α Λ β hα hΛ hβ
  let V0 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin (m+1))) 1)
  have hV0 : 0<V0 :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  let B : ℝ := C*V0+1
  have hB : 0<B := by dsimp only [B];positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (B/η^2)
  have hNpos : (0 : ℝ)<N := (div_pos hB (sq_pos_of_pos hη)).trans hN
  let L (j : ℕ) : ℝ := 1-(1-k0)*(1/2 : ℝ)^j
  have hL : StrictMono L := fun i j hij =>
    sub_lt_sub_left (mul_lt_mul_of_pos_left
      (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hij) (sub_pos.mpr hk01)) 1
  have hL0 : L 0=k0 := by simp [L]
  have hLlower (j : ℕ) : k0≤L j := by
    simpa only [hL0] using hL.monotone (Nat.zero_le j)
  have hL1 (j : ℕ) : L j<1 :=
    sub_lt_self 1 (mul_pos (sub_pos.mpr hk01) (pow_pos (by norm_num) j))
  have hnext (j : ℕ) : (1+L j)/2=L (j+1) := by
    dsimp only [L];rw [pow_succ];ring
  refine ⟨1-L N,L N,sub_pos.mpr (hL1 N),hLlower N,hL1 N,rfl,?_⟩
  intro P hP R hR A F U σ M hσ hM hupper hEll hA hF hEq hlower hMR
  let μ0 := domainMeasure (m+1) (HalfSpace.upper (m+1))
  let μ := μ0.restrict (ball P R)
  have hfin : μ0 (ball P R)≠∞ := measure_ball_lt_top.ne
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin
  have hmureal (S : Set (EuclideanSpace ℝ (Fin (m+1)))) (hS : MeasurableSet S) :
      μ.real S=μ0.real (ball P R∩S) := by
    simp only [μ,Measure.real,Measure.restrict_apply hS,inter_comm]
  have hmeas : Measurable (wkpBaseCoordinateCLM U) :=
    (Lp.stronglyMeasurable _).measurable
  have hstep (j : ℕ) (hj : j<N) :
      μ.real {x | L (j+1)≤wkpBaseCoordinateCLM U x}^2≤
        (C*R^(m+1))*μ.real {x | L j<wkpBaseCoordinateCLM U x ∧
          wkpBaseCoordinateCLM U x<L (j+1)} := by
    have hload : M*R≤1-L j :=
      hMR.trans (sub_le_sub_left (hL.monotone hj.le) 1)
    have hh := hstrip P hP R hR A F U σ M k0 hσ hM hk0
      hupper hEll hA hF hEq hlower (L j) (hLlower j) (hL1 j) hload
    have hS : MeasurableSet {x | L j<wkpBaseCoordinateCLM U x ∧
        wkpBaseCoordinateCLM U x<L (j+1)} := by
      change MeasurableSet ({x | L j<wkpBaseCoordinateCLM U x} ∩
        {x | wkpBaseCoordinateCLM U x<L (j+1)})
      exact (measurableSet_lt measurable_const hmeas).inter
        (measurableSet_lt hmeas measurable_const)
    rw [hmureal _ (measurableSet_le measurable_const hmeas),hmureal _ hS]
    simpa only [hnext] using hh
  have hd := finite_level_measure_sq_le_of_strip_control μ (wkpBaseCoordinateCLM U)
    hmeas L hL (by positivity : 0≤C*R^(m+1)) N hstep
  have hVol : μ.real univ≤V0*R^(m+1) := by
    have heq : μ.real univ=μ0.real (ball P R) := by
      simp only [μ,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    rw [heq]
    have hh := WeightedCalderon.WeakProblem.euclidean_real_ball_mul P hR 1
    have hv : μ0.real (ball P R)≤volume.real (ball P R) :=
      ENNReal.toReal_mono measure_ball_lt_top.ne (Measure.restrict_apply_le _ _)
    exact hv.trans_eq (by
        simpa only [mul_one,mul_comm,V0] using hh)
  have hbound : (N : ℝ)*μ.real {x | L N≤wkpBaseCoordinateCLM U x}^2≤
      B*(R^(m+1))^2 := by
    have hh := hd.trans (mul_le_mul_of_nonneg_left hVol (by positivity : 0≤C*R^(m+1)))
    have hCB : C*V0≤B := by dsimp only [B];linarith
    exact hh.trans (by
      calc C*R^(m+1)*(V0*R^(m+1)) = (C*V0)*(R^(m+1))^2 := by ring
           _ ≤ B*(R^(m+1))^2 := mul_le_mul_of_nonneg_right hCB (sq_nonneg _))
  have hsmall : μ.real {x | L N≤wkpBaseCoordinateCLM U x}≤η*R^(m+1) := by
    by_contra h
    have hlt := lt_of_not_ge h
    have hRn : 0<R^(m+1) := pow_pos hR _
    have hsq := (sq_lt_sq₀ (mul_nonneg hη.le hRn.le) measureReal_nonneg).mpr hlt
    have hNB : B<(N : ℝ)*η^2 := (div_lt_iff₀ (sq_pos_of_pos hη)).mp hN
    have hstrict := mul_lt_mul_of_pos_right hNB (sq_pos_of_pos hRn)
    have hlarge := mul_lt_mul_of_pos_left hsq hNpos
    nlinarith only [hbound,hstrict,hlarge]
  have hs : {x | L N<wkpBaseCoordinateCLM U x}⊆{x | L N≤wkpBaseCoordinateCLM U x} :=
    by
      intro x hx
      change L N<wkpBaseCoordinateCLM U x at hx
      change L N≤wkpBaseCoordinateCLM U x
      exact hx.le
  have hout := (measureReal_mono (μ := μ) hs).trans hsmall
  rw [hmureal _ (measurableSet_lt measurable_const hmeas)] at hout
  exact hout

end WeightedCalderon.CriticalRegularity
