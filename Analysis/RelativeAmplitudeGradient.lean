module

public import RelativeAmplitudeFamily
public import InverseSlowComposition

/-!
# Actual transformed gradient and uniform noncriticality

The gradient is Mathlib's gradient. Its leading vector is the source
(cos(kappa*s), -kappa*sin(kappa*s), 0,...,0). The genuine periodic
remainder and compact tube argument prove uniform nonvanishing.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open scoped ContDiff InnerProductSpace

noncomputable section

variable {ι : Type} [Fintype ι]

def relativeGradient (a : ι) (h : ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  f x • EuclideanSpace.basisFun ι ℝ a + h • gradient f x

def relativeLeadingGradient (n : ℕ) (p s : ℝ) : EuclideanSpace ℝ (Fin (n + 2)) :=
  Real.cos (kappa p * s) • EuclideanSpace.basisFun (Fin (n + 2)) ℝ 0 +
    (-kappa p * Real.sin (kappa p * s)) • EuclideanSpace.basisFun (Fin (n + 2)) ℝ 1

def amplitudeGradientRemainderFamily (n : ℕ)
    (H : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → ℝ)
    (z : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ) : EuclideanSpace ℝ (Fin (n + 2)) := by
  classical
  exact WithLp.toLp 2 (fun i => (if i = 0 then H z else 0) + scaledPhaseOperator 1 (fun _ => 0) H i z)

def relativeGradientFamily (n : ℕ) (p : ℝ)
    (H : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → ℝ)
    (z : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ) : EuclideanSpace ℝ (Fin (n + 2)) :=
  relativeLeadingGradient n p z.1.2 + z.2 • amplitudeGradientRemainderFamily n H z

theorem amplitudeGradientRemainderFamily_contDiff (n : ℕ)
    (H : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (amplitudeGradientRemainderFamily n H) := by
  classical
  refine (contDiff_piLp 2).2 fun i => ?_
  have hOp := scaledPhaseOperator_contDiff 1 (fun _ => 0) H contDiff_const hH i
  by_cases hi : i = 0
  · simpa only [amplitudeGradientRemainderFamily, hi, ite_true] using! hH.add hOp
  · simpa only [amplitudeGradientRemainderFamily, hi, ite_false, zero_add] using! hOp

theorem relativeGradientFamily_contDiff (n : ℕ) (p : ℝ)
    (H : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (relativeGradientFamily n p H) := by
  have he0 : ContDiff ℝ ∞ (fun _ : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ =>
      EuclideanSpace.basisFun (Fin (n + 2)) ℝ 0) := contDiff_const
  have he1 : ContDiff ℝ ∞ (fun _ : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ =>
      EuclideanSpace.basisFun (Fin (n + 2)) ℝ 1) := contDiff_const
  have hcos : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ =>
      Real.cos (kappa p * z.1.2)) := (contDiff_const.mul contDiff_fst.snd).cos
  have hsin : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ =>
      -kappa p * Real.sin (kappa p * z.1.2)) := contDiff_const.mul (contDiff_const.mul contDiff_fst.snd).sin
  have hlead : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ =>
      relativeLeadingGradient n p z.1.2) := by
    simpa only [relativeLeadingGradient, Pi.smul_def, Pi.add_def] using! (hcos.smul he0).add (hsin.smul he1)
  simpa only [relativeGradientFamily, Pi.smul_def, Pi.add_def] using!
    hlead.add (contDiff_snd.smul (amplitudeGradientRemainderFamily_contDiff n H hH))

theorem relativeGradientFamily_periodic (n : ℕ) (p : ℝ) (hp : 1 < p)
    (H : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → ℝ)
    (hH : ContDiff ℝ ∞ H) (hHp : IsFastPeriodicFamily (flattenFastPeriod p) H) :
    IsFastPeriodicFamily (flattenFastPeriod p) (relativeGradientFamily n p H) := by
  classical
  intro h y s
  have harg : kappa p * (s + flattenFastPeriod p) = kappa p * s + 2 * Real.pi := by
    unfold flattenFastPeriod
    field_simp [(kappa_pos p hp).ne']
    <;> ring
  have hlead : relativeLeadingGradient n p (s + flattenFastPeriod p) = relativeLeadingGradient n p s := by
    unfold relativeLeadingGradient
    rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hrem : amplitudeGradientRemainderFamily n H ((y, s + flattenFastPeriod p), h) =
      amplitudeGradientRemainderFamily n H ((y, s), h) := by
    ext i
    have hHi : H ((y, s + flattenFastPeriod p), h) = H ((y, s), h) := by convert! hHp h y s using 1
    have hOi := scaledPhaseOperator_periodic 1 (fun _ => 0) H hH (flattenFastPeriod p) hHp i h y s
    change scaledPhaseOperator 1 (fun _ => 0) H i ((y, s + flattenFastPeriod p), h) =
      scaledPhaseOperator 1 (fun _ => 0) H i ((y, s), h) at hOi
    simp only [amplitudeGradientRemainderFamily]
    rw [hHi, hOi]
  change relativeLeadingGradient n p (s + flattenFastPeriod p) +
      h • amplitudeGradientRemainderFamily n H ((y, s + flattenFastPeriod p), h) = _
  rw [hlead, hrem]
  rfl

theorem scaled_cosine_coordinateDerivative (n : ℕ) (p h : ℝ) (hh : h ≠ 0)
    (i : Fin (n + 2)) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    h * coordinateDerivative i (fun y : EuclideanSpace ℝ (Fin (n + 2)) => Real.cos (kappa p * (y 1 / h))) x =
      if i = 1 then -kappa p * Real.sin (kappa p * (x 1 / h)) else 0 := by
  classical
  have hd := ((waveCoordinate_div_hasFDerivAt (1 : Fin (n + 2)) h x).const_mul (kappa p)).cos
  simp only [waveCoordinate_apply] at hd
  unfold coordinateDerivative
  rw [hd.fderiv]
  by_cases hi : i = 1 <;>
    simp [ContinuousLinearMap.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, hi, eq_comm]
    <;> field_simp [hh] <;> ring

theorem relativeGradient_eq_family_of_eventuallyEq (n : ℕ) (p h : ℝ) (hh : h ≠ 0)
    (H : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → ℝ) (hH : ContDiff ℝ ∞ H)
    (f : EuclideanSpace ℝ (Fin (n + 2)) → ℝ) (y : EuclideanSpace ℝ (Fin (n + 2)))
    (heq : f =ᶠ[nhds y] fun x => Real.cos (kappa p * (x 1 / h)) + h * phaseFamilyPullback 1 (fun _ => 0) H h x) :
    relativeGradient 0 h f y = relativeGradientFamily n p H ((y, y 1 / h), h) := by
  classical
  let base : EuclideanSpace ℝ (Fin (n + 2)) → ℝ := fun x => Real.cos (kappa p * (x 1 / h))
  have hbase : ContDiff ℝ ∞ base := by unfold base; fun_prop
  have hvalue := heq.eq_of_nhds
  ext i
  have hD := scaled_derivative_of_local_base_plus_remainder 1 base hbase H hH f h hh y [i] heq
  simp only [List.length_cons, List.length_nil, pow_one, iteratedCoordinateDerivative, iteratedPhaseOperator] at hD
  dsimp only [base] at hD
  simp only [Nat.zero_add, pow_one] at hD
  rw [scaled_cosine_coordinateDerivative n p h hh i y] at hD
  simp only [relativeGradient, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    gradient_apply_eq_coordinateDerivative, relativeGradientFamily, relativeLeadingGradient,
    amplitudeGradientRemainderFamily, EuclideanSpace.basisFun_apply]
  rw [hvalue, hD]
  by_cases hi0 : i = 0 <;> by_cases hi1 : i = 1 <;>
    simp [phaseFamilyPullback, approximationPhase, amplitudeFamilyAt, waveCoordinate_apply, hi0, hi1]
    <;> ring

theorem relativeLeadingGradient_norm_lower (n : ℕ) (p : ℝ) (hp : 1 < p) (s : ℝ) :
    min 1 (kappa p) ≤ ‖relativeLeadingGradient n p s‖ := by
  classical
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by
    intro he
    have hv := congrArg Fin.val he
    norm_num [Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < n + 2)] at hv
  have hinner : ⟪relativeLeadingGradient n p s, relativeLeadingGradient n p s⟫_ℝ =
      Real.cos (kappa p * s) ^ 2 + kappa p ^ 2 * Real.sin (kappa p * s) ^ 2 := by
    simp only [relativeLeadingGradient, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
    simp [EuclideanSpace.inner_basisFun_real, EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_apply, h01, Ne.symm h01]
    <;> ring
  have hsq : ‖relativeLeadingGradient n p s‖ ^ 2 =
      Real.cos (kappa p * s) ^ 2 + kappa p ^ 2 * Real.sin (kappa p * s) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hinner]
  let m := min 1 (kappa p)
  have hm : 0 < m := lt_min zero_lt_one (kappa_pos p hp)
  have hm1 : m ^ 2 ≤ 1 := by nlinarith [min_le_left (1 : ℝ) (kappa p)]
  have hmk : m ^ 2 ≤ kappa p ^ 2 := by nlinarith [min_le_right (1 : ℝ) (kappa p), kappa_pos p hp]
  have hcos := mul_nonneg (sub_nonneg.mpr hm1) (sq_nonneg (Real.cos (kappa p * s)))
  have hsin := mul_nonneg (sub_nonneg.mpr hmk) (sq_nonneg (Real.sin (kappa p * s)))
  have htrig := Real.sin_sq_add_cos_sq (kappa p * s)
  change m ≤ _
  nlinarith [norm_nonneg (relativeLeadingGradient n p s)]

theorem actualRelativeAmplitude_uniform_noncritical (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin (n + 2)))) (hK : IsCompact K) :
    ∃ ε c : ℝ, 0 < ε ∧ ε < C.radius ∧ 0 < c ∧
      ∀ h : ℝ, ∀ hh : 0 < h, h < ε → ∀ hsmall : |h| < C.radius, ∀ y ∈ K,
        c < ‖relativeGradient 0 h (actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hsmall) y‖ := by
  let δ : ℝ := min 1 (C.radius / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos C.radius_pos)
  have hδR : δ < C.radius := (min_le_right _ _).trans_lt (half_lt_self C.radius_pos)
  obtain ⟨H, V, hH, hHp, hV, hKV, hVU, hEq⟩ :=
    exists_actualRelativeAmplitude_remainder n p hp ell theta C v hv hvp M δ hδR K hK
  let c : ℝ := min 1 (kappa p) / 4
  have hc : 0 < c := div_pos (lt_min zero_lt_one (kappa_pos p hp)) (by norm_num)
  obtain ⟨ε, hε, hnonzero⟩ := PeriodicBounds.exists_uniform_nonvanishing K hK
    (flattenFastPeriod p) (flattenFastPeriod_pos p hp) (relativeGradientFamily n p H)
    (relativeGradientFamily_contDiff n p H hH).continuous
    (fun h y hy => relativeGradientFamily_periodic n p hp H hH hHp h y) c hc (by
      intro y hy s
      simpa only [relativeGradientFamily, zero_smul, add_zero] using
        (show 2 * c ≤ ‖relativeLeadingGradient n p s‖ by
          have hb := relativeLeadingGradient_norm_lower n p hp s
          have hm : 0 < min 1 (kappa p) := lt_min zero_lt_one (kappa_pos p hp)
          dsimp only [c]
          nlinarith))
  refine ⟨min δ ε, c, lt_min hδ hε, (min_le_left _ _).trans_lt hδR, hc, fun h hh hs hsmall y hy => ?_⟩
  have hhδ : |h| ≤ δ := by rw [abs_of_pos hh]; exact (lt_of_lt_of_le hs (min_le_left _ _)).le
  have hyV : (y, h) ∈ V := hKV ⟨hy, abs_le.mp hhδ⟩
  rw [relativeGradient_eq_family_of_eventuallyEq n p h hh.ne' H hH _ y (hEq h hh.ne' hsmall y hyV)]
  exact hnonzero y hy (y 1 / h) h (by rw [abs_of_pos hh]; exact lt_of_lt_of_le hs (min_le_right _ _))

end

end WeightedCalderon.Profile
