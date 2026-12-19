module

public import OpenDerivativeBounds

/-!
# Uniform all-order bounds for the actual slow inverse

The inverse correction is jointly smooth on a proved parameter strip.
Compact tubes bound every actual slow partial; its exact h factor then
gives the O(h) scaled inverse estimates for every positive finite order.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set
open scoped ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

theorem iteratedCoordinateDerivative_add_const_mul (is : List ι)
    (f g : EuclideanSpace ℝ ι → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (c : ℝ) :
    iteratedCoordinateDerivative is (fun x => f x + c * g x) =
      fun x => iteratedCoordinateDerivative is f x + c * iteratedCoordinateDerivative is g x := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change coordinateDerivative i (iteratedCoordinateDerivative is (fun x => f x + c * g x)) = _
    rw [ih]
    funext x
    have hfi := (iteratedCoordinateDerivative_contDiff is f hf).differentiable (by simp) x
    have hgi := (iteratedCoordinateDerivative_contDiff is g hg).differentiable (by simp) x
    unfold coordinateDerivative
    have hd := hfi.hasFDerivAt.add (hgi.hasFDerivAt.const_mul c)
    change HasFDerivAt (fun y => iteratedCoordinateDerivative is f y + c * iteratedCoordinateDerivative is g y) _ x at hd
    rw [hd.fderiv]
    simp [iteratedCoordinateDerivative, coordinateDerivative]

theorem iteratedCoordinateDerivative_coordinate_constant (i : ι) (is : List ι) (his : is ≠ []) :
    ∃ c : ℝ, |c| ≤ 1 ∧ iteratedCoordinateDerivative is (fun x : EuclideanSpace ℝ ι => x i) = fun _ => c := by
  classical
  induction is with
  | nil => exact False.elim (his rfl)
  | cons j is ih =>
    cases is with
    | nil =>
      refine ⟨if j = i then 1 else 0, ?_, ?_⟩
      · split <;> norm_num
      · funext x
        change coordinateDerivative j (fun y : EuclideanSpace ℝ ι => y i) x = _
        have hd : HasFDerivAt (fun y : EuclideanSpace ℝ ι => y i) (waveCoordinate i) x := by
          convert! (waveCoordinate i).hasFDerivAt using 1
          funext y
          simp
        rw [coordinateDerivative, hd.fderiv]
        simp [EuclideanSpace.basisFun_apply, eq_comm]
    | cons k ks =>
      obtain ⟨c, hc, hfun⟩ := ih (by simp)
      refine ⟨0, by norm_num, ?_⟩
      change coordinateDerivative j (iteratedCoordinateDerivative (k :: ks) (fun x : EuclideanSpace ℝ ι => x i)) = _
      rw [hfun]
      funext x
      simp [coordinateDerivative]

namespace SlowCoordinateControl

variable {a b : ι} {ell theta : EuclideanSpace ℝ ι × ℝ → ℝ}

theorem inverseCorrection_component_contDiffOn (C : SlowCoordinateControl a b ell theta) (i : ι) :
    ContDiffOn ℝ ∞ (fun z => C.inverseCorrectionFamily z i) C.parameterStrip := by
  intro z hz
  have hQ := C.inverseCorrectionFamily_contDiffAt z.1 z.2 hz
  convert! ((waveCoordinate i).contDiff.contDiffAt.comp z hQ).contDiffWithinAt using 1 <;> simp [Function.comp_def]

theorem inverseCorrection_component_slow_bound (C : SlowCoordinateControl a b ell theta)
    (δ : ℝ) (hδ : δ < C.radius) (K : Set (EuclideanSpace ℝ ι)) (hK : IsCompact K)
    (i : ι) (is : List ι) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ h : ℝ, |h| ≤ δ →
      |iteratedCoordinateDerivative is (fun y => C.inverseCorrectionFamily (y, h) i) x| ≤ B := by
  obtain ⟨B, hB, hbound⟩ := iteratedSlowPartial_uniform_compact_bound C.radius δ hδ K hK
    (fun z => C.inverseCorrectionFamily z i) (C.inverseCorrection_component_contDiffOn i) is
  refine ⟨B, hB, fun x hx h hh => ?_⟩
  have hhR : |h| < C.radius := lt_of_le_of_lt hh hδ
  rw [← iteratedSlowPartial_eq_iteratedCoordinateDerivative C.radius h hhR _
    (C.inverseCorrection_component_contDiffOn i) is x]
  exact hbound x hx h hh

theorem inverseFamily_scaled_derivative_bound (C : SlowCoordinateControl a b ell theta)
    (δ : ℝ) (hδ : δ < C.radius) (K : Set (EuclideanSpace ℝ ι)) (hK : IsCompact K)
    (i : ι) (is : List ι) (his : is ≠ []) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → |h| ≤ δ → ∀ x ∈ K,
      |h ^ is.length * iteratedCoordinateDerivative is (fun y => C.inverseFamily (y, h) i) x| ≤ B * h := by
  obtain ⟨B, hB, hbound⟩ := C.inverseCorrection_component_slow_bound δ hδ K hK i is
  obtain ⟨c, hc, hcoordinate⟩ := iteratedCoordinateDerivative_coordinate_constant i is his
  refine ⟨1 + B, by linarith, fun h hh hh1 hhδ x hx => ?_⟩
  have hhR : |h| < C.radius := lt_of_le_of_lt hhδ hδ
  have hQi : ContDiff ℝ ∞ (fun y => C.inverseCorrectionFamily (y, h) i) :=
    contDiff_slice_of_strip C.radius h hhR _ (C.inverseCorrection_component_contDiffOn i)
  have hcoord : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ ι => y i) := by
    convert! (waveCoordinate i).contDiff using 1
    funext y
    simp
  have hfun : (fun y => C.inverseFamily (y, h) i) =
      fun y => y i + h * C.inverseCorrectionFamily (y, h) i := by
    funext y
    rw [C.inverseFamily_eq_id_add y h hhR]
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hderiv : iteratedCoordinateDerivative is (fun y => C.inverseFamily (y, h) i) x =
      c + h * iteratedCoordinateDerivative is (fun y => C.inverseCorrectionFamily (y, h) i) x := by
    rw [hfun, iteratedCoordinateDerivative_add_const_mul is _ _ hcoord hQi h, hcoordinate]
  have hQbound := hbound x hx h hhδ
  have hvalue : |iteratedCoordinateDerivative is (fun y => C.inverseFamily (y, h) i) x| ≤ 1 + B := by
    rw [hderiv]
    calc
      _ ≤ |c| + |h * iteratedCoordinateDerivative is (fun y => C.inverseCorrectionFamily (y, h) i) x| := abs_add_le _ _
      _ = |c| + h * |iteratedCoordinateDerivative is (fun y => C.inverseCorrectionFamily (y, h) i) x| := by
        rw [abs_mul, abs_of_pos hh]
      _ ≤ 1 + h * B := add_le_add hc (mul_le_mul_of_nonneg_left hQbound hh.le)
      _ ≤ 1 + B := by nlinarith
  have hlen : 1 ≤ is.length := by
    cases is with
    | nil => exact False.elim (his rfl)
    | cons j js => simp
  have hpow : h ^ is.length ≤ h := by
    have hlenEq : is.length = (is.length - 1) + 1 := by omega
    rw [hlenEq, pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hh.le hh1) hh.le).trans_eq (one_mul h)
  calc
    _ = h ^ is.length * |iteratedCoordinateDerivative is (fun y => C.inverseFamily (y, h) i) x| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hh.le _)]
    _ ≤ h * (1 + B) := mul_le_mul hpow hvalue (abs_nonneg _) hh.le
    _ = _ := mul_comm _ _

theorem inverseFamily_uniform_scaled_derivatives (C : SlowCoordinateControl a b ell theta)
    (K : Set (EuclideanSpace ℝ ι)) (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ δ < C.radius ∧ ∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ h : ℝ, 0 < h → h ≤ δ → ∀ k : ℕ, 1 ≤ k → k ≤ r → ∀ is : Fin k → ι,
        ∀ i : ι, ∀ x ∈ K,
          |h ^ k * iteratedCoordinateDerivative (List.ofFn is) (fun y => C.inverseFamily (y, h) i) x| ≤ B * h := by
  classical
  let δ : ℝ := min 1 (C.radius / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos C.radius_pos)
  have hδR : δ < C.radius := (min_le_right _ _).trans_lt (half_lt_self C.radius_pos)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  refine ⟨δ, hδ, hδR, fun r => ?_⟩
  let W := (Σ k : Fin (r + 1), Fin k.val → ι) × ι
  have hexist (w : W) : ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ x ∈ K,
      1 ≤ w.1.1.val →
      |h ^ w.1.1.val * iteratedCoordinateDerivative (List.ofFn w.1.2) (fun y => C.inverseFamily (y, h) w.2) x| ≤ B * h := by
    by_cases hw : w.1.1.val = 0
    · refine ⟨0, le_rfl, ?_⟩
      intro h hh hhδ x hx hk
      omega
    · have hlist : List.ofFn w.1.2 ≠ [] := by
        intro heq
        have hlen := congrArg List.length heq
        simp only [List.length_ofFn, List.length_nil] at hlen
        exact hw hlen
      obtain ⟨B, hB, hbound⟩ := C.inverseFamily_scaled_derivative_bound δ hδR K hK w.2 (List.ofFn w.1.2) hlist
      refine ⟨B, hB, fun h hh hhδ x hx hk => ?_⟩
      simpa only [List.length_ofFn] using hbound h hh (hhδ.trans hδ1) (by rwa [abs_of_pos hh]) x hx
  choose B hB hbound using hexist
  refine ⟨∑ w, B w, Finset.sum_nonneg (fun w hw => hB w), ?_⟩
  intro h hh hhδ k hk0 hk is i x hx
  let w : W := ⟨⟨⟨k, by omega⟩, is⟩, i⟩
  exact (hbound w h hh hhδ x hx hk0).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun v hv => hB v) (Finset.mem_univ w)) hh.le)

end SlowCoordinateControl

end

end WeightedCalderon.Profile
