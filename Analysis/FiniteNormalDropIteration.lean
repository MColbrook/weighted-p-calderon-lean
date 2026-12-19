module
public import SourceWideUniversalAbsoluteNormalAlternative

/-! Genuine finite normal-amplitude iteration. A fixed-ratio actual PDE alternative
is instantiated by the source wrapper downstream. This lemma proves the finite
choice, exact shrinking radii and true measured AE iteration; no finite drop or
collar conclusion is a hypothesis. Constants precede all states/amplitudes/radii.
Codex AI; Mathlib's Archimedean powers and AE order
are reused with attribution to the pinned library. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric
set_option autoImplicit false
set_option maxHeartbeats 12000000

theorem exists_finite_normal_drop_constants
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (κ q δ C : ℝ) (hκ : 0<κ) (hκq : κ<q) (hq1 : q<1)
    (hδ : 0<δ) (hδ1 : δ<1) (hC : 0<C) :
    ∃ c κsmall : ℝ,0<c ∧ c≤1 ∧ 0<κsmall ∧
      ∀ (ν : Measure X) (P : X) (f : X → ℝ) (μ R : ℝ),0<μ → 0<R → R≤μ/C →
      (∀ (M r : ℝ),0<M → M≤μ → δ*μ≤M → 0<r → r≤R → r≤M/C →
        (∀ᵐ x ∂ν,x∈ball P (4*r) → |f x|≤M) →
        (∀ᵐ x ∂ν,x∈ball P (r/2) → κ*M≤|f x|) ∨
        (∀ᵐ x ∂ν,x∈ball P (r/2) → |f x|≤q*M)) →
      (∀ᵐ x ∂ν,x∈ball P (4*R) → |f x|≤μ) →
      (∀ᵐ x ∂ν,x∈ball P (c*R) → κsmall*μ≤|f x|) ∨
      (∀ᵐ x ∂ν,x∈ball P (c*R) → |f x|≤δ*μ) := by
  classical
  have hq : 0<q := hκ.trans hκq
  have ex : ∃ j : ℕ,q^j<δ := exists_pow_lt_of_lt_one hδ hq1
  let K := Nat.find ex
  have hK : q^K<δ := Nat.find_spec ex
  have hBefore (j : ℕ) (hj : j<K) : δ≤q^j := le_of_not_gt (Nat.find_min ex hj)
  let t : ℝ := q/8
  have ht : 0<t := div_pos hq (by norm_num)
  have ht1 : t≤1 := by dsimp only [t];linarith only [hq1]
  have htHalf : t≤1/2 := by dsimp only [t];linarith only [hq1]
  have htq : t≤q := by dsimp only [t];linarith only [hq]
  let c : ℝ := t^K
  let κsmall : ℝ := κ*q^K
  have hc : 0<c := pow_pos ht _
  have hc1 : c≤1 := pow_le_one₀ ht.le ht1
  have hκsmall : 0<κsmall := mul_pos hκ (pow_pos hq _)
  refine ⟨c,κsmall,hc,hc1,hκsmall,?_⟩
  intro ν P f μ R hμ hR hRadius hStep hBase
  by_cases hCollar : ∀ᵐ x ∂ν,x∈ball P (c*R) → κsmall*μ≤|f x|
  · exact Or.inl hCollar
  · right
    have hRmul : R*C≤μ := (le_div_iff₀ hC).mp hRadius
    have hPower (j : ℕ) : t^j≤q^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ,pow_succ]
        exact mul_le_mul ih htq ht.le (pow_pos hq _).le
    have hCaps : ∀ j : ℕ,j≤K →
        ∀ᵐ x ∂ν,x∈ball P (4*(t^j*R)) → |f x|≤q^j*μ := by
      intro j
      induction j with
      | zero => intro _;simpa only [pow_zero,one_mul] using hBase
      | succ j ih =>
        intro hj
        have hjK : j<K := by omega
        have hMj : 0<q^j*μ := mul_pos (pow_pos hq _) hμ
        have hMjμ : q^j*μ≤μ := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (pow_le_one₀ hq.le hq1.le) hμ.le
        have hδMj : δ*μ≤q^j*μ := mul_le_mul_of_nonneg_right (hBefore j hjK) hμ.le
        have hrj : 0<t^j*R := mul_pos (pow_pos ht _) hR
        have hrjR : t^j*R≤R := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (pow_le_one₀ ht.le ht1) hR.le
        have hrjM : t^j*R≤(q^j*μ)/C := (le_div_iff₀ hC).mpr (by
          calc
            (t^j*R)*C = t^j*(R*C) := by ring
            _ ≤ q^j*μ := mul_le_mul (hPower j) hRmul (mul_nonneg hR.le hC.le)
              (pow_pos hq _).le)
        have hAlt := hStep (q^j*μ) (t^j*R) hMj hMjμ hδMj hrj hrjR hrjM
          (ih (Nat.le_of_lt hjK))
        rcases hAlt with hPos | hDrop
        · exfalso
          apply hCollar
          have hFinalRadius : c*R≤(t^j*R)/2 := by
            have hp := pow_le_pow_of_le_one ht.le ht1 hj
            have hh := mul_le_mul_of_nonneg_right hp hR.le
            have hh2 := mul_le_mul_of_nonneg_left htHalf
              (mul_nonneg (pow_nonneg ht.le j) hR.le)
            dsimp only [c]
            rw [pow_succ] at hh
            nlinarith only [hh,hh2]
          have hFloor : κsmall*μ≤κ*(q^j*μ) := by
            have hp := pow_le_pow_of_le_one hq.le hq1.le (Nat.le_of_lt hjK)
            have hh := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hp hκ.le) hμ.le
            dsimp only [κsmall]
            nlinarith only [hh]
          filter_upwards [hPos] with x hx he
          exact hFloor.trans (hx (ball_subset_ball hFinalRadius he))
        · have hNextRadius : 4*(t^(j+1)*R)≤(t^j*R)/2 := by
            have hh := mul_le_mul_of_nonneg_left hq1.le
              (mul_nonneg (pow_nonneg ht.le j) hR.le)
            rw [pow_succ]
            dsimp only [t]
            nlinarith only [hh]
          filter_upwards [hDrop] with x hx he
          have hh := hx (ball_subset_ball hNextRadius he)
          exact hh.trans_eq (by rw [pow_succ];ring)
    have hLast := hCaps K le_rfl
    filter_upwards [hLast] with x hx he
    have hIn : x∈ball P (4*(t^K*R)) :=
      ball_subset_ball (by dsimp only [c];nlinarith only [mul_pos hc hR]) he
    exact (hx hIn).trans (mul_le_mul_of_nonneg_right hK.le hμ.le)

end WeightedCalderon.CriticalRegularity
