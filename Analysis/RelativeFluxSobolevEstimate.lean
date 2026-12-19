module

public import BilinearQuadratic
public import PowerSobolevReaction

/-!
# A uniform relative-flux remainder estimate from the scalar reaction

Every map here is an actual bounded linear or bilinear map, with one
explicit common norm budget. The scalar remainder estimate is an explicit
input, supplied for the actual Sobolev power reaction by
PowerSobolevReaction.lean. Thus the resulting constant is uniform over
coefficient families with that same budget; it cannot conceal h dependence.
The separate pointwise identification with the true flux is still required.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

noncomputable section

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def reactionRemainder (F : H → H) (r : ℝ) (u : H) : H := F u - r • u

theorem reaction_lipschitz_of_remainder_bound
    (F : H → H) (r CL : ℝ)
    (hN : ∀ u v : H, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ‖reactionRemainder F r u - reactionRemainder F r v‖ ≤ CL * ‖u - v‖)
    (u v : H) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖F u - F v‖ ≤ (CL + |r|) * ‖u - v‖ := by
  have he : F u - F v =
      (reactionRemainder F r u - reactionRemainder F r v) + r • (u - v) := by
    unfold reactionRemainder
    module
  rw [he]
  calc
    _ ≤ ‖reactionRemainder F r u - reactionRemainder F r v‖ + ‖r • (u - v)‖ :=
      norm_add_le _ _
    _ ≤ CL * ‖u - v‖ + ‖r • (u - v)‖ := add_le_add (hN u v hu hv) le_rfl
    _ = _ := by rw [norm_smul, Real.norm_eq_abs]; ring

def relativeFluxRemainderModel
    (F : H → H) (r : ℝ) (S : X →L[ℝ] X →L[ℝ] H)
    (Q : X →L[ℝ] H) (G A q : H →L[ℝ] H) (P : X →L[ℝ] H)
    (M : H →L[ℝ] H →L[ℝ] H) (u : X) : H :=
  let T := quadraticIncrement S Q G u
  A (q (reactionRemainder F r T) + M (F T) (P u) + r • q (G (S u u)))

theorem relativeFluxRemainderModel_lipschitz
    (F : H → H) (r CL B : ℝ) (hCL : 0 ≤ CL) (hB : 0 ≤ B)
    (hF0 : F 0 = 0)
    (hN : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → ∀ u v : H, ‖u‖ ≤ τ → ‖v‖ ≤ τ →
      ‖reactionRemainder F r u - reactionRemainder F r v‖ ≤ CL * τ * ‖u - v‖)
    (S : X →L[ℝ] X →L[ℝ] H) (Q : X →L[ℝ] H)
    (G A q : H →L[ℝ] H) (P : X →L[ℝ] H) (M : H →L[ℝ] H →L[ℝ] H)
    (hS : ‖S‖ ≤ B) (hQ : ‖Q‖ ≤ B) (hG : ‖G‖ ≤ B)
    (hA : ‖A‖ ≤ B) (hq : ‖q‖ ≤ B) (hP : ‖P‖ ≤ B) (hM : ‖M‖ ≤ B)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hsmall : (4 * B ^ 2) * ρ ≤ 1)
    (u v : X) (hu : ‖u‖ ≤ ρ) (hv : ‖v‖ ≤ ρ) :
    let K := 4 * B ^ 2
    let C := B * (B * CL * K ^ 2 + 2 * B ^ 2 * (CL + |r|) * K +
      2 * |r| * B ^ 3)
    ‖relativeFluxRemainderModel F r S Q G A q P M u -
      relativeFluxRemainderModel F r S Q G A q P M v‖ ≤ C * ρ * ‖u - v‖ := by
  let K := 4 * B ^ 2
  let LF := CL + |r|
  let Tu := quadraticIncrement S Q G u
  let Tv := quadraticIncrement S Q G v
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hLF : 0 ≤ LF := add_nonneg hCL (abs_nonneg r)
  have hu1 := hu.trans hρ1
  have hv1 := hv.trans hρ1
  have hTu : ‖Tu‖ ≤ K * ρ :=
    (quadraticIncrement_norm_bound S Q G B hB hS hQ hG u hu1).trans
      (mul_le_mul_of_nonneg_left hu hK)
  have hTv : ‖Tv‖ ≤ K * ρ :=
    (quadraticIncrement_norm_bound S Q G B hB hS hQ hG v hv1).trans
      (mul_le_mul_of_nonneg_left hv hK)
  have hTu1 : ‖Tu‖ ≤ 1 := hTu.trans hsmall
  have hTv1 : ‖Tv‖ ≤ 1 := hTv.trans hsmall
  have hTd : ‖Tu - Tv‖ ≤ K * ‖u - v‖ :=
    quadraticIncrement_lipschitz_bound S Q G B hB hS hQ hG u v hu1 hv1
  have hNunit (a b : H) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
      ‖reactionRemainder F r a - reactionRemainder F r b‖ ≤ CL * ‖a - b‖ := by
    simpa only [mul_one] using hN 1 zero_le_one le_rfl a b ha hb
  have hFd : ‖F Tu - F Tv‖ ≤ LF * K * ‖u - v‖ :=
    ((reaction_lipschitz_of_remainder_bound F r CL hNunit Tu Tv hTu1 hTv1).trans
      (mul_le_mul_of_nonneg_left hTd hLF)).trans_eq (by ring)
  have hFv : ‖F Tv‖ ≤ LF * K * ρ := by
    have hh := reaction_lipschitz_of_remainder_bound F r CL hNunit Tv 0 hTv1 (by simp)
    simp only [hF0, sub_zero] at hh
    exact (hh.trans (mul_le_mul_of_nonneg_left hTv hLF)).trans_eq (by ring)
  have hNd : ‖reactionRemainder F r Tu - reactionRemainder F r Tv‖ ≤
      CL * K ^ 2 * ρ * ‖u - v‖ :=
    ((hN (K * ρ) (mul_nonneg hK hρ) hsmall Tu Tv hTu hTv).trans
      (mul_le_mul_of_nonneg_left hTd (mul_nonneg hCL (mul_nonneg hK hρ)))).trans_eq
        (by ring)
  have hqd : ‖q (reactionRemainder F r Tu) - q (reactionRemainder F r Tv)‖ ≤
      B * CL * K ^ 2 * ρ * ‖u - v‖ := by
    rw [← map_sub]
    exact ((q.le_of_opNorm_le hq _).trans
      (mul_le_mul_of_nonneg_left hNd hB)).trans_eq (by ring)
  have hPu : ‖P u‖ ≤ B * ρ :=
    (P.le_of_opNorm_le hP u).trans (mul_le_mul_of_nonneg_left hu hB)
  have hPd : ‖P u - P v‖ ≤ B * ‖u - v‖ := by
    rw [← map_sub]
    exact P.le_of_opNorm_le hP _
  have hprod :
      ‖M (F Tu) (P u) - M (F Tv) (P v)‖ ≤
        2 * B ^ 2 * LF * K * ρ * ‖u - v‖ := by
    have he : M (F Tu) (P u) - M (F Tv) (P v) =
        M (F Tu - F Tv) (P u) + M (F Tv) (P u - P v) := by
      simp only [map_sub, ContinuousLinearMap.sub_apply]
      module
    rw [he]
    calc
      _ ≤ ‖M (F Tu - F Tv) (P u)‖ + ‖M (F Tv) (P u - P v)‖ := norm_add_le _ _
      _ ≤ ‖M‖ * ‖F Tu - F Tv‖ * ‖P u‖ +
          ‖M‖ * ‖F Tv‖ * ‖P u - P v‖ :=
        add_le_add (M.le_opNorm₂ _ _) (M.le_opNorm₂ _ _)
      _ ≤ B * (LF * K * ‖u - v‖) * (B * ρ) +
          B * (LF * K * ρ) * (B * ‖u - v‖) := by gcongr
      _ = _ := by ring
  have hSdiff : ‖S u u - S v v‖ ≤ 2 * B * ρ * ‖u - v‖ := by
    calc
      _ ≤ ‖S‖ * (‖u‖ + ‖v‖) * ‖u - v‖ := norm_bilinear_diagonal_sub S u v
      _ ≤ B * (ρ + ρ) * ‖u - v‖ := by gcongr
      _ = _ := by ring
  have hpoly :
      ‖r • q (G (S u u)) - r • q (G (S v v))‖ ≤
        2 * |r| * B ^ 3 * ρ * ‖u - v‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, ← map_sub, ← map_sub]
    calc
      _ ≤ |r| * (B * ‖G (S u u - S v v)‖) :=
        mul_le_mul_of_nonneg_left (q.le_of_opNorm_le hq _) (abs_nonneg r)
      _ ≤ |r| * (B * (B * ‖S u u - S v v‖)) := by
        gcongr
        exact G.le_of_opNorm_le hG _
      _ ≤ |r| * (B * (B * (2 * B * ρ * ‖u - v‖))) := by gcongr
      _ = _ := by ring
  have he :
      relativeFluxRemainderModel F r S Q G A q P M u -
        relativeFluxRemainderModel F r S Q G A q P M v =
      A ((q (reactionRemainder F r Tu) - q (reactionRemainder F r Tv)) +
        (M (F Tu) (P u) - M (F Tv) (P v)) +
          (r • q (G (S u u)) - r • q (G (S v v)))) := by
    simp only [relativeFluxRemainderModel, Tu, Tv, map_add, map_sub]
    module
  rw [he]
  calc
    _ ≤ B * ‖(q (reactionRemainder F r Tu) - q (reactionRemainder F r Tv)) +
        (M (F Tu) (P u) - M (F Tv) (P v)) +
          (r • q (G (S u u)) - r • q (G (S v v)))‖ :=
      A.le_of_opNorm_le hA _
    _ ≤ B * ((‖q (reactionRemainder F r Tu) - q (reactionRemainder F r Tv)‖ +
        ‖M (F Tu) (P u) - M (F Tv) (P v)‖) +
          ‖r • q (G (S u u)) - r • q (G (S v v))‖) := by
      apply mul_le_mul_of_nonneg_left _ hB
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ B * ((B * CL * K ^ 2 * ρ * ‖u - v‖ +
          2 * B ^ 2 * LF * K * ρ * ‖u - v‖) +
            2 * |r| * B ^ 3 * ρ * ‖u - v‖) := by gcongr
    _ = _ := by dsimp [K, LF]; ring


end

end WeightedCalderon.Nonlinear
