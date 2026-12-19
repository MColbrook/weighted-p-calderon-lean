module

public import ProfileTransport
public import CellRange

/-!
# Projected amplitude and phase equations

The genuine weighted moments of the two slow amplitude/phase transport
terms are computed from the exact Wolff transport matrices. The resulting
two equations are the real and imaginary parts of the manuscript's
Cauchy--Riemann equation. This file does not assume a local CR solver.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped ContDiff

noncomputable section

def weightedMoment (p : ℝ) (hp : 1 < p) (φ F : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..profilePeriod p, cellWeight p hp s * φ s * F s

theorem weightedMoment_add (p : ℝ) (hp : 1 < p) (φ F G : ℝ → ℝ)
    (hφ : Continuous φ) (hF : Continuous F) (hG : Continuous G) :
    weightedMoment p hp φ (fun s => F s + G s) =
      weightedMoment p hp φ F + weightedMoment p hp φ G := by
  have hμ := (cellWeight_contDiff p hp).continuous
  unfold weightedMoment
  calc
    _ = ∫ s in (0 : ℝ)..profilePeriod p,
        cellWeight p hp s * φ s * F s + cellWeight p hp s * φ s * G s := by
      apply intervalIntegral.integral_congr
      intro s hs
      ring
    _ = _ := intervalIntegral.integral_add
      (((hμ.mul hφ).mul hF).intervalIntegrable _ _)
      (((hμ.mul hφ).mul hG).intervalIntegrable _ _)

theorem weightedMoment_const_mul (p : ℝ) (hp : 1 < p) (φ F : ℝ → ℝ) (c : ℝ) :
    weightedMoment p hp φ (fun s => c * F s) = c * weightedMoment p hp φ F := by
  unfold weightedMoment
  have hf : (fun s => cellWeight p hp s * φ s * (c * F s)) =
      (fun s => c * (cellWeight p hp s * φ s * F s)) := by funext s; ring
  rw [hf, intervalIntegral.integral_const_mul]

theorem weightedMoment_linear_five (p : ℝ) (hp : 1 < p) (φ F₁ F₂ F₃ F₄ F : ℝ → ℝ)
    (c₁ c₂ c₃ c₄ : ℝ) (hφ : Continuous φ)
    (h₁ : Continuous F₁) (h₂ : Continuous F₂) (h₃ : Continuous F₃) (h₄ : Continuous F₄)
    (hF : Continuous F) :
    weightedMoment p hp φ (fun s => c₁ * F₁ s + c₂ * F₂ s + c₃ * F₃ s + c₄ * F₄ s + F s) =
      c₁ * weightedMoment p hp φ F₁ + c₂ * weightedMoment p hp φ F₂ +
      c₃ * weightedMoment p hp φ F₃ + c₄ * weightedMoment p hp φ F₄ + weightedMoment p hp φ F := by
  have hq₁ : Continuous (fun s => c₁ * F₁ s) := continuous_const.mul h₁
  have hq₂ : Continuous (fun s => c₂ * F₂ s) := continuous_const.mul h₂
  have hq₃ : Continuous (fun s => c₃ * F₃ s) := continuous_const.mul h₃
  have hq₄ : Continuous (fun s => c₄ * F₄ s) := continuous_const.mul h₄
  have hq12 : Continuous (fun s => c₁ * F₁ s + c₂ * F₂ s) := by fun_prop
  have hq123 : Continuous (fun s => c₁ * F₁ s + c₂ * F₂ s + c₃ * F₃ s) := by fun_prop
  have hq1234 : Continuous (fun s => c₁ * F₁ s + c₂ * F₂ s + c₃ * F₃ s + c₄ * F₄ s) := by fun_prop
  rw [weightedMoment_add p hp φ (fun s => c₁ * F₁ s + c₂ * F₂ s + c₃ * F₃ s + c₄ * F₄ s)
      F hφ hq1234 hF,
    weightedMoment_add p hp φ (fun s => c₁ * F₁ s + c₂ * F₂ s + c₃ * F₃ s)
      (fun s => c₄ * F₄ s) hφ hq123 hq₄,
    weightedMoment_add p hp φ (fun s => c₁ * F₁ s + c₂ * F₂ s)
      (fun s => c₃ * F₃ s) hφ hq12 hq₃,
    weightedMoment_add p hp φ (fun s => c₁ * F₁ s) (fun s => c₂ * F₂ s) hφ hq₁ hq₂]
  simp only [weightedMoment_const_mul]

theorem projected_first_entry (p : ℝ) (hp : 1 < p) (i j : Fin 2) :
    weightedMoment p hp (profileMode p hp i)
      (transportAction p (cellB11 p hp) (cellB12 p hp) (profileMode p hp j)) =
      !![Real.pi * p, 0; 0, Real.pi * p] i j :=
  congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) (transportMatrixFirst_eq p hp)

theorem projected_second_entry (p : ℝ) (hp : 1 < p) (i j : Fin 2) :
    weightedMoment p hp (profileMode p hp i)
      (transportAction p (cellB12 p hp) (cellB22 p hp) (profileMode p hp j)) =
      !![0, -(Real.pi * p); Real.pi * p, 0] i j :=
  congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) (transportMatrixSecond_eq p hp)

/-- At a fixed slow spatial point, these four real numbers are
`partial1 ell, partial2 ell, partial1 theta, partial2 theta`. -/
def transportResidual (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ)
    (ell₁ ell₂ theta₁ theta₂ : ℝ) (s : ℝ) : ℝ :=
  ell₁ * transportAction p (cellB11 p hp) (cellB12 p hp) (wave p hp) s +
  ell₂ * transportAction p (cellB12 p hp) (cellB22 p hp) (wave p hp) s +
  theta₁ * transportAction p (cellB11 p hp) (cellB12 p hp) (waveSlope p hp) s +
  theta₂ * transportAction p (cellB12 p hp) (cellB22 p hp) (waveSlope p hp) s + F s

theorem transportResidual_first_moment (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ)
    (hF : Continuous F) (ell₁ ell₂ theta₁ theta₂ : ℝ) :
    weightedMoment p hp (wave p hp) (transportResidual p hp F ell₁ ell₂ theta₁ theta₂) =
      Real.pi * p * (ell₁ - theta₂) + weightedMoment p hp (wave p hp) F := by
  have h₁ := (transportAction_contDiff p (cellB11 p hp) (cellB12 p hp) (wave p hp)
    (cellB11_contDiff p hp) (cellB12_contDiff p hp) (wave_contDiff p hp)).continuous
  have h₂ := (transportAction_contDiff p (cellB12 p hp) (cellB22 p hp) (wave p hp)
    (cellB12_contDiff p hp) (cellB22_contDiff p hp) (wave_contDiff p hp)).continuous
  have h₃ := (transportAction_contDiff p (cellB11 p hp) (cellB12 p hp) (waveSlope p hp)
    (cellB11_contDiff p hp) (cellB12_contDiff p hp) (waveSlope_contDiff p hp)).continuous
  have h₄ := (transportAction_contDiff p (cellB12 p hp) (cellB22 p hp) (waveSlope p hp)
    (cellB12_contDiff p hp) (cellB22_contDiff p hp) (waveSlope_contDiff p hp)).continuous
  have he11 := projected_first_entry p hp 0 0
  have he12 := projected_first_entry p hp 0 1
  have he21 := projected_second_entry p hp 0 0
  have he22 := projected_second_entry p hp 0 1
  simp only [profileMode, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.of_apply] at he11 he12 he21 he22
  unfold transportResidual
  rw [weightedMoment_linear_five p hp _ _ _ _ _ _ _ _ _ _
    (wave_contDiff p hp).continuous h₁ h₂ h₃ h₄ hF, he11, he21, he12, he22]
  ring

theorem transportResidual_second_moment (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ)
    (hF : Continuous F) (ell₁ ell₂ theta₁ theta₂ : ℝ) :
    weightedMoment p hp (waveSlope p hp) (transportResidual p hp F ell₁ ell₂ theta₁ theta₂) =
      Real.pi * p * (ell₂ + theta₁) + weightedMoment p hp (waveSlope p hp) F := by
  have h₁ := (transportAction_contDiff p (cellB11 p hp) (cellB12 p hp) (wave p hp)
    (cellB11_contDiff p hp) (cellB12_contDiff p hp) (wave_contDiff p hp)).continuous
  have h₂ := (transportAction_contDiff p (cellB12 p hp) (cellB22 p hp) (wave p hp)
    (cellB12_contDiff p hp) (cellB22_contDiff p hp) (wave_contDiff p hp)).continuous
  have h₃ := (transportAction_contDiff p (cellB11 p hp) (cellB12 p hp) (waveSlope p hp)
    (cellB11_contDiff p hp) (cellB12_contDiff p hp) (waveSlope_contDiff p hp)).continuous
  have h₄ := (transportAction_contDiff p (cellB12 p hp) (cellB22 p hp) (waveSlope p hp)
    (cellB12_contDiff p hp) (cellB22_contDiff p hp) (waveSlope_contDiff p hp)).continuous
  have he11 := projected_first_entry p hp 1 0
  have he12 := projected_first_entry p hp 1 1
  have he21 := projected_second_entry p hp 1 0
  have he22 := projected_second_entry p hp 1 1
  simp only [profileMode, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.of_apply] at he11 he12 he21 he22
  unfold transportResidual
  rw [weightedMoment_linear_five p hp _ _ _ _ _ _ _ _ _ _
    (waveSlope_contDiff p hp).continuous h₁ h₂ h₃ h₄ hF, he11, he21, he12, he22]
  ring

/-- Exact real-coordinate form of the projected CR system in Proposition 3.1.
It computes the two compatibility conditions; local solvability of that
two-dimensional differential equation is a separate theorem. -/
theorem projected_transport_iff_CR (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ)
    (hF : Continuous F) (ell₁ ell₂ theta₁ theta₂ : ℝ) :
    (weightedMoment p hp (wave p hp) (transportResidual p hp F ell₁ ell₂ theta₁ theta₂) = 0 ∧
     weightedMoment p hp (waveSlope p hp) (transportResidual p hp F ell₁ ell₂ theta₁ theta₂) = 0) ↔
    (ell₁ - theta₂ = -weightedMoment p hp (wave p hp) F / (Real.pi * p) ∧
     ell₂ + theta₁ = -weightedMoment p hp (waveSlope p hp) F / (Real.pi * p)) := by
  rw [transportResidual_first_moment p hp F hF, transportResidual_second_moment p hp F hF]
  have hd0 : Real.pi * p ≠ 0 := ne_of_gt (mul_pos Real.pi_pos (lt_trans zero_lt_one hp))
  constructor
  · intro h
    constructor
    · apply (eq_div_iff hd0).2
      nlinarith [h.1]
    · apply (eq_div_iff hd0).2
      nlinarith [h.2]
  · intro h
    have h₁ := (eq_div_iff hd0).1 h.1
    have h₂ := (eq_div_iff hd0).1 h.2
    constructor <;> nlinarith

theorem transportAction_periodic (p : ℝ) (a b v : ℝ → ℝ) (T : ℝ)
    (ha : Function.Periodic a T) (hb : Function.Periodic b T) (hv : Function.Periodic v T) :
    Function.Periodic (transportAction p a b v) T := by
  have hb' := Cell.deriv_periodic_of_periodic b T hb
  have hv' := Cell.deriv_periodic_of_periodic v T hv
  intro s
  unfold transportAction
  rw [ha s, hb s, hv s, hb' s, hv' s]

theorem transportResidual_contDiff (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (ell₁ ell₂ theta₁ theta₂ : ℝ) :
    ContDiff ℝ ∞ (transportResidual p hp F ell₁ ell₂ theta₁ theta₂) := by
  have h₁ := transportAction_contDiff p (cellB11 p hp) (cellB12 p hp) (wave p hp)
    (cellB11_contDiff p hp) (cellB12_contDiff p hp) (wave_contDiff p hp)
  have h₂ := transportAction_contDiff p (cellB12 p hp) (cellB22 p hp) (wave p hp)
    (cellB12_contDiff p hp) (cellB22_contDiff p hp) (wave_contDiff p hp)
  have h₃ := transportAction_contDiff p (cellB11 p hp) (cellB12 p hp) (waveSlope p hp)
    (cellB11_contDiff p hp) (cellB12_contDiff p hp) (waveSlope_contDiff p hp)
  have h₄ := transportAction_contDiff p (cellB12 p hp) (cellB22 p hp) (waveSlope p hp)
    (cellB12_contDiff p hp) (cellB22_contDiff p hp) (waveSlope_contDiff p hp)
  unfold transportResidual
  fun_prop

theorem transportResidual_periodic (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ)
    (hF : Function.Periodic F (profilePeriod p)) (ell₁ ell₂ theta₁ theta₂ : ℝ) :
    Function.Periodic (transportResidual p hp F ell₁ ell₂ theta₁ theta₂) (profilePeriod p) := by
  have h₁ := transportAction_periodic p (cellB11 p hp) (cellB12 p hp) (wave p hp) _
    (cellB11_periodic p hp) (cellB12_periodic p hp) (wave_periodic p hp)
  have h₂ := transportAction_periodic p (cellB12 p hp) (cellB22 p hp) (wave p hp) _
    (cellB12_periodic p hp) (cellB22_periodic p hp) (wave_periodic p hp)
  have h₃ := transportAction_periodic p (cellB11 p hp) (cellB12 p hp) (waveSlope p hp) _
    (cellB11_periodic p hp) (cellB12_periodic p hp) (waveSlope_periodic p hp)
  have h₄ := transportAction_periodic p (cellB12 p hp) (cellB22 p hp) (waveSlope p hp) _
    (cellB12_periodic p hp) (cellB22_periodic p hp) (waveSlope_periodic p hp)
  intro s
  unfold transportResidual
  rw [h₁ s, h₂ s, h₃ s, h₄ s, hF s]

theorem weightedMoment_neg (p : ℝ) (hp : 1 < p) (φ F : ℝ → ℝ) :
    weightedMoment p hp φ (fun s => -F s) = -weightedMoment p hp φ F := by
  simpa only [neg_one_mul] using weightedMoment_const_mul p hp φ F (-1)

/-- Actual smooth periodic cell solvability is equivalent to the two projected
CR conditions at a fixed slow spatial point. The smooth cell solution is
constructed by the checked periodic inverse in `CellRange`.
Smooth dependence on additional slow variables is not asserted here. -/
theorem smooth_cell_transport_iff_CR (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hFp : Function.Periodic F (profilePeriod p))
    (ell₁ ell₂ theta₁ theta₂ : ℝ) :
    (∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ Function.Periodic v (profilePeriod p) ∧
      ∀ s, cellOperator p hp v s + transportResidual p hp F ell₁ ell₂ theta₁ theta₂ s = 0) ↔
    (ell₁ - theta₂ = -weightedMoment p hp (wave p hp) F / (Real.pi * p) ∧
     ell₂ + theta₁ = -weightedMoment p hp (waveSlope p hp) F / (Real.pi * p)) := by
  rw [← projected_transport_iff_CR p hp F hF.continuous]
  let R : ℝ → ℝ := transportResidual p hp F ell₁ ell₂ theta₁ theta₂
  have hR := transportResidual_contDiff p hp F hF ell₁ ell₂ theta₁ theta₂
  have hRp := transportResidual_periodic p hp F hFp ell₁ ell₂ theta₁ theta₂
  have hRn : ContDiff ℝ ∞ (fun s => -R s) := hR.neg
  have hRnp : Function.Periodic (fun s => -R s) (profilePeriod p) := by
    intro s
    dsimp only [R]
    rw [hRp s]
  have hma : cellMomentAmplitude p hp (fun s => -R s) = -weightedMoment p hp (wave p hp) R := by
    exact weightedMoment_neg p hp (wave p hp) R
  have hmp : cellMomentPhase p hp (fun s => -R s) = -weightedMoment p hp (waveSlope p hp) R := by
    exact weightedMoment_neg p hp (waveSlope p hp) R
  constructor
  · rintro ⟨v, hv, hvp, hLv⟩
    have hL : ∀ s, cellOperator p hp v s = -R s := by intro s; have h := hLv s; dsimp [R]; linarith
    have hm := cell_moments_of_range p hp (fun s => -R s) v hRn hv hvp hL
    rw [hma, hmp] at hm
    exact ⟨neg_eq_zero.mp hm.1, neg_eq_zero.mp hm.2⟩
  · intro hm
    have hm₁ : cellMomentAmplitude p hp (fun s => -R s) = 0 := by rw [hma, hm.1, neg_zero]
    have hm₂ : cellMomentPhase p hp (fun s => -R s) = 0 := by rw [hmp, hm.2, neg_zero]
    obtain ⟨v, hv, hvp, hLv⟩ := cell_range_of_moments p hp (fun s => -R s) hRn hRnp hm₁ hm₂
    refine ⟨v, hv, hvp, ?_⟩
    intro s
    have h := hLv s
    change cellOperator p hp v s + R s = 0
    linarith

end

end WeightedCalderon.Profile
