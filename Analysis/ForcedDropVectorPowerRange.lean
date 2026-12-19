module
public import StrictForcingDropStoppingIteration
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The literal forcing/drop/power alternative for one actual vector field gives
a boundary power range at every radius. The finite stopping iteration uses the
SAME component functions. The attained power branch may occur at any scale.
The vector norm estimate is derived from its true coordinate squares, and the
real exponents are constructed from the actual contraction factors.
Codex AI; reuses the attributed PDEAtlas/Mathlib
geometric-to-power proof through GeometricVectorPowerRange. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric
open scoped ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

theorem exists_vector_power_range_of_strict_forcing_drop_power_alternative
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {n : ℕ} (k : ℝ) (hk : 0 < k) (hk1 : k < 1)
    (b : ℝ≥0) (hb : 0 < b) (hb1 : b < 1)
    (Cg c : ℝ) (hCg : 0 < Cg) (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ (a : ℝ≥0) (C : ℝ), 0 < a ∧ a < 1 ∧ 0 < C ∧
      ∀ (g : X → EuclideanSpace ℝ (Fin n)) (z : X) (B F R M : ℝ),
      0 < M → M ≤ B → 0 ≤ F → 0 < R → F*R < M →
      (∀ i, ∀ᵐ x ∂μ, x ∈ ball z (4*R) → |g x i| ≤ M) →
      (∀ amp r : ℝ, 0 < amp → amp ≤ B → 0 < r → r ≤ R →
        (∀ i, ∀ᵐ x ∂μ, x ∈ ball z (4*r) → |g x i| ≤ amp) →
        amp ≤ F*r ∨
        (∀ i, ∀ᵐ x ∂μ, x ∈ ball z (r/2) → |g x i| ≤ k*amp) ∨
        ∀ s : ℝ, 0 < s → s ≤ c*r → ∃ d : EuclideanSpace ℝ (Fin n),
          ∀ᵐ x ∂μ.restrict (ball z s), ‖g x-d‖ ≤ Cg*amp*(s/r)^(b : ℝ)) →
      ∀ r : ℝ, 0 < r → r ≤ c*R → ∃ d : EuclideanSpace ℝ (Fin n),
        ∀ᵐ x ∂μ.restrict (ball z r), ‖g x-d‖ ≤ C*M*(r/R)^(a : ℝ) := by
  classical
  obtain ⟨θ,hθ,hθ1,hkθ,hδθ,hStop⟩ := exists_strict_forcing_drop_stopping_iteration k hk hk1
  obtain ⟨a0,ha0,ha01,hθa0⟩ := exists_power_exponent_for_geometric_contraction
    (by norm_num : 0 < (1/8 : ℝ)) (by norm_num : (1/8 : ℝ) < 1) hθ hθ1
  let β : ℝ≥0 := min a0 b
  have hβ : 0 < β := lt_min ha0 hb
  have hβ1 : β < 1 := (min_le_left _ _).trans_lt ha01
  let ρ : ℝ := (1/8 : ℝ)^(β : ℝ)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by exact_mod_cast hβ)
  have hθρ : θ ≤ ρ := hθa0.trans
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (by exact_mod_cast (min_le_left a0 b)))
  have hδbρ : (1/8 : ℝ)^(b : ℝ) ≤ ρ :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (by exact_mod_cast (min_le_right a0 b))
  obtain ⟨a,Cp,ha,ha1,hCp,hPower⟩ := exists_vector_power_range_of_geometric_range
    (X := X) (F := EuclideanSpace ℝ (Fin n))
    (by norm_num : 0 < (1/8 : ℝ)) (by norm_num : (1/8 : ℝ) < 1) hρ hρ1
  let D : ℝ := max (Real.sqrt (n : ℝ)) Cg+1
  have hD : 0 < D := by dsimp only [D]; positivity
  let C : ℝ := Cp*D/c^(a : ℝ)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨a,C,ha,ha1,hC,?_⟩
  intro g z B F R M hM hMB hF hR hFR hInitial hAlternative r hr hrR
  let Good : ℝ → ℝ → Prop := fun amp rr =>
    ∀ s : ℝ,0 < s → s ≤ c*rr → ∃ d : EuclideanSpace ℝ (Fin n),
      ∀ᵐ x ∂μ.restrict (ball z s),‖g x-d‖ ≤ Cg*amp*(s/rr)^(b : ℝ)
  have hStopped := hStop (fun i x => g x i) z Good B F R M hM hMB hF hR hFR
    hInitial hAlternative
  have hDecay : ∀ j : ℕ, ∃ d : EuclideanSpace ℝ (Fin n),
      ∀ᵐ x ∂μ.restrict (ball z ((1/8 : ℝ)^j*(c*R))),
        ‖g x-d‖ ≤ ρ^j*(D*M) := by
    intro j
    rcases hStopped j with hCap | ⟨i,hij,hGood⟩
    · refine ⟨0,?_⟩
      have hEach := ae_all_iff.mpr hCap
      filter_upwards [hEach.filter_mono (ae_mono Measure.restrict_le_self),
        ae_restrict_mem isOpen_ball.measurableSet] with x hx hxBall
      have hSmall : x ∈ ball z (4*((1/8 : ℝ)^j*R)) := by
        apply ball_subset_ball _ hxBall
        have hj : 0 ≤ (1/8 : ℝ)^j*R := by positivity
        nlinarith only [hc1,hc,hj]
      have hcoord (l : Fin n) : ‖g x l‖ ≤ θ^j*M := by
        simpa only [Real.norm_eq_abs] using hx l hSmall
      have hAmp : 0 ≤ θ^j*M := by positivity
      have hs : ‖g x‖^2 ≤ (n : ℝ)*(θ^j*M)^2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        calc
          _ ≤ ∑ _l : Fin n,(θ^j*M)^2 := Finset.sum_le_sum (fun l _ =>
            (sq_le_sq₀ (norm_nonneg _) hAmp).mpr (hcoord l))
          _ = _ := by simp
      have hNorm : ‖g x‖ ≤ Real.sqrt (n : ℝ)*(θ^j*M) := by
        apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
        have hsq : (Real.sqrt (n : ℝ)*(θ^j*M))^2 = (n : ℝ)*(θ^j*M)^2 := by
          rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
        exact hs.trans_eq hsq.symm
      have hθj : θ^j ≤ ρ^j := pow_le_pow_left₀ hθ.le hθρ j
      have hSD : Real.sqrt (n : ℝ) ≤ D := (le_max_left _ _).trans (by dsimp only [D]; linarith)
      rw [sub_zero]
      exact hNorm.trans ((mul_le_mul hSD
        (mul_le_mul_of_nonneg_right hθj hM.le) hAmp (by positivity)).trans_eq (by ring))
    · have hRi : 0 < (1/8 : ℝ)^i*R := by positivity
      have hRj : 0 < (1/8 : ℝ)^j*(c*R) := by positivity
      have hRad : (1/8 : ℝ)^j*(c*R) ≤ c*((1/8 : ℝ)^i*R) := by
        have hp : (1/8 : ℝ)^j ≤ (1/8 : ℝ)^i := by
          calc
            _ = (1/8 : ℝ)^i*(1/8 : ℝ)^(j-i) := by rw [←pow_add]; congr 1; omega
            _ ≤ _ := mul_le_of_le_one_right (pow_nonneg (by norm_num) _)
              (pow_le_one₀ (by norm_num) (by norm_num))
        calc
          _ = (c*R)*(1/8 : ℝ)^j := by ring
          _ ≤ (c*R)*(1/8 : ℝ)^i := mul_le_mul_of_nonneg_left hp (mul_nonneg hc.le hR.le)
          _ = _ := by ring
      obtain ⟨d,hd⟩ := hGood ((1/8 : ℝ)^j*(c*R)) hRj hRad
      refine ⟨d,?_⟩
      have hRatio : ((1/8 : ℝ)^j*(c*R))/((1/8 : ℝ)^i*R) =
          c*(1/8 : ℝ)^(j-i) := by
        have hpj : (1/8 : ℝ)^j = (1/8 : ℝ)^i*(1/8 : ℝ)^(j-i) := by
          rw [←pow_add]; congr 1; omega
        rw [hpj]
        field_simp [hR.ne',ne_of_gt (pow_pos (by norm_num : 0 < (1/8 : ℝ)) i)] <;> ring
      have hFactor : θ^i*(((1/8 : ℝ)^j*(c*R))/((1/8 : ℝ)^i*R))^(b : ℝ) ≤ ρ^j := by
        rw [hRatio,Real.mul_rpow hc.le (pow_nonneg (by norm_num) _),
          ←Real.rpow_natCast_mul (by norm_num : 0 ≤ (1/8 : ℝ)),
          mul_comm (↑(j-i) : ℝ) (b : ℝ),Real.rpow_mul_natCast (by norm_num : 0 ≤ (1/8 : ℝ))]
        have hcb : c^(b : ℝ) ≤ 1 := Real.rpow_le_one hc.le hc1 b.coe_nonneg
        have hi := pow_le_pow_left₀ hθ.le hθρ i
        have hj := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hδbρ (j-i)
        calc
          θ^i*(c^(b : ℝ)*((1/8 : ℝ)^(b : ℝ))^(j-i)) ≤
              ρ^i*(1*ρ^(j-i)) := mul_le_mul hi
                (mul_le_mul hcb hj (by positivity) (by norm_num)) (by positivity) (by positivity)
          _ = ρ^j := by rw [one_mul,←pow_add,Nat.add_sub_of_le hij]
      filter_upwards [hd] with x hx
      have hCD : Cg ≤ D := (le_max_right _ _).trans (by dsimp only [D]; linarith)
      calc
        ‖g x-d‖ ≤ Cg*(θ^i*M)*(((1/8 : ℝ)^j*(c*R))/((1/8 : ℝ)^i*R))^(b : ℝ) := hx
        _ = Cg*M*(θ^i*(((1/8 : ℝ)^j*(c*R))/((1/8 : ℝ)^i*R))^(b : ℝ)) := by ring
        _ ≤ D*M*ρ^j := mul_le_mul
          (mul_le_mul_of_nonneg_right hCD hM.le) hFactor (by positivity) (by positivity)
        _ = ρ^j*(D*M) := by ring
  obtain ⟨d,hd⟩ := hPower g z (c*R) (mul_pos hc hR) (D*M) (mul_pos hD hM) hDecay r hr hrR
  refine ⟨d,?_⟩
  filter_upwards [hd] with x hx
  have hEq : Cp*(r/(c*R))^(a : ℝ)*(D*M) = C*M*(r/R)^(a : ℝ) := by
    have he : r/(c*R) = (r/R)/c := by field_simp <;> ring
    rw [he,Real.div_rpow (div_nonneg hr.le hR.le) hc.le]
    dsimp only [C]
    ring
  exact hx.trans_eq hEq

end WeightedCalderon.CriticalRegularity
