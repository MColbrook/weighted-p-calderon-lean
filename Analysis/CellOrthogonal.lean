module

public import CellRange
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Orthogonal normalization of the periodic cell inverse

The two moments used here are the literal weighted L² pairings with the
two actual Wolff modes. Positivity is proved from Lebesgue measure of an
open subset of the period interval; finite dimensional linear algebra
then constructs the projection onto their span. No invertibility or
orthogonal-projection property is supplied as an assumption.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set MeasureTheory
open scoped ContDiff Topology

noncomputable section

def cellPairing (p : ℝ) (hp : 1 < p) (f g : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..profilePeriod p, cellWeight p hp s * f s * g s

theorem cellPairing_comm (p : ℝ) (hp : 1 < p) (f g : ℝ → ℝ) :
    cellPairing p hp f g = cellPairing p hp g f := by
  unfold cellPairing
  apply intervalIntegral.integral_congr
  intro s _
  ring

theorem cellPairing_add_right (p : ℝ) (hp : 1 < p) (f g h : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    cellPairing p hp f (fun s => g s + h s) =
      cellPairing p hp f g + cellPairing p hp f h := by
  unfold cellPairing
  calc
    _ = ∫ s in (0 : ℝ)..profilePeriod p,
        (cellWeight p hp s * f s * g s) + (cellWeight p hp s * f s * h s) := by
      apply intervalIntegral.integral_congr
      intro s _
      ring
    _ = _ := intervalIntegral.integral_add
      ((((cellWeight_contDiff p hp).continuous.mul hf).mul hg).intervalIntegrable _ _)
      ((((cellWeight_contDiff p hp).continuous.mul hf).mul hh).intervalIntegrable _ _)

theorem cellPairing_smul_right (p : ℝ) (hp : 1 < p) (f g : ℝ → ℝ) (a : ℝ) :
    cellPairing p hp f (fun s => a * g s) = a * cellPairing p hp f g := by
  unfold cellPairing
  calc
    _ = ∫ s in (0 : ℝ)..profilePeriod p, a * (cellWeight p hp s * f s * g s) := by
      apply intervalIntegral.integral_congr
      intro s _
      ring
    _ = _ := intervalIntegral.integral_const_mul a _

theorem cellPairing_mode_right (p : ℝ) (hp : 1 < p) (f : ℝ → ℝ)
    (hf : Continuous f) (a b : ℝ) :
    cellPairing p hp f (fun s => a * wave p hp s + b * waveSlope p hp s) =
      a * cellPairing p hp f (wave p hp) + b * cellPairing p hp f (waveSlope p hp) := by
  rw [cellPairing_add_right p hp f (fun s => a * wave p hp s)
    (fun s => b * waveSlope p hp s) hf
    (continuous_const.mul (wave_contDiff p hp).continuous)
    (continuous_const.mul (waveSlope_contDiff p hp).continuous)]
  rw [cellPairing_smul_right, cellPairing_smul_right]

/-- Positive weighted squared norm whenever a continuous function is nonzero
at an interior point of the period interval. -/
theorem cellPairing_self_pos (p : ℝ) (hp : 1 < p) (f : ℝ → ℝ)
    (hf : Continuous f) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (profilePeriod p))
    (hfx : f x ≠ 0) : 0 < cellPairing p hp f f := by
  let g : ℝ → ℝ := fun s => cellWeight p hp s * f s * f s
  have hg : Continuous g := ((cellWeight_contDiff p hp).continuous.mul hf).mul hf
  have hgn (s : ℝ) : 0 ≤ g s := by
    dsimp [g]
    nlinarith [cellWeight_pos p hp s, sq_nonneg (f s)]
  have hgx : g x ≠ 0 := mul_ne_zero (mul_ne_zero (cellWeight_pos p hp x).ne' hfx) hfx
  have hmeasure : 0 < volume (Function.support g ∩ Ioc (0 : ℝ) (profilePeriod p)) := by
    have hsmall : 0 < volume (Function.support g ∩ Ioo (0 : ℝ) (profilePeriod p)) :=
      (hg.isOpen_support.inter isOpen_Ioo).measure_pos volume ⟨x, hgx, hx⟩
    exact hsmall.trans_le (measure_mono (inter_subset_inter_right _ Ioo_subset_Ioc_self))
  exact (intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall hgn) (hg.intervalIntegrable _ _)).mpr
    ⟨profilePeriod_pos p hp, hmeasure⟩

/-- The two genuine modes are independent on every nonempty open period
interval, as their Wronskian is strictly negative. -/
theorem mode_coefficients_zero_of_zero_on_interval (p : ℝ) (hp : 1 < p) (a b : ℝ)
    (hzero : ∀ s ∈ Ioo (0 : ℝ) (profilePeriod p),
      a * wave p hp s + b * waveSlope p hp s = 0) : a = 0 ∧ b = 0 := by
  let t := profilePeriod p / 2
  have ht : t ∈ Ioo (0 : ℝ) (profilePeriod p) := by
    dsimp [t]
    constructor <;> linarith [profilePeriod_pos p hp]
  have heq : (fun s => a * wave p hp s + b * waveSlope p hp s) =ᶠ[nhds t]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hzero s hs
  have hd := ((wave_hasDerivAt p hp t).const_mul a).add
    (((waveSlope_contDiff p hp).differentiable (by simp) t).hasDerivAt.const_mul b)
  have hd0 : a * waveSlope p hp t + b * deriv (waveSlope p hp) t = 0 := by
    exact hd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq)
  have hval := hzero t ht
  have ha : a * cellWronskian p hp t = 0 := by
    unfold cellWronskian
    linear_combination deriv (waveSlope p hp) t * hval - waveSlope p hp t * hd0
  have hb : b * cellWronskian p hp t = 0 := by
    unfold cellWronskian
    linear_combination wave p hp t * hd0 - waveSlope p hp t * hval
  exact ⟨(mul_eq_zero.mp ha).resolve_right (cellWronskian_neg p hp t).ne,
    (mul_eq_zero.mp hb).resolve_right (cellWronskian_neg p hp t).ne⟩

/-- A mode combination orthogonal to both modes has zero coefficients. -/
theorem mode_coefficients_zero_of_orthogonal (p : ℝ) (hp : 1 < p) (a b : ℝ)
    (ha : cellPairing p hp (wave p hp)
      (fun s => a * wave p hp s + b * waveSlope p hp s) = 0)
    (hb : cellPairing p hp (waveSlope p hp)
      (fun s => a * wave p hp s + b * waveSlope p hp s) = 0) : a = 0 ∧ b = 0 := by
  let f : ℝ → ℝ := fun s => a * wave p hp s + b * waveSlope p hp s
  have hf : Continuous f := (modeCombination_contDiff p hp a b).continuous
  have hnorm : cellPairing p hp f f = 0 := by
    rw [cellPairing_comm p hp f f, cellPairing_mode_right p hp f hf a b]
    rw [cellPairing_comm p hp f (wave p hp), cellPairing_comm p hp f (waveSlope p hp)]
    rw [ha, hb]
    ring
  apply mode_coefficients_zero_of_zero_on_interval p hp a b
  intro s hs
  by_contra hn
  exact (cellPairing_self_pos p hp f hf s hs hn).ne' hnorm

def cellGramMap (p : ℝ) (hp : 1 < p) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun c :=
    (c.1 * cellPairing p hp (wave p hp) (wave p hp) +
      c.2 * cellPairing p hp (wave p hp) (waveSlope p hp),
    c.1 * cellPairing p hp (waveSlope p hp) (wave p hp) +
      c.2 * cellPairing p hp (waveSlope p hp) (waveSlope p hp))
  map_add' a b := by ext <;> dsimp <;> ring
  map_smul' a b := by ext <;> dsimp <;> ring

theorem cellGramMap_apply (p : ℝ) (hp : 1 < p) (c : ℝ × ℝ) :
    cellGramMap p hp c =
      (cellMomentAmplitude p hp (fun s => c.1 * wave p hp s + c.2 * waveSlope p hp s),
       cellMomentPhase p hp (fun s => c.1 * wave p hp s + c.2 * waveSlope p hp s)) := by
  apply Prod.ext
  · exact (cellPairing_mode_right p hp _ (wave_contDiff p hp).continuous c.1 c.2).symm
  · exact (cellPairing_mode_right p hp _ (waveSlope_contDiff p hp).continuous c.1 c.2).symm

theorem cellGramMap_injective (p : ℝ) (hp : 1 < p) :
    Function.Injective (cellGramMap p hp) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  rw [cellGramMap_apply] at hc
  have ha := congrArg Prod.fst hc
  have hb := congrArg Prod.snd hc
  have h := mode_coefficients_zero_of_orthogonal p hp c.1 c.2 ha hb
  exact Prod.ext h.1 h.2

theorem cellGramMap_surjective (p : ℝ) (hp : 1 < p) :
    Function.Surjective (cellGramMap p hp) :=
  LinearMap.injective_iff_surjective.mp (cellGramMap_injective p hp)

theorem cellPairing_sub_right (p : ℝ) (hp : 1 < p) (f g h : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    cellPairing p hp f (fun s => g s - h s) =
      cellPairing p hp f g - cellPairing p hp f h := by
  unfold cellPairing
  calc
    _ = ∫ s in (0 : ℝ)..profilePeriod p,
        (cellWeight p hp s * f s * g s) - (cellWeight p hp s * f s * h s) := by
      apply intervalIntegral.integral_congr
      intro s _
      ring
    _ = _ := intervalIntegral.integral_sub
      ((((cellWeight_contDiff p hp).continuous.mul hf).mul hg).intervalIntegrable _ _)
      ((((cellWeight_contDiff p hp).continuous.mul hf).mul hh).intervalIntegrable _ _)

/-- Linearity is proved for the literal differentiated cell operator. -/
theorem cellOperator_sub (p : ℝ) (hp : 1 < p) (f g : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (s : ℝ) :
    cellOperator p hp (fun t => f t - g t) s =
      cellOperator p hp f s - cellOperator p hp g s := by
  have hfd := hf.differentiable (by simp)
  have hgd := hg.differentiable (by simp)
  have hfd' := (contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp)
  have hgd' := (contDiff_infty_iff_deriv.mp hg).2.differentiable (by simp)
  have hsub := hf.sub hg
  have hd (t : ℝ) : HasDerivAt (fun x => f x - g x) (deriv f t - deriv g t) t :=
    (hfd t).hasDerivAt.sub (hgd t).hasDerivAt
  have hderiv : deriv (fun x => f x - g x) = fun t => deriv f t - deriv g t :=
    funext fun t => (hd t).deriv
  have hdd : deriv (deriv (fun x => f x - g x)) s = deriv (deriv f) s - deriv (deriv g) s := by
    rw [hderiv]
    exact ((hfd' s).hasDerivAt.sub (hgd' s).hasDerivAt).deriv
  rw [cellOperator_expanded p hp _ s (hsub.differentiable (by simp) s)
    ((contDiff_infty_iff_deriv.mp hsub).2.differentiable (by simp) s),
    cellOperator_expanded p hp f s (hfd s) (hfd' s),
    cellOperator_expanded p hp g s (hgd s) (hgd' s), (hd s).deriv, hdd]
  ring

theorem cell_orthogonal_homogeneous_zero (p : ℝ) (hp : 1 < p) (v : ℝ → ℝ)
    (hv : ContDiff ℝ ∞ v) (hLv : ∀ s, cellOperator p hp v s = 0)
    (ha : cellMomentAmplitude p hp v = 0) (hb : cellMomentPhase p hp v = 0) :
    v = 0 := by
  obtain ⟨a, b, hab⟩ := cell_homogeneous_in_span p hp v hv hLv
  have heq : v = fun s => a * wave p hp s + b * waveSlope p hp s := funext hab
  rw [heq] at ha hb
  obtain ⟨ha0, hb0⟩ := mode_coefficients_zero_of_orthogonal p hp a b ha hb
  funext s
  rw [hab s, ha0, hb0]
  simp

/-- The two source moments determine a smooth periodic solution after the
literal weighted orthogonality normalization. -/
theorem exists_normalized_cell_solution (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hFp : Function.Periodic F (profilePeriod p))
    (ha : cellMomentAmplitude p hp F = 0) (hb : cellMomentPhase p hp F = 0) :
    ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ Function.Periodic v (profilePeriod p) ∧
      (∀ s, cellOperator p hp v s = F s) ∧
      cellMomentAmplitude p hp v = 0 ∧ cellMomentPhase p hp v = 0 := by
  let u := cellParticular p hp F
  have hu : ContDiff ℝ ∞ u := cellParticular_contDiff p hp F hF
  have hup : Function.Periodic u (profilePeriod p) := cellParticular_periodic p hp F hF hFp ha hb
  have hLu : ∀ s, cellOperator p hp u s = F s := cellParticular_solves p hp F hF
  obtain ⟨c, hc⟩ := cellGramMap_surjective p hp (cellMomentAmplitude p hp u, cellMomentPhase p hp u)
  rw [cellGramMap_apply] at hc
  let k : ℝ → ℝ := fun s => c.1 * wave p hp s + c.2 * waveSlope p hp s
  have hk : ContDiff ℝ ∞ k := modeCombination_contDiff p hp c.1 c.2
  have hkap : cellMomentAmplitude p hp k = cellMomentAmplitude p hp u := congrArg Prod.fst hc
  have hkbp : cellMomentPhase p hp k = cellMomentPhase p hp u := congrArg Prod.snd hc
  have hkp : Function.Periodic k (profilePeriod p) := by
    intro s
    dsimp [k]
    rw [wave_periodic p hp s, waveSlope_periodic p hp s]
  refine ⟨fun s => u s - k s, hu.sub hk, ?_, ?_, ?_, ?_⟩
  · intro s
    change u (s + profilePeriod p) - k (s + profilePeriod p) = u s - k s
    rw [hup s, hkp s]
  · intro s
    rw [cellOperator_sub p hp u k hu hk s, hLu s, cellOperator_modeCombination]
    exact sub_zero _
  · change cellPairing p hp (wave p hp) (fun s => u s - k s) = 0
    rw [cellPairing_sub_right p hp _ u k (wave_contDiff p hp).continuous hu.continuous hk.continuous]
    change cellMomentAmplitude p hp u - cellMomentAmplitude p hp k = 0
    rw [hkap, sub_self]
  · change cellPairing p hp (waveSlope p hp) (fun s => u s - k s) = 0
    rw [cellPairing_sub_right p hp _ u k (waveSlope_contDiff p hp).continuous hu.continuous hk.continuous]
    change cellMomentPhase p hp u - cellMomentPhase p hp k = 0
    rw [hkbp, sub_self]

/-- Uniqueness applies to the actual functions, not just their L² classes. -/
theorem normalized_cell_solution_unique (p : ℝ) (hp : 1 < p) (F v₁ v₂ : ℝ → ℝ)
    (hv₁ : ContDiff ℝ ∞ v₁) (hv₂ : ContDiff ℝ ∞ v₂)
    (hL₁ : ∀ s, cellOperator p hp v₁ s = F s)
    (hL₂ : ∀ s, cellOperator p hp v₂ s = F s)
    (ha₁ : cellMomentAmplitude p hp v₁ = 0) (ha₂ : cellMomentAmplitude p hp v₂ = 0)
    (hb₁ : cellMomentPhase p hp v₁ = 0) (hb₂ : cellMomentPhase p hp v₂ = 0) : v₁ = v₂ := by
  have hLv (s : ℝ) : cellOperator p hp (fun t => v₁ t - v₂ t) s = 0 := by
    rw [cellOperator_sub p hp v₁ v₂ hv₁ hv₂ s, hL₁ s, hL₂ s, sub_self]
  have ha : cellMomentAmplitude p hp (fun t => v₁ t - v₂ t) = 0 := by
    change cellPairing p hp (wave p hp) (fun t => v₁ t - v₂ t) = 0
    rw [cellPairing_sub_right p hp _ v₁ v₂ (wave_contDiff p hp).continuous hv₁.continuous hv₂.continuous]
    change cellMomentAmplitude p hp v₁ - cellMomentAmplitude p hp v₂ = 0
    rw [ha₁, ha₂, sub_self]
  have hb : cellMomentPhase p hp (fun t => v₁ t - v₂ t) = 0 := by
    change cellPairing p hp (waveSlope p hp) (fun t => v₁ t - v₂ t) = 0
    rw [cellPairing_sub_right p hp _ v₁ v₂ (waveSlope_contDiff p hp).continuous hv₁.continuous hv₂.continuous]
    change cellMomentPhase p hp v₁ - cellMomentPhase p hp v₂ = 0
    rw [hb₁, hb₂, sub_self]
  have hz := cell_orthogonal_homogeneous_zero p hp _ (hv₁.sub hv₂) hLv ha hb
  funext s
  exact sub_eq_zero.mp (congrFun hz s)

theorem existsUnique_normalized_cell_solution (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hFp : Function.Periodic F (profilePeriod p))
    (ha : cellMomentAmplitude p hp F = 0) (hb : cellMomentPhase p hp F = 0) :
    ∃! v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ Function.Periodic v (profilePeriod p) ∧
      (∀ s, cellOperator p hp v s = F s) ∧
      cellMomentAmplitude p hp v = 0 ∧ cellMomentPhase p hp v = 0 := by
  obtain ⟨v, hv, hvp, hLv, hva, hvb⟩ := exists_normalized_cell_solution p hp F hF hFp ha hb
  refine ⟨v, ⟨hv, hvp, hLv, hva, hvb⟩, ?_⟩
  rintro w ⟨hw, _, hLw, hwa, hwb⟩
  exact normalized_cell_solution_unique p hp F w v hw hv hLw hLv hwa hva hwb hvb

end

end WeightedCalderon.Profile
