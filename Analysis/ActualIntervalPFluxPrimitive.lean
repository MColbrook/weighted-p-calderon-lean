module
public import Mathlib
/-! P003 / manuscript 213--215: explicit interval resistance, solution and flux.

Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.OneDimensional
open Set MeasureTheory Filter
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def density (p : ℝ) (c : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-c x / (p-1))

def resistance (p : ℝ) (c : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ x in a..b, density p c x

def scalarFlux (p c s : ℝ) : ℝ :=
  Real.exp c * |s|^(p-2) * s

def normalizedFlux (p R A B : ℝ) : ℝ :=
  |(B-A)/R|^(p-2) * ((B-A)/R)

def primitiveSolution (p : ℝ) (c : ℝ → ℝ) (a b A B x : ℝ) : ℝ :=
  A + ((B-A)/resistance p c a b) * ∫ t in a..x, density p c t

theorem density_contDiff (p : ℝ) (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (density p c) :=
  ((hc.neg.div_const (p-1)).exp)

theorem density_pos (p : ℝ) (c : ℝ → ℝ) (x : ℝ) :
    0 < density p c x := Real.exp_pos _

theorem resistance_pos (p : ℝ) (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c)
    (a b : ℝ) (hab : a<b) : 0<resistance p c a b := by
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((density_contDiff p c hc).continuous.intervalIntegrable a b)
    (fun x _ => density_pos p c x) hab

theorem resistance_eq_original_integral (p : ℝ) (c : ℝ → ℝ) (a b : ℝ) :
    resistance p c a b =
      ∫ x in a..b, (Real.exp (c x))^(-1/(p-1)) := by
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [density]
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  congr 1
  ring

theorem primitive_hasDerivAt (p : ℝ) (c : ℝ → ℝ)
    (hc : ContDiff ℝ ∞ c) (a x : ℝ) :
    HasDerivAt (fun y => ∫ t in a..y, density p c t) (density p c x) x := by
  have h := (density_contDiff p c hc).continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable a x) h.stronglyMeasurable.stronglyMeasurableAtFilter
    h.continuousAt

theorem primitive_contDiff (p : ℝ) (c : ℝ → ℝ)
    (hc : ContDiff ℝ ∞ c) (a : ℝ) :
    ContDiff ℝ ∞ (fun y => ∫ t in a..y, density p c t) := by
  have hd := primitive_hasDerivAt p c hc a
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (hd x).differentiableAt, ?_⟩
  have he : deriv (fun y => ∫ t in a..y, density p c t)=density p c :=
    funext (fun x => (hd x).deriv)
  rw [he]
  exact density_contDiff p c hc

theorem primitiveSolution_contDiff (p : ℝ) (c : ℝ → ℝ)
    (hc : ContDiff ℝ ∞ c) (a b A B : ℝ) :
    ContDiff ℝ ∞ (primitiveSolution p c a b A B) :=
  contDiff_const.add (contDiff_const.mul (primitive_contDiff p c hc a))

theorem primitiveSolution_hasDerivAt (p : ℝ) (c : ℝ → ℝ)
    (hc : ContDiff ℝ ∞ c) (a b A B x : ℝ) :
    HasDerivAt (primitiveSolution p c a b A B)
      (((B-A)/resistance p c a b)*density p c x) x :=
  by
    have hd := (hasDerivAt_const x A).add
      ((primitive_hasDerivAt p c hc a x).const_mul ((B-A)/resistance p c a b))
    convert! hd using 1 <;> simp [primitiveSolution]

theorem primitiveSolution_endpoints (p : ℝ) (c : ℝ → ℝ)
    (hc : ContDiff ℝ ∞ c) (a b : ℝ) (hab : a<b) (A B : ℝ) :
    primitiveSolution p c a b A B a=A ∧
    primitiveSolution p c a b A B b=B := by
  have hR := (resistance_pos p c hc a b hab).ne'
  constructor
  · simp [primitiveSolution]
  · change A+((B-A)/resistance p c a b)*resistance p c a b=B
    rw [div_mul_cancel₀ _ hR]
    ring

theorem scalarFlux_density_cancel (p : ℝ) (hp : 1<p) (c s : ℝ) :
    scalarFlux p c (s*Real.exp (-c/(p-1)))=|s|^(p-2)*s := by
  have hd : p-1≠0 := by linarith
  have hb : 0<Real.exp (-c/(p-1)) := Real.exp_pos _
  have hpow : Real.exp c *
      (Real.exp (-c/(p-1)))^(p-2) * Real.exp (-c/(p-1))=1 := by
    have he : (Real.exp (-c/(p-1)))^(p-2)*Real.exp (-c/(p-1)) =
        (Real.exp (-c/(p-1)))^(p-1) := by
      calc
        _ = (Real.exp (-c/(p-1)))^(p-2)*(Real.exp (-c/(p-1)))^1 := by rw [Real.rpow_one]
        _ = (Real.exp (-c/(p-1)))^(p-2+1) := (Real.rpow_add hb _ _).symm
        _ = _ := by congr 1; ring
    rw [mul_assoc,he,Real.rpow_def_of_pos hb,Real.log_exp]
    have hf : (-c/(p-1))*(p-1)=-c := by field_simp
    rw [hf, ← Real.exp_add]
    simp
  dsimp only [scalarFlux]
  rw [abs_mul, abs_of_pos hb, Real.mul_rpow (abs_nonneg s) hb.le]
  calc
    Real.exp c * (|s|^(p-2)*(Real.exp (-c/(p-1)))^(p-2)) *
        (s*Real.exp (-c/(p-1))) =
      (Real.exp c * (Real.exp (-c/(p-1)))^(p-2) *
        Real.exp (-c/(p-1)))*(|s|^(p-2)*s) := by ring
    _ = |s|^(p-2)*s := by rw [hpow,one_mul]

theorem primitiveSolution_constant_flux (p : ℝ) (hp : 1<p) (c : ℝ → ℝ)
    (hc : ContDiff ℝ ∞ c) (a b A B x : ℝ) :
    scalarFlux p (c x) (deriv (primitiveSolution p c a b A B) x)=
      normalizedFlux p (resistance p c a b) A B := by
  rw [(primitiveSolution_hasDerivAt p c hc a b A B x).deriv]
  exact scalarFlux_density_cancel p hp (c x) _

end WeightedCalderon.OneDimensional
end
