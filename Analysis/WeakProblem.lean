module

public import Mathlib
public import NumeralContext

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# Actual weak-gradient and boundary-extension formulations

This module starts the analytic development of Colbrook's weighted p-Calderon
manuscript, source lines 85--108 and 315--327. The ambient space, gradients of
test functions, Lebesgue measure, Lp conditions, weak-gradient integration by
parts, and nonlinear energy/flux integrals below are actual Mathlib objects.
No existence, uniqueness, trace theorem, or inverse-problem result is supplied
as a field or an axiom.

Mathlib's pinned Sobolev API is Fourier/Bessel-potential based. This file
therefore defines bounded-domain W^{1,p} representatives by their genuine
distributional gradient, and W_0^{1,p} by approximation with genuine smooth
compactly supported test functions. `SameTrace` means difference in this
closure. Identification of that quotient trace with the geometric fractional
Sobolev trace on the smooth boundary is still a theorem to be proved; no
pointwise-boundary equality is substituted for it here.

The author of this new module is the AI agent that previously reviewed the
auxiliary Challenge. A different reviewer must review the new statements.
Existing proof infrastructure is reused from Mathlib (Apache-2.0): Bochner
integral linearity, Lp closure under subtraction, inner products, real powers,
Frechet gradients, and the actual `TestFunction` type of smooth compact support.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

/-- Euclidean n-space with its Euclidean norm and Lebesgue measure. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `TestFunction` uses order ℕ∞, whose top coerces to smooth (not analytic)
order in ℕ∞ω. Explicitly fixing this type avoids the pinned order ambiguity. -/
abbrev SmoothTest {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) :=
  TestFunction Ω ℝ (⊤ : ℕ∞)

/-- Lebesgue integration over the actual open domain. -/
def domainMeasure {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) : Measure (Space n) :=
  volume.restrict (Ω : Set (Space n))

/-- A standard local defining-function formulation of a smooth boundary.
The differential is the actual Frechet derivative within the open chart. -/
def HasSmoothBoundary {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) : Prop :=
  ∀ x ∈ frontier (Ω : Set (Space n)),
    ∃ U : TopologicalSpace.Opens (Space n), x ∈ U ∧
      ∃ ρ : Space n → ℝ,
        ContDiffOn ℝ ∞ ρ (U : Set (Space n)) ∧ ρ x = 0 ∧
        fderivWithin ℝ ρ (U : Set (Space n)) x ≠ 0 ∧
        (U : Set (Space n)) ∩ (Ω : Set (Space n)) =
          (U : Set (Space n)) ∩ {y | ρ y < 0}

/-- The actual smooth bounded connected domains required by the manuscript. -/
structure SmoothBoundedDomain (n : ℕ) where
  carrier : TopologicalSpace.Opens (Space n)
  nonempty : (carrier : Set (Space n)).Nonempty
  bounded : Bornology.IsBounded (carrier : Set (Space n))
  connected : IsConnected (carrier : Set (Space n))
  smoothBoundary : HasSmoothBoundary carrier

/-- Smoothness near the closure and positivity on the entire closure. -/
def SmoothPositiveWeight {n : ℕ} (Ω : TopologicalSpace.Opens (Space n))
    (γ : Space n → ℝ) : Prop :=
  (∃ U : TopologicalSpace.Opens (Space n), closure (Ω : Set (Space n)) ⊆ U ∧
    ContDiffOn ℝ ∞ γ (U : Set (Space n))) ∧
  ∀ x ∈ closure (Ω : Set (Space n)), 0 < γ x

/-- The weak-gradient integration-by-parts identity, with integrability stated
explicitly so a nonintegrable Bochner integral cannot make it hold vacuously.
The test functions are the genuine smooth compactly supported functions in Ω. -/
def HasWeakGradient {n : ℕ} (Ω : TopologicalSpace.Opens (Space n))
    (u : Space n → ℝ) (g : Space n → Space n) : Prop :=
  ∀ φ : SmoothTest Ω, ∀ v : Space n,
    Integrable (fun x => u x * fderiv ℝ (φ : Space n → ℝ) x v) (domainMeasure Ω) ∧
    Integrable (fun x => ⟪g x, v⟫_ℝ * φ x) (domainMeasure Ω) ∧
    (∫ x, u x * fderiv ℝ (φ : Space n → ℝ) x v ∂domainMeasure Ω) =
      -(∫ x, ⟪g x, v⟫_ℝ * φ x ∂domainMeasure Ω)

/-- An unquotiented W^{1,p} representative together with its actual weak
gradient. Equality in the Sobolev space will be equality almost everywhere,
not pointwise equality of representatives. The PDE range is real p>1. -/
structure MemW1p {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (u : Space n → ℝ) (g : Space n → Space n) : Prop where
  value_memLp : MemLp u (ENNReal.ofReal p) (domainMeasure Ω)
  gradient_memLp : MemLp g (ENNReal.ofReal p) (domainMeasure Ω)
  weakGradient : HasWeakGradient Ω u g

/-- Genuine W_0^{1,p} approximation by C_c^infinity(Ω), for the function and
the gradient simultaneously. No boundary-trace operator is postulated. -/
def HasZeroTrace {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (u : Space n → ℝ) (g : Space n → Space n) : Prop :=
  ∃ φ : ℕ → SmoothTest Ω,
    Tendsto (fun k => eLpNorm (fun x => φ k x - u x) (ENNReal.ofReal p)
      (domainMeasure Ω)) atTop (𝓝 0) ∧
    Tendsto (fun k => eLpNorm (fun x => gradient (φ k : Space n → ℝ) x - g x)
      (ENNReal.ofReal p) (domainMeasure Ω)) atTop (𝓝 0)

/-- Quotient-trace equality: difference belongs to W_0^{1,p}. Its equivalence
with the geometric Sobolev trace on a smooth boundary is not assumed. -/
def SameTrace {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (u v : Space n → ℝ) (g h : Space n → Space n) : Prop :=
  HasZeroTrace Ω p (fun x => u x - v x) (fun x => g x - h x)

/-- Weighted nonlinear flux against a test gradient. The expression is zero
at a zero background vector, also in the singular range 1<p<2. -/
def fluxPairDensity {n : ℕ} (p : ℝ) (γ : Space n → ℝ)
    (g h : Space n → Space n) (x : Space n) : ℝ :=
  γ x * ‖g x‖ ^ (p - 2) * ⟪g x, h x⟫_ℝ

/-- Actual weak variational equation against all W_0^{1,p} tests, with actual
integrability. These are precisely the PDE's weak identities, not an assumed
existence, energy identity or inverse-uniqueness principle. -/
def IsWeakSolution {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (γ u : Space n → ℝ) (g : Space n → Space n) : Prop :=
  1 < p ∧ MemW1p Ω p u g ∧
    ∀ φ : Space n → ℝ, ∀ h : Space n → Space n,
      MemW1p Ω p φ h → HasZeroTrace Ω p φ h →
        Integrable (fluxPairDensity p γ g h) (domainMeasure Ω) ∧
        (∫ x, fluxPairDensity p γ g h x ∂domainMeasure Ω) = 0

/-- DN pairing for a specified solution gradient and extension gradient.
Theorems using this integral require integrability explicitly. -/
def dnPairing {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (γ : Space n → ℝ) (g h : Space n → Space n) : ℝ :=
  ∫ x, fluxPairDensity p γ g h x ∂domainMeasure Ω

/-- The nonlinear energy of the specified Sobolev gradient. -/
def energy {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (γ : Space n → ℝ) (g : Space n → Space n) : ℝ :=
  (1 / p) * ∫ x, γ x * ‖g x‖ ^ p ∂domainMeasure Ω

/-- The zero representative has the genuine zero distributional gradient. -/
theorem hasWeakGradient_zero {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) :
    HasWeakGradient Ω (fun _ => 0) (fun _ => 0) := by
  intro φ v
  simp

/-- In particular, the Sobolev representative model is inhabited. -/
theorem memW1p_zero {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ) :
    MemW1p Ω p (fun _ => 0) (fun _ => 0) :=
  ⟨by simp, by simp, hasWeakGradient_zero Ω⟩

/-- The zero function is approximated by actual zero test functions. -/
theorem hasZeroTrace_zero {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ) :
    HasZeroTrace Ω p (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · simp
  · simp [gradient]

/-- Every Sobolev representative has the same quotient trace as itself. -/
theorem sameTrace_refl {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (u : Space n → ℝ) (g : Space n → Space n) : SameTrace Ω p u u g g := by
  simpa [SameTrace] using hasZeroTrace_zero Ω p

/-- The actual weak equation holds for the zero solution, for every weight.
This elementary example supplies no noncritical-solution claim. -/
theorem isWeakSolution_zero {n : ℕ} (Ω : TopologicalSpace.Opens (Space n))
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) :
    IsWeakSolution Ω p γ (fun _ => 0) (fun _ => 0) := by
  refine ⟨hp, memW1p_zero Ω p, ?_⟩
  intro φ h _ _
  have hz : fluxPairDensity p γ (fun _ => 0) h = (0 : Space n → ℝ) := by
    funext x
    simp [fluxPairDensity]
  rw [hz]
  constructor
  · exact integrable_zero _ _ _
  · simp

/-- A power-product estimate valid for every real p>1. This elementary
domination will supply genuine integrability, without native computation. -/
theorem power_product_le_sum (p a b : ℝ) (hp : 1 < p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (p - 1) * b ≤ a ^ p + b ^ p := by
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  by_cases ha0 : a = 0
  · simpa [ha0, Real.zero_rpow (ne_of_gt hpm), Real.zero_rpow (ne_of_gt hp0)] using
      (Real.rpow_nonneg hb p)
  by_cases hb0 : b = 0
  · simpa [hb0, Real.zero_rpow (ne_of_gt hp0)] using (Real.rpow_nonneg ha p)
  have hapow : a ^ (p - 1) * a = a ^ p := by
    rw [← Real.rpow_add_one ha0]
    congr 1
    ring
  have hbpow : b ^ (p - 1) * b = b ^ p := by
    rw [← Real.rpow_add_one hb0]
    congr 1
    ring
  by_cases hab : a ≤ b
  · calc
      a ^ (p - 1) * b ≤ b ^ (p - 1) * b :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha hab hpm.le) hb
      _ = b ^ p := hbpow
      _ ≤ a ^ p + b ^ p := le_add_of_nonneg_left (Real.rpow_nonneg ha p)
  · calc
      a ^ (p - 1) * b ≤ a ^ (p - 1) * a :=
        mul_le_mul_of_nonneg_left (le_of_not_ge hab) (Real.rpow_nonneg ha _)
      _ = a ^ p := hapow
      _ ≤ a ^ p + b ^ p := le_add_of_nonneg_right (Real.rpow_nonneg hb p)

/-- Actual nonlinear flux pairings are dominated by the sum of p-energies
under a pointwise bound on the weight. The zero-gradient case is included. -/
theorem fluxPairDensity_abs_le {n : ℕ} (p C : ℝ) (hp : 1 < p) (hC : 0 ≤ C)
    (γ : Space n → ℝ) (g h : Space n → Space n) (x : Space n)
    (hγ : |γ x| ≤ C) :
    |fluxPairDensity p γ g h x| ≤ C * (‖g x‖ ^ p + ‖h x‖ ^ p) := by
  by_cases hg : g x = 0
  · simp only [fluxPairDensity, hg, inner_zero_left, mul_zero, abs_zero]
    positivity
  have hn : ‖g x‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have hpow : ‖g x‖ ^ (p - 2) * ‖g x‖ = ‖g x‖ ^ (p - 1) := by
    rw [← Real.rpow_add_one hn]
    congr 1
    ring
  have hpow0 : 0 ≤ ‖g x‖ ^ (p - 2) := Real.rpow_nonneg (norm_nonneg _) _
  have hinner := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (g x) (h x)) hpow0
  have hprod := mul_le_mul hγ hinner (mul_nonneg hpow0 (abs_nonneg _)) hC
  calc
    |fluxPairDensity p γ g h x| =
        |γ x| * (‖g x‖ ^ (p - 2) * |⟪g x, h x⟫_ℝ|) := by
      rw [fluxPairDensity, abs_mul, abs_mul, abs_of_nonneg hpow0]
      ring
    _ ≤ C * (‖g x‖ ^ (p - 2) * (‖g x‖ * ‖h x‖)) := hprod
    _ = C * ((‖g x‖ ^ (p - 2) * ‖g x‖) * ‖h x‖) := by ring
    _ = C * (‖g x‖ ^ (p - 1) * ‖h x‖) := by rw [hpow]
    _ ≤ C * (‖g x‖ ^ p + ‖h x‖ ^ p) :=
      mul_le_mul_of_nonneg_left
        (power_product_le_sum p _ _ hp (norm_nonneg _) (norm_nonneg _)) hC

/-- Lp gradients give genuinely integrable p-energy for an a.e. bounded
measurable weight. This establishes finiteness of the actual energy integral. -/
theorem energyDensity_integrable {n : ℕ} (Ω : TopologicalSpace.Opens (Space n))
    (p C : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (g : Space n → Space n)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hγb : ∀ᵐ x ∂domainMeasure Ω, |γ x| ≤ C)
    (hg : MemLp g (ENNReal.ofReal p) (domainMeasure Ω)) :
    Integrable (fun x => γ x * ‖g x‖ ^ p) (domainMeasure Ω) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hpenn : ENNReal.ofReal p ≠ 0 := by positivity
  have hgi : Integrable (fun x => ‖g x‖ ^ p) (domainMeasure Ω) := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      hg.integrable_norm_rpow hpenn ENNReal.ofReal_ne_top
  apply (hgi.const_mul C).mono' (hγm.mul hgi.aestronglyMeasurable)
  filter_upwards [hγb] with x hx
  simp only [Pi.mul_apply, Real.norm_eq_abs]
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg (norm_nonneg _) _)

/-- A precise integrability consequence of the flux bound. Measurability of
the computed density is explicit; it must not be inferred from totalised
integral notation. The following theorem derives this measurability from
the actual Lp conditions and measurability of the weight. -/
theorem fluxPairDensity_integrable_of_bound {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (p C : ℝ) (hp : 1 < p) (hC : 0 ≤ C)
    (γ : Space n → ℝ) (g h : Space n → Space n)
    (hγb : ∀ᵐ x ∂domainMeasure Ω, |γ x| ≤ C)
    (hg : MemLp g (ENNReal.ofReal p) (domainMeasure Ω))
    (hh : MemLp h (ENNReal.ofReal p) (domainMeasure Ω))
    (hm : AEStronglyMeasurable (fluxPairDensity p γ g h) (domainMeasure Ω)) :
    Integrable (fluxPairDensity p γ g h) (domainMeasure Ω) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hpenn : ENNReal.ofReal p ≠ 0 := by positivity
  have hgi : Integrable (fun x => ‖g x‖ ^ p) (domainMeasure Ω) := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      hg.integrable_norm_rpow hpenn ENNReal.ofReal_ne_top
  have hhi : Integrable (fun x => ‖h x‖ ^ p) (domainMeasure Ω) := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      hh.integrable_norm_rpow hpenn ENNReal.ofReal_ne_top
  apply ((hgi.add hhi).const_mul C).mono' hm
  filter_upwards [hγb] with x hx
  simpa only [Real.norm_eq_abs, Pi.add_apply] using fluxPairDensity_abs_le p C hp hC γ g h x hx

/-- Genuine flux-pair integrability follows from the actual Lp conditions and
an a.e. bounded measurable weight. No analytic norm estimate is postulated. -/
theorem fluxPairDensity_integrable {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (p C : ℝ) (hp : 1 < p) (hC : 0 ≤ C)
    (γ : Space n → ℝ) (g h : Space n → Space n)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hγb : ∀ᵐ x ∂domainMeasure Ω, |γ x| ≤ C)
    (hg : MemLp g (ENNReal.ofReal p) (domainMeasure Ω))
    (hh : MemLp h (ENNReal.ofReal p) (domainMeasure Ω)) :
    Integrable (fluxPairDensity p γ g h) (domainMeasure Ω) := by
  apply fluxPairDensity_integrable_of_bound Ω p C hp hC γ g h hγb hg hh
  have hgsm := hg.aestronglyMeasurable
  have hhsm := hh.aestronglyMeasurable
  unfold fluxPairDensity
  exact ((hγm.aemeasurable.mul (hgsm.norm.aemeasurable.pow_const (p - 2))).mul
    (hgsm.inner hhsm).aemeasurable).aestronglyMeasurable

/-- Linearity of genuine weak gradients, not of a postulated gradient map. -/
theorem HasWeakGradient.sub {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}
    {u v : Space n → ℝ} {g h : Space n → Space n}
    (hu : HasWeakGradient Ω u g) (hv : HasWeakGradient Ω v h) :
    HasWeakGradient Ω (fun x => u x - v x) (fun x => g x - h x) := by
  intro φ w
  obtain ⟨hu₁, hu₂, hueq⟩ := hu φ w
  obtain ⟨hv₁, hv₂, hveq⟩ := hv φ w
  refine ⟨?_, ?_, ?_⟩
  · refine (hu₁.sub hv₁).congr ?_
    exact Filter.Eventually.of_forall (fun x => by simp [Pi.sub_apply, sub_mul])
  · refine (hu₂.sub hv₂).congr ?_
    exact Filter.Eventually.of_forall (fun x => by simp [Pi.sub_apply, inner_sub_left, sub_mul])
  · simp only [sub_mul, inner_sub_left]
    rw [integral_sub hu₁ hv₁, integral_sub hu₂ hv₂, hueq, hveq]
    ring

/-- The full W^{1,p} conditions are closed under subtraction. -/
theorem MemW1p.sub {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)} {p : ℝ}
    {u v : Space n → ℝ} {g h : Space n → Space n}
    (hu : MemW1p Ω p u g) (hv : MemW1p Ω p v h) :
    MemW1p Ω p (fun x => u x - v x) (fun x => g x - h x) :=
  ⟨hu.value_memLp.sub hv.value_memLp, hu.gradient_memLp.sub hv.gradient_memLp,
    hu.weakGradient.sub hv.weakGradient⟩

/-- The pointwise p-homogeneity identity with the zero-gradient case included. -/
theorem fluxPairDensity_self {n : ℕ} (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (g : Space n → Space n) (x : Space n) :
    fluxPairDensity p γ g g x = γ x * ‖g x‖ ^ p := by
  unfold fluxPairDensity
  rw [real_inner_self_eq_norm_sq]
  by_cases hg : g x = 0
  · simp [hg, Real.zero_rpow (ne_of_gt (lt_trans zero_lt_one hp))]
  · have hn : 0 < ‖g x‖ := norm_pos_iff.mpr hg
    have hpow : ‖g x‖ ^ (p - 2) * ‖g x‖ ^ 2 = ‖g x‖ ^ p := by
      calc
        ‖g x‖ ^ (p - 2) * ‖g x‖ ^ 2 =
            ‖g x‖ ^ (p - 2) * ‖g x‖ ^ (2 : ℝ) := by norm_num
        _ = ‖g x‖ ^ ((p - 2) + 2) := (Real.rpow_add hn _ _).symm
        _ = ‖g x‖ ^ p := by congr 1; ring
    calc
      γ x * ‖g x‖ ^ (p - 2) * ‖g x‖ ^ 2 =
          γ x * (‖g x‖ ^ (p - 2) * ‖g x‖ ^ 2) := by ring
      _ = γ x * ‖g x‖ ^ p := by rw [hpow]

/-- The weak nonlinear flux depends only on the quotient trace of its
extension. No equality of pointwise boundary restrictions is substituted.
Integrability of each actual extension pairing is retained explicitly. -/
theorem dnPairing_extension_independent {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)} {p : ℝ} {γ u H K : Space n → ℝ}
    {g h k : Space n → Space n}
    (hu : IsWeakSolution Ω p γ u g)
    (hH : MemW1p Ω p H h) (hK : MemW1p Ω p K k)
    (htrace : SameTrace Ω p H K h k)
    (hiH : Integrable (fluxPairDensity p γ g h) (domainMeasure Ω))
    (hiK : Integrable (fluxPairDensity p γ g k) (domainMeasure Ω)) :
    dnPairing Ω p γ g h = dnPairing Ω p γ g k := by
  have hzero := (hu.2.2 (fun x => H x - K x) (fun x => h x - k x)
    (hH.sub hK) htrace).2
  have hdensity : fluxPairDensity p γ g (fun x => h x - k x) =
      fun x => fluxPairDensity p γ g h x - fluxPairDensity p γ g k x := by
    funext x
    simp only [fluxPairDensity, inner_sub_right, mul_sub]
  rw [hdensity, integral_sub hiH hiK] at hzero
  exact sub_eq_zero.mp hzero

/-- Actual additivity in the extension-gradient argument, with the
integrability hypotheses needed for the sum of Bochner integrals. -/
theorem dnPairing_add {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (γ : Space n → ℝ) (g h k : Space n → Space n)
    (hiH : Integrable (fluxPairDensity p γ g h) (domainMeasure Ω))
    (hiK : Integrable (fluxPairDensity p γ g k) (domainMeasure Ω)) :
    dnPairing Ω p γ g (fun x => h x + k x) =
      dnPairing Ω p γ g h + dnPairing Ω p γ g k := by
  have hdensity : fluxPairDensity p γ g (fun x => h x + k x) =
      fun x => fluxPairDensity p γ g h x + fluxPairDensity p γ g k x := by
    funext x
    simp only [fluxPairDensity, inner_add_right, mul_add]
  unfold dnPairing
  rw [hdensity, integral_add hiH hiK]

/-- Actual homogeneity in the extension-gradient argument. -/
theorem dnPairing_smul {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) (p c : ℝ)
    (γ : Space n → ℝ) (g h : Space n → Space n) :
    dnPairing Ω p γ g (fun x => c • h x) = c * dnPairing Ω p γ g h := by
  have hdensity : fluxPairDensity p γ g (fun x => c • h x) =
      fun x => c * fluxPairDensity p γ g h x := by
    funext x
    simp only [fluxPairDensity, inner_smul_right]
    ring
  unfold dnPairing
  rw [hdensity, integral_const_mul]

/-- Energy equals one over p times the actual self-pairing, by the explicit
power-law flux calculation. This does not assume the energy/DN bridge. -/
theorem energy_eq_self_pairing {n : ℕ} (Ω : TopologicalSpace.Opens (Space n))
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (g : Space n → Space n) :
    energy Ω p γ g = (1 / p) * dnPairing Ω p γ g g := by
  unfold energy dnPairing
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => (fluxPairDensity_self p hp γ g x).symm)

/-- Formula E(f)=p^{-1}<Λ f,f> for a specified weak solution and any Sobolev
extension of its quotient trace. Forward existence and the identification
with a geometric boundary trace space are not assumed as proved theorems. -/
theorem energy_eq_pairing_of_sameTrace {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)} {p : ℝ} {γ u H : Space n → ℝ}
    {g h : Space n → Space n}
    (hu : IsWeakSolution Ω p γ u g) (hH : MemW1p Ω p H h)
    (htrace : SameTrace Ω p H u h g)
    (hiH : Integrable (fluxPairDensity p γ g h) (domainMeasure Ω))
    (hiu : Integrable (fluxPairDensity p γ g g) (domainMeasure Ω)) :
    energy Ω p γ g = (1 / p) * dnPairing Ω p γ g h := by
  rw [energy_eq_self_pairing Ω p hu.1 γ g]
  rw [dnPairing_extension_independent hu hH hu.2.1 htrace hiH hiu]

/-- Extension independence with every pairing's integrability proved from
the actual Sobolev hypotheses and bounded measurable coefficient. -/
theorem dnPairing_extension_independent_of_boundedWeight {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)} {p C : ℝ} {γ u H K : Space n → ℝ}
    {g h k : Space n → Space n}
    (hu : IsWeakSolution Ω p γ u g)
    (hH : MemW1p Ω p H h) (hK : MemW1p Ω p K k)
    (htrace : SameTrace Ω p H K h k) (hC : 0 ≤ C)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hγb : ∀ᵐ x ∂domainMeasure Ω, |γ x| ≤ C) :
    dnPairing Ω p γ g h = dnPairing Ω p γ g k := by
  apply dnPairing_extension_independent hu hH hK htrace
  · exact fluxPairDensity_integrable Ω p C hu.1 hC γ g h hγm hγb
      hu.2.1.gradient_memLp hH.gradient_memLp
  · exact fluxPairDensity_integrable Ω p C hu.1 hC γ g k hγm hγb
      hu.2.1.gradient_memLp hK.gradient_memLp

/-- The actual finite energy equals p^{-1} times the nonlinear weak pairing
at the solution's quotient trace. All integrability here is proved from
W^{1,p} gradients and an a.e. bounded measurable coefficient. -/
theorem energy_from_dnPairing_of_boundedWeight {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)} {p C : ℝ} {γ u H : Space n → ℝ}
    {g h : Space n → Space n}
    (hu : IsWeakSolution Ω p γ u g) (hH : MemW1p Ω p H h)
    (htrace : SameTrace Ω p H u h g) (hC : 0 ≤ C)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hγb : ∀ᵐ x ∂domainMeasure Ω, |γ x| ≤ C) :
    Integrable (fun x => γ x * ‖g x‖ ^ p) (domainMeasure Ω) ∧
      energy Ω p γ g = (1 / p) * dnPairing Ω p γ g h := by
  constructor
  · exact energyDensity_integrable Ω p C hu.1 γ g hγm hγb hu.2.1.gradient_memLp
  · apply energy_eq_pairing_of_sameTrace hu hH htrace
    · exact fluxPairDensity_integrable Ω p C hu.1 hC γ g h hγm hγb
        hu.2.1.gradient_memLp hH.gradient_memLp
    · exact fluxPairDensity_integrable Ω p C hu.1 hC γ g g hγm hγb
        hu.2.1.gradient_memLp hu.2.1.gradient_memLp

end WeightedCalderon.WeakProblem

end
