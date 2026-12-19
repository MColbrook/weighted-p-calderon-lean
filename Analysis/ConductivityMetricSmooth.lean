module

public import ConductivityMetricAlgebra
public import Proof.CalderonN.MetricCalculus

/-!
# The actual smooth conductivity metric and its divergence operator

Smoothness and positive definiteness of the constructed metric are proved
from the actual smooth SPD coefficient entries. Its density-weighted inverse
is the original conductivity, and its literal coordinate Laplace-Beltrami
operator is the original divergence operator divided by that density.
Author: Codex AI. Coordinate metric and divergence
calculus reuse the attributed OpenAICalderon selected port; matrix/real
calculus reuse Mathlib. No desired metric/operator identity is assumed.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Set
open scoped ContDiff Topology

variable {n : ℕ} {Ω : Set (CalderonN.X n)}

set_option backward.isDefEq.respectTransparency false

def conductivityMetricField (A : CalderonN.MetricField n) : CalderonN.MetricField n :=
  fun x ↦ conductivityMetric (A x)

theorem conductivityScale_contDiffOn (A : CalderonN.MetricField n)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) Ω)
    (hPos : ∀ x ∈ Ω, (A x).PosDef) :
    ContDiffOn ℝ ∞ (fun x ↦ conductivityScale (A x)) Ω := by
  have hd := CalderonN.contDiffOn_det_of_entries hA
  have he : ContDiffOn ℝ ∞ (fun x ↦ Real.exp (Real.log (A x).det / ((n : ℝ) - 2))) Ω :=
    ((hd.log (fun x hx ↦ (hPos x hx).det_pos.ne')).div_const _).exp
  apply he.congr
  intro x hx
  exact conductivityScale_eq_exp (A x) (hPos x hx)

theorem smoothMetric_conductivity (A : CalderonN.MetricField n)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) Ω)
    (hPos : ∀ x ∈ Ω, (A x).PosDef) :
    CalderonN.SmoothMetric Ω (conductivityMetricField A) := by
  refine ⟨fun i j ↦ ?_, fun x hx ↦ conductivityMetric_posDef (A x) (hPos x hx)⟩
  change ContDiffOn ℝ ∞ (fun x ↦ conductivityScale (A x) * (A x)⁻¹ i j) Ω
  exact (conductivityScale_contDiffOn A hA hPos).mul
    (CalderonN.contDiffOn_inv_entry_of_entries hA (fun x hx ↦ (hPos x hx).det_pos.ne') i j)

theorem divergenceCoeff_conductivity (hn : 2 < n) (A : CalderonN.MetricField n)
    (hPos : ∀ x ∈ Ω, (A x).PosDef) {x : CalderonN.X n} (hx : x ∈ Ω) (i j : Fin n) :
    CalderonN.divergenceCoeff (conductivityMetricField A) x i j = A x i j := by
  have he := congrArg (fun M : CalderonN.Mat n ↦ M i j)
    (density_inverse_eq_conductivity hn (A x) (hPos x hx))
  simpa only [CalderonN.divergenceCoeff, conductivityMetricField, CalderonN.chartVolume,
    Matrix.smul_apply, smul_eq_mul] using he

def conductivityFlux (A : CalderonN.MetricField n) (f : CalderonN.X n → ℝ)
    (x : CalderonN.X n) (i : Fin n) : ℝ :=
  ∑ j : Fin n, A x i j * CalderonN.coordDeriv j f x

def conductivityDivergence (A : CalderonN.MetricField n) (f : CalderonN.X n → ℝ)
    (x : CalderonN.X n) : ℝ :=
  ∑ i : Fin n, CalderonN.coordDeriv i (fun y ↦ conductivityFlux A f y i) x

theorem coordDeriv_eq_of_eqOn (hΩ : IsOpen Ω) (f g : CalderonN.X n → ℝ)
    (heq : EqOn f g Ω) (i : Fin n) {x : CalderonN.X n} (hx : x ∈ Ω) :
    CalderonN.coordDeriv i f x = CalderonN.coordDeriv i g x := by
  have he : f =ᶠ[𝓝 x] g := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact heq hy
  exact congrArg (fun D : CalderonN.X n →L[ℝ] ℝ ↦ D (CalderonN.axis i)) he.fderiv_eq
theorem volume_mul_laplace_conductivity (hn : 2 < n) (hΩ : IsOpen Ω)
    (A : CalderonN.MetricField n)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) Ω)
    (hPos : ∀ x ∈ Ω, (A x).PosDef)
    (f : CalderonN.X n → ℝ) (hf : ContDiffOn ℝ ∞ f Ω)
    {x : CalderonN.X n} (hx : x ∈ Ω) :
    CalderonN.chartVolume (conductivityMetricField A) x *
      CalderonN.laplace (conductivityMetricField A) f x = conductivityDivergence A f x := by
  have hg := smoothMetric_conductivity A hA hPos
  have hflux (i : Fin n) : EqOn
      (fun y ↦ CalderonN.divergenceFlux (conductivityMetricField A) f y i)
      (fun y ↦ conductivityFlux A f y i) Ω := by
    intro y hy
    simp only [CalderonN.divergenceFlux, conductivityFlux, divergenceCoeff_conductivity hn A hPos hy]
  exact (CalderonN.chartVolume_mul_laplace_eq_divergence hΩ hg hf hx).trans
    (Finset.sum_congr rfl fun i hi ↦ coordDeriv_eq_of_eqOn hΩ _ _ (hflux i) i hx)

theorem harmonic_iff_conductivityDivergence_zero (hn : 2 < n) (hΩ : IsOpen Ω)
    (A : CalderonN.MetricField n)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) Ω)
    (hPos : ∀ x ∈ Ω, (A x).PosDef)
    (f : CalderonN.X n → ℝ) (hf : ContDiffOn ℝ ∞ f Ω) :
    CalderonN.Harmonic Ω (conductivityMetricField A) f ↔ ∀ x ∈ Ω, conductivityDivergence A f x = 0 := by
  constructor
  · intro h x hx
    rw [← volume_mul_laplace_conductivity hn hΩ A hA hPos f hf hx, h.2 x hx, mul_zero]
  · intro h
    refine ⟨hf, fun x hx ↦ ?_⟩
    have he := volume_mul_laplace_conductivity hn hΩ A hA hPos f hf hx
    rw [h x hx] at he
    exact (mul_eq_zero.mp he).resolve_left
      (Real.sqrt_pos.mpr (conductivityMetric_posDef (A x) (hPos x hx)).det_pos).ne'

end WeightedCalderon.ConductivityMetric
