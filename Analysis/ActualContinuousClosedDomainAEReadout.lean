module
public import ActualClosedTangentScalarReading

/-! A genuine continuous closed-domain representative is determined by its
original interior AE values. Actual open-positive Lebesgue measure yields
pointwise equality on the OPEN domain; Mathlib's EqOn.of_subset_closure
extends it using actual continuity on the closure. No boundary value of an
Lp class is evaluated. Codex AI; the exact Mathlib OpenPos and
Hausdorff dense-continuity proofs and reviewed C1/Riesz gradient continuity
are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_continuous_closed_domain_eq_of_interior_ae
    {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (f g : EuclideanSpace ℝ (Fin n) → Y)
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hAE : f=ᵐ[volume.restrict Ω]g) :
    EqOn f g (closure Ω) := by
  have hOpen := MeasureTheory.Measure.eqOn_open_of_ae_eq hAE hΩ
    (hf.mono subset_closure) (hg.mono subset_closure)
  exact hOpen.of_subset_closure hf hg subset_closure (Subset.refl _)

theorem actual_closed_gradient_representative_eq_of_interior_ae
    {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (hF : ContDiff ℝ 1 F)
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ha : ContinuousOn a (closure Ω))
    (hAE : gradient F=ᵐ[volume.restrict Ω]a) :
    EqOn (gradient F) a (closure Ω) :=
  actual_continuous_closed_domain_eq_of_interior_ae Ω hΩ (gradient F) a
    (actual_gradient_continuous_of_C1 F hF).continuousOn ha hAE

end WeightedCalderon.CriticalRegularity
