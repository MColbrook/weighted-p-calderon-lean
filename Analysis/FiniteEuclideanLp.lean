module

public import SmoothVectorInputs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Actual Euclidean-vector Lp observations of finite scalar families

The observation is a finite sum of continuous linear coordinate injections
into Euclidean space, followed by Mathlib's kernel-checked action on Lp.
Its representative is exactly the Euclidean vector of scalar representatives.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory
open scoped ENNReal Sobolev

noncomputable section

theorem finite_Lp_sum_coe_ae
    {X E ι : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {p : ℝ≥0∞}
    (s : Finset ι) (F : ι → Lp E p μ) :
    ((∑ i ∈ s, F i : Lp E p μ) : X → E) =ᵐ[μ]
      (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using! Lp.coeFn_zero E p μ
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (F i) (∑ j ∈ s, F j), ih] with x hx hy
    simp only [Pi.add_apply, hy] at hx
    simpa only [Finset.sum_insert hi] using hx

def euclideanCoordinateInjection {l : ℕ} (i : Fin l) : ℝ →L[ℝ] ℝ^l :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))

def finiteEuclideanLp {X : Type*} [MeasurableSpace X] (l : ℕ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure X) :
    (Fin l → Lp ℝ p μ) →L[ℝ] Lp (ℝ^l) p μ :=
  ∑ i : Fin l,
    ((euclideanCoordinateInjection i).compLpL p μ).comp (ContinuousLinearMap.proj i)

theorem finiteEuclideanLp_ae {X : Type*} [MeasurableSpace X] {l : ℕ}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure X) (F : Fin l → Lp ℝ p μ) :
    (finiteEuclideanLp l p μ F : X → ℝ^l) =ᵐ[μ]
      (fun x => WithLp.toLp 2 (fun i => F i x)) := by
  classical
  have hs := finite_Lp_sum_coe_ae Finset.univ
    (fun i : Fin l => (euclideanCoordinateInjection i).compLpL p μ (F i))
  have hi : ∀ᵐ x ∂μ, ∀ i : Fin l,
      ((euclideanCoordinateInjection i).compLpL p μ (F i)) x =
        euclideanCoordinateInjection i (F i x) :=
    ae_all_iff.mpr (fun i => ContinuousLinearMap.coeFn_compLpL _ _)
  filter_upwards [hs,hi] with x hx hxi
  simp only [finiteEuclideanLp, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rw [hx]
  have heq : (∑ i : Fin l, ((euclideanCoordinateInjection i).compLpL p μ (F i)) x) =
      ∑ i : Fin l, euclideanCoordinateInjection i (F i x) :=
    Finset.sum_congr rfl (fun i _ => hxi i)
  rw [heq]
  apply PiLp.ext
  intro a
  change (EuclideanSpace.proj (𝕜 := ℝ) a)
    (∑ i : Fin l, euclideanCoordinateInjection i (F i x)) = F a x
  simp [euclideanCoordinateInjection, Pi.single_apply]


end

end WeightedCalderon.Nonlinear
