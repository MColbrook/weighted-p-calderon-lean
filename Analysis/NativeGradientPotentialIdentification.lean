module

public import CappedGradientPotential
public import PDE.Spaces.Sobolev.Inequalities.Poincare.Mean.Centering
public import PDE.Spaces.Sobolev.Inequalities.Poincare.Mean.ZeroGradient
public import PDE.Spaces.Sobolev.Inequalities.Poincare.Mean.ExponentRestriction

/-!
# Actual scalar identification of a ball gradient potential

Equal genuine native weak gradients on a connected open set determine
an actual scalar graph up to an a.e. constant. The proved zero-weak-gradient
lemma of PDEAtlas Team (Apache-2.0) is reused; no scalar identification is
assumed. This constant then identifies the actual H1 potential constructed
from bounded capped gradients with any actual lower-exponent scalar graph
having that same gradient. The resulting H1 graph has its true base and
gradient identities; it is not merely an unanchored local potential.
Author of this assembly: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem native_base_eq_add_const_of_equal_gradient {n : ℕ} {q : ENNReal}
    [Fact (1 ≤ q)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (domainMeasure n Ω)]
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (U V : WkpSpaceOn n 1 q Ω) (hgrad : wkpGradientCLM U = wkpGradientCLM V) :
    ∃ c : ℝ, (wkpBaseCoordinateCLM U : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] (fun x => wkpBaseCoordinateCLM V x + c) := by
  let T := U-V
  have hTgrad : wkpGradientCLM T = 0 := by
    change wkpGradientCLM (U-V) = 0
    rw [map_sub,hgrad,sub_self]
  have hderiv (i : Fin n) :
      (T : WkpAmbientOn n 1 q Ω) (singleDerivIndex n i) = 0 := by
    apply norm_eq_zero.mp
    exact le_antisymm (by simpa only [hTgrad,norm_zero] using
      norm_derivCoordinate_le_wkpGradientCLM T i) (norm_nonneg _)
  have hweak (i : Fin n) : HasWeakDerivativeOn Ω [i] (wkpBaseCoordinateCLM T) 0 := by
    have h := T.property.hasWeakDerivativeOn_first (by norm_num : 0 < 1) i
    simp only [firstDerivIndex_one,hderiv] at h
    exact (hasWeakDerivativeOn_congr_ae Filter.EventuallyEq.rfl
      (Lp.coeFn_zero ℝ q (domainMeasure n Ω))).mp h
  have hi : IntegrableOn (wkpBaseCoordinateCLM T : EuclideanSpace ℝ (Fin n) → ℝ) Ω :=
    (Lp.memLp (wkpBaseCoordinateCLM T)).integrable Fact.out
  obtain ⟨c,hc⟩ := exists_ae_eq_const_of_weak_gradient_zero hΩ hconn hi hweak
  refine ⟨c,?_⟩
  have hrep : (wkpBaseCoordinateCLM T : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => wkpBaseCoordinateCLM U x - wkpBaseCoordinateCLM V x := by
    change (wkpBaseCoordinateCLM (U-V) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] _
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (wkpBaseCoordinateCLM U) (wkpBaseCoordinateCLM V)] with x hx
    simpa only [Pi.sub_apply] using hx
  filter_upwards [hc,hrep] with x hx hr
  linarith

theorem exists_identified_H1_graph_of_bounded_ae_gradient_limit {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (z : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r) (hBΩ : ball z r ⊆ Ω)
    {q : ENNReal} [Fact (1 ≤ q)] (hq : q ≤ 2)
    (G : WkpSpaceOn n 1 q (ball z r))
    (U : ℕ → WkpSpaceOn n 1 2 Ω)
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ha : AEStronglyMeasurable a (domainMeasure n (ball z r)))
    (hGa : (wkpGradientCLM G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n (ball z r)] a)
    (N : ℝ) (hN : 0 ≤ N)
    (hbound : ∀ j, ∀ᵐ x ∂domainMeasure n (ball z r), ‖wkpGradientCLM (U j) x‖ ≤ N)
    (halim : ∀ᵐ x ∂domainMeasure n (ball z r),
      Tendsto (fun j => wkpGradientCLM (U j) x) atTop (𝓝 (a x))) :
    ∃ W : WkpSpaceOn n 1 2 (ball z r),
      (wkpBaseCoordinateCLM W : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball z r)] wkpBaseCoordinateCLM G ∧
      (wkpGradientCLM W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n (ball z r)] a := by
  letI : IsFiniteMeasure (domainMeasure n (ball z r)) := ⟨by
    simpa only [domainMeasure,Measure.restrict_apply_univ] using
      isBounded_ball.measure_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))⟩
  obtain ⟨W0,hWa,_⟩ := exists_native_ball_potential_of_bounded_ae_gradient_limit
    hn z r hr hBΩ U a ha N hN hbound halim
  let Wq := lowerExponentOfFiniteMeasureCLM hq W0
  have hWq : (wkpGradientCLM Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n (ball z r)] a :=
    (lowerExponent_gradient_ae hq W0).trans hWa
  have hgrad : wkpGradientCLM G = wkpGradientCLM Wq :=
    Lp.ext (hGa.trans hWq.symm)
  obtain ⟨c,hc⟩ := native_base_eq_add_const_of_equal_gradient isOpen_ball
    ((convex_ball z r).isConnected (nonempty_ball.mpr hr)) G Wq hgrad
  let W := W0 + wkpConstant (n := n) (p := (2 : ENNReal)) (Ω := ball z r) c
  refine ⟨W,?_,?_⟩
  · have hrow : (wkpBaseCoordinateCLM Wq : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball z r)]
        wkpBaseCoordinateCLM W0 := lowerExponentOfFiniteMeasure_apply_ae hq W0 (baseIndex n 1)
    have hW : (wkpBaseCoordinateCLM W : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball z r)]
        (fun x => wkpBaseCoordinateCLM W0 x + c) := by
      change (wkpBaseCoordinateCLM (W0+wkpConstant c) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball z r)] _
      rw [map_add]
      filter_upwards [Lp.coeFn_add (wkpBaseCoordinateCLM W0) (wkpBaseCoordinateCLM (wkpConstant (p := (2 : ENNReal)) (Ω := ball z r) c)),
        wkpConstant_base_ae (p := (2 : ENNReal)) (Ω := ball z r) c] with x hx hcx
      simpa only [Pi.add_apply,hcx] using hx
    filter_upwards [hW,hc,hrow] with x hx hcx hrx
    rw [hx,hcx,hrx]
  · change (wkpGradientCLM (W0+wkpConstant c) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n (ball z r)] a
    rw [map_add,wkpGradientCLM_constant,add_zero]
    exact hWa


end WeightedCalderon.CriticalRegularity
