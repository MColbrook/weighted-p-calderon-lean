module

public import SmoothBoundaryEnergyVariation
public import GeometricTraceLinear
public import GeometricDN

/-!
# Actual superquadratic variation in the geometric fractional boundary space

Both data are genuine physical W^(1-1/p,p) boundary elements. The perturbed
weak solutions are obtained from the proved forward problem; their actual
physical traces, energy/DN formula, and reduced quadratic limit are proved.
The quadratic value uses the actual bounded boundary lifting and the actual
weighted affine minimiser, with no critical-set exclusion on the background.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace WeightedCalderon.WeakProblem

open EllipticPdes Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal Sobolev

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

def superquadraticBoundaryQ (D : SmoothBoundedDomain (m + 1))
    {γ u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hp : 2 < p) (hγ : SmoothPositiveWeight D.carrier γ)
    (hu : IsWeakSolution D.carrier p γ u g) (H : BoundaryData D p) : ℝ :=
  ‖WeightedCompletion.affineMinimizerMap (coefficientBound D hγ) hp (coefficientBound_nonneg D hγ)
    γ g hγ.aestronglyMeasurable (smoothWeight_nonneg_ae D hγ) (coefficientBound_upper D hγ)
      hu.2.1.gradient_memLp (boundaryGradientLifting D hu.1 H)‖ ^ 2

set_option backward.isDefEq.respectTransparency false in
/-- The literal geometric boundary energy/DN difference has the actual
weighted quadratic boundary value as its two-sided punctured limit.
The family and its actual physical traces are constructed conclusions. -/
theorem exists_geometric_boundary_energy_variation
    (D : SmoothBoundedDomain (m + 1)) (hn : 2 ≤ m + 1) (hp : 2 < p)
    {γ u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hγ : SmoothPositiveWeight D.carrier γ) (hu : IsWeakSolution D.carrier p γ u g)
    (F H : BoundaryData D p) (hF : geometricTrace D hu.2.1 = boundaryValue D F) :
    ∃ (U : ℝ → Space (m + 1) → ℝ) (G : ℝ → Space (m + 1) → Space (m + 1))
      (hweak : ∀ t, IsWeakSolution D.carrier p γ (U t) (G t)),
      (∀ t, geometricTrace D (hweak t).2.1 = boundaryValue D (F + t • H)) ∧
      Tendsto (fun t : ℝ => (2 / t ^ 2) *
        ((1 / p) * weakDN D hγ (hweak t) (F + t • H) -
          (1 / p) * weakDN D hγ hu F - t * weakDN D hγ hu H))
        (𝓝[≠] 0) (𝓝 (superquadraticBoundaryQ D hp hγ hu H)) := by
  let _ : IsFiniteMeasure (domainMeasure D.carrier) := D.domainMeasure_finite
  let L := boundaryLifting D hu.1 H
  let hL := atlasSobolev_memW1p L
  have hLtrace : geometricTrace D hL = boundaryValue D H :=
    geometricTrace_boundaryLifting D hu.1 H
  obtain ⟨U, G, hfamily⟩ := exists_affine_trace_weak_solution_family D hn hu.1 γ hγ hu hL
  let hweak : ∀ t, IsWeakSolution D.carrier p γ (U t) (G t) := fun t => (hfamily t).1
  have hliftTrace (t : ℝ) :
      geometricTrace D (hu.2.1.add (scale_memW1p t hL)) = boundaryValue D (F + t • H) := by
    calc
      _ = geometricTrace D hu.2.1 + t • geometricTrace D hL := by
        rw [geometricTrace_add D hu.2.1 (scale_memW1p t hL), geometricTrace_scale D t hL]
      _ = boundaryValue D F + t • boundaryValue D H := by
        rw [hF, hLtrace]
      _ = _ := by rw [map_add, map_smul]
  have hphysical (t : ℝ) : geometricTrace D (hweak t).2.1 = boundaryValue D (F + t • H) :=
    ((geometricTrace_eq_iff_sameTrace D (hweak t).2.1 (hu.2.1.add (scale_memW1p t hL))).mpr
      (hfamily t).2).trans (hliftTrace t)
  have hgradient : hL.gradient_memLp.toLp (atlasGradient L) = boundaryGradientLifting D hu.1 H := by
    apply Lp.ext
    convert! hL.gradient_memLp.coeFn_toLp using 1
  have hlim := tendsto_boundaryEnergyRemainder_superquadratic (coefficientBound D hγ) hp
    (coefficientBound_nonneg D hγ) γ hu hL hγ.aestronglyMeasurable (coefficientBound_upper D hγ)
      (smoothWeight_positive_ae_for_variation D hγ) U G hweak (fun t => (hfamily t).2)
  have hlimitvalue : ‖WeightedCompletion.affineMinimizerMap (coefficientBound D hγ) hp
      (coefficientBound_nonneg D hγ) γ g hγ.aestronglyMeasurable
      ((smoothWeight_positive_ae_for_variation D hγ).mono (fun _ hx => hx.le))
      (coefficientBound_upper D hγ) hu.2.1.gradient_memLp (hL.gradient_memLp.toLp (atlasGradient L))‖ ^ 2 =
        superquadraticBoundaryQ D hp hγ hu H := by
    rw [hgradient]
    rfl
  rw [hlimitvalue] at hlim
  refine ⟨U, G, hweak, hphysical, ?_⟩
  have heq : (fun t : ℝ => boundaryEnergyRemainder (Ω := D.carrier) (p := p) γ g (G t) (atlasGradient L) t) =
      (fun t : ℝ => (2 / t ^ 2) * ((1 / p) * weakDN D hγ (hweak t) (F + t • H) -
        (1 / p) * weakDN D hγ hu F - t * weakDN D hγ hu H)) := by
    funext t
    rw [← (energy_from_weakDN D hγ (hweak t) (F + t • H) (hphysical t)).2,
      ← (energy_from_weakDN D hγ hu F hF).2, weakDN_apply_lifting D hγ hu H]
    rfl
  rwa [heq] at hlim

end WeightedCalderon.WeakProblem

end
