module

public import ChartNormalAnnulus
public import BoundaryReferenceStripBand

/-! Actual positive-strip annulus for the main and source reference vectors.
The lower singular-value bound is CONSTRUCTED from the true compact inverse
chart. A positive attained normal component gives the main lower band;
the source datum/cotangent budgets and true endpoint convexity give the
entire reference band. One theta precedes every cap, amplitude and vector.
No annulus, inverse-bound or tensor estimate is supplied as a premise.
Codex AI; attributed actual inverse-chart and line calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set PDE.Elliptic.Regularity.Quasilinear
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_chart_positive_strip_annulus {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (a c Cg D : ℝ) (ha : 0 < a) (hc : 0 < c) (hCg : 0 < Cg) (hD : 0 < D) :
    ∃ θ : ℝ,0 < θ ∧ θ ≤ 1 ∧
      ∀ μ δ lo k : ℝ,0 < μ → 0 ≤ δ → δ ≤ a*c/2 →
      ∀ (M0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (j : Fin n) (x : EuclideanSpace ℝ (Fin n)),
      x ∈ K → c ≤ ‖M0 (EuclideanSpace.single j 1)‖ →
      ‖chartGradientMap E x‖ ≤ Cg →
      ∀ r v : EuclideanSpace ℝ (Fin n),
      ‖r‖ ≤ δ*μ/(2*Cg) → ‖chartGradientMap E x-M0‖ ≤ δ/(2*D) →
      a*μ ≤ lo → lo ≤ k → k ≤ D*μ →
      ‖chartGradientMap E x (r+lo • EuclideanSpace.single j 1)‖ ≤ μ →
      ‖chartGradientMap E x (r+k • EuclideanSpace.single j 1)‖ ≤ μ →
      lo ≤ v j → v j ≤ k → ‖chartGradientMap E x v‖ ≤ μ →
      θ*μ ≤ ‖chartGradientMap E x v‖ ∧ ‖chartGradientMap E x v‖ ≤ μ ∧
      θ*μ ≤ ‖chartGradientMap E x (r+(v j) • EuclideanSpace.single j 1)‖ ∧
        ‖chartGradientMap E x (r+(v j) • EuclideanSpace.single j 1)‖ ≤ μ := by
  obtain ⟨B,hB,hRange⟩ := exists_actual_compact_chart_gradient_range E hE hEi K hK hKt
  let θ := min 1 (min (a/B) (a*c/2))
  have hθ : 0 < θ := lt_min zero_lt_one (lt_min (div_pos ha hB) (by positivity))
  refine ⟨θ,hθ,min_le_left _ _,?_⟩
  intro μ δ lo k hμ hδ hδsmall M0 j x hx hnormal hM r v hr hdiff
    hlo hlok hk hqlo hqk hvlo hvk hvupper
  have hsingle : ‖EuclideanSpace.single j (1 : ℝ)‖=1 := by
    simp only [EuclideanSpace.single,PiLp.norm_single,norm_one]
  have hdiff' : ‖chartGradientMap E x-M0‖*‖EuclideanSpace.single j (1 : ℝ)‖ ≤ δ/(2*D) := by
    simpa only [hsingle,mul_one] using hdiff
  have hRef := physical_reference_strip_band_of_explicit_budgets
    (chartGradientMap E x) M0 r (EuclideanSpace.single j 1)
    a c Cg D μ δ lo k ha hc hCg hD hμ hδ hδsmall hnormal hM hr hdiff'
    hlo hlok hk hqlo hqk (v j) ⟨hvlo,hvk⟩
  have hcoord : a*μ ≤ ‖v‖ :=
    (hlo.trans hvlo).trans ((le_abs_self (v j)).trans (by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j))
  have hLower : (a/B)*μ ≤ ‖chartGradientMap E x v‖ := by
    have hh := hcoord.trans (hRange x hx v)
    calc
      (a/B)*μ = (a*μ)/B := by ring
      _ ≤ _ := (div_le_iff₀ hB).2 (by nlinarith only [hh])
  have hθa : θ ≤ a/B := (min_le_right (1 : ℝ) _).trans (min_le_left _ _)
  have hθc : θ ≤ a*c/2 := (min_le_right (1 : ℝ) _).trans (min_le_right _ _)
  exact ⟨(mul_le_mul_of_nonneg_right hθa hμ.le).trans hLower,hvupper,
    (mul_le_mul_of_nonneg_right hθc hμ.le).trans hRef.1,hRef.2⟩

end WeightedCalderon.CriticalRegularity
