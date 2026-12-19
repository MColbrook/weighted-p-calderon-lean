module
public import MetricConductivityRecovery
public import LinearizedConductivityMetric
public import LocalMetricPullback
/-! Literal metric readout from the ORIGINAL tensor coefficients.
The actual inverse conductivity map proves the equality, not a
matching certificate. An actual constructed extension-metric isometry
therefore gives the physical linearized-metric pullback identity when
its source and target lie in the true matched bands.
Codex AI; attributed actual tensor definition,
pinned determinant algebra and metric pullback calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ConductivityMetric
open Set CalderonN
open WeightedCalderon.WeakProblem
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem metric_eq_linearizedMetric_of_original_coefficient_matching
    (hn : 2<n) (g : MetricField n) (p : ℝ)
    (γ : Space n→ℝ) (a : Space n→Space n) (x : Space n)
    (hg : (g x).PosDef)
    (hC : ∀ i j,divergenceCoeff g x i j=LinearizedLocal.coefficient p γ a i j x) :
    g x=linearizedMetric p γ a x := by
  have hDensity : divergenceCoeff g x=Real.sqrt (g x).det • (g x)⁻¹:=by
    ext i j
    rfl
  have hRec : conductivityMetric (divergenceCoeff g x)=g x:=by
    rw [hDensity]
    exact conductivityMetric_density_inverse hn (g x) hg
  have hActual : divergenceCoeff g x=linearizedConductivity p γ a x:=by
    ext i j
    exact hC i j
  rw [←hRec,hActual]
  rfl

theorem actual_physical_linearized_metric_pullback_of_coefficient_matching
    (hn : 2<n) (U V : Set (Space n)) (F : Space n→Space n)
    (hMap : MapsTo F U V)
    (g1 g2 : MetricField n) (p : ℝ)
    (γ1 γ2 : Space n→ℝ) (a1 a2 : Space n→Space n)
    (hg1 : ∀ x∈U,(g1 x).PosDef) (hg2 : ∀ x∈V,(g2 x).PosDef)
    (hC1 : ∀ x∈U,∀ i j,divergenceCoeff g1 x i j=LinearizedLocal.coefficient p γ1 a1 i j x)
    (hC2 : ∀ x∈V,∀ i j,divergenceCoeff g2 x i j=LinearizedLocal.coefficient p γ2 a2 i j x)
    (hMetric : EqOn g1 (pullbackMetric g2 F) U) :
    EqOn (linearizedMetric p γ1 a1) (pullbackMetric (linearizedMetric p γ2 a2) F) U := by
  intro x hx
  have h1:=metric_eq_linearizedMetric_of_original_coefficient_matching hn
    g1 p γ1 a1 x (hg1 x hx) (hC1 x hx)
  have h2:=metric_eq_linearizedMetric_of_original_coefficient_matching hn
    g2 p γ2 a2 (F x) (hg2 _ (hMap hx)) (hC2 _ (hMap hx))
  calc
    linearizedMetric p γ1 a1 x=g1 x:=h1.symm
    _=pullbackMetric g2 F x:=hMetric hx
    _=pullbackMetric (linearizedMetric p γ2 a2) F x:=by
      simp only [pullbackMetric,h2]

end WeightedCalderon.ConductivityMetric
