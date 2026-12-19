module

public import CompactC1FieldBudget
public import BoundaryNormalAlignedChart

/-! Actual compact C2-chart cotangent norm/difference budgets.
The field is the literal adjoint of DE at the actual inverse-chart point.
Its C1 regularity is derived from C2 forward/C1 inverse regularity. A common
compact mean-value bound is then CONSTRUCTED before every center and
nearby point. No numerical derivative, Lipschitz or chart modulus
certificate is supplied. This is geometry only and has no cap or unknown
state dependence. Source-family window/alignment integration remains
separate from the original-gradient boundary modulus.
Reuse pinned Frechet/adjoint isometry and actual compact C1 budget.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

def chartCotangentMap {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n)→L[ℝ]EuclideanSpace ℝ (Fin n) :=
  (fderiv ℝ (fun z => E z) (E.symm y)).adjoint

theorem exists_actual_chart_cotangent_uniform_compact_budget {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun z => E z)) (hEi : ContDiff ℝ 1 (fun z => E.symm z))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) :
    ∃ C : ℝ,0<C ∧ ∀ x∈K,∀ y : EuclideanSpace ℝ (Fin n),dist y x≤1 →
      ‖chartCotangentMap E y‖≤C ∧
        ‖chartCotangentMap E y-chartCotangentMap E x‖≤C*dist y x := by
  let F := fun y : EuclideanSpace ℝ (Fin n) => fderiv ℝ (fun z => E z) (E.symm y)
  have hd : ContDiff ℝ 1 (fderiv ℝ (fun z => E z)) := hE.fderiv_right (by norm_num)
  have hF : ContDiff ℝ 1 F := hd.comp hEi
  obtain ⟨C,hC,hbound⟩ := exists_uniform_C1_field_budget_near_compact F hF K hK
  refine ⟨C,hC,?_⟩
  intro x hx y hy
  obtain ⟨hn,hdiff⟩ := hbound x hx y hy
  constructor
  · simpa only [chartCotangentMap,F,LinearIsometryEquiv.norm_map] using hn
  · calc
      _=‖F y-F x‖ := by
        change ‖(F y).adjoint-(F x).adjoint‖=‖F y-F x‖
        rw [←map_sub,LinearIsometryEquiv.norm_map]
      _≤C*dist y x := hdiff

end WeightedCalderon.CriticalRegularity
