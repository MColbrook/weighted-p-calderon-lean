module

public import CellSmooth
public import ParametricLocal

/-!
# Jointly smooth periodic cell solutions on arbitrary open slow domains

Functions on an open domain are represented by ambient functions with
`ContDiffOn`; uniqueness is therefore `EqOn` that domain. No equality of
arbitrary exterior values is asserted. The fast variable ranges over ℝ,
with the actual profile period, and all equations use actual derivatives.
-/

@[expose] public section

namespace WeightedCalderon.Profile

set_option maxHeartbeats 2000000

open Set
open scoped ContDiff

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint smoothness of the literal inverse on the full open slow domain. -/
theorem cellInverse_family_contDiffOn [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 < p)
    (U : Set E) (hU : IsOpen U) (F : E × ℝ → ℝ)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (fun z : E × ℝ => cellInverse p hp (fun s => F (z.1, s)) z.2)
      (U ×ˢ (univ : Set ℝ)) := by
  intro z hz
  obtain ⟨V, H, hV, hzV, _, hH, heq⟩ :=
    Parametric.exists_localized_family U hU F hF z.1 hz.1
  have hI := cellInverse_family_contDiff p hp H hH
  have hevent :
      (fun y : E × ℝ => cellInverse p hp (fun s => F (y.1, s)) y.2) =ᶠ[nhds z]
      (fun y : E × ℝ => cellInverse p hp (fun s => H (y.1, s)) y.2) := by
    filter_upwards [(hV.prod isOpen_univ).mem_nhds ⟨hzV, mem_univ z.2⟩] with y hy
    have harg : (fun s => F (y.1, s)) = (fun s => H (y.1, s)) :=
      funext fun s => (heq y.1 hy.1 s).symm
    rw [harg]
  exact (hI.contDiffAt.congr_of_eventuallyEq hevent).contDiffWithinAt

/-- The source's smoothness, periodic ODE and weighted orthogonality,
expressed using actual functions and integrals. -/
def IsNormalizedCellFamily (p : ℝ) (hp : 1 < p) (U : Set E)
    (F v : E × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ v (U ×ˢ (univ : Set ℝ)) ∧ ∀ x ∈ U,
    Function.Periodic (fun s => v (x, s)) (profilePeriod p) ∧
    (∀ s, cellOperator p hp (fun t => v (x, t)) s = F (x, s)) ∧
    cellMomentAmplitude p hp (fun s => v (x, s)) = 0 ∧
    cellMomentPhase p hp (fun s => v (x, s)) = 0

theorem exists_normalized_cell_family [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 < p)
    (U : Set E) (hU : IsOpen U) (F : E × ℝ → ℝ)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ)))
    (hFp : ∀ x ∈ U, Function.Periodic (fun s => F (x, s)) (profilePeriod p))
    (ha : ∀ x ∈ U, cellMomentAmplitude p hp (fun s => F (x, s)) = 0)
    (hb : ∀ x ∈ U, cellMomentPhase p hp (fun s => F (x, s)) = 0) :
    ∃ v : E × ℝ → ℝ, IsNormalizedCellFamily p hp U F v := by
  refine ⟨fun z => cellInverse p hp (fun s => F (z.1, s)) z.2,
    cellInverse_family_contDiffOn p hp U hU F hF, ?_⟩
  intro x hx
  have hFx := Parametric.contDiff_slice U hU F hF x hx
  have hperiod := cellInverse_periodic p hp (fun s => F (x, s)) hFx
    (hFp x hx) (ha x hx) (hb x hx)
  have hsolve := cellInverse_solves p hp (fun s => F (x, s)) hFx
  have hm := cellInverse_moments p hp (fun s => F (x, s)) hFx
  exact ⟨hperiod, hsolve, hm.1, hm.2⟩

/-- Range characterization with joint smoothness on the entire open slow
domain and the source's orthogonality normalization. -/
theorem cell_family_range_iff_moments [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 < p)
    (U : Set E) (hU : IsOpen U) (F : E × ℝ → ℝ)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ)))
    (hFp : ∀ x ∈ U, Function.Periodic (fun s => F (x, s)) (profilePeriod p)) :
    (∃ v : E × ℝ → ℝ, IsNormalizedCellFamily p hp U F v) ↔
      ∀ x ∈ U, cellMomentAmplitude p hp (fun s => F (x, s)) = 0 ∧
        cellMomentPhase p hp (fun s => F (x, s)) = 0 := by
  constructor
  · rintro ⟨v, hv, hsol⟩ x hx
    have hFx := Parametric.contDiff_slice U hU F hF x hx
    have hvx := Parametric.contDiff_slice U hU v hv x hx
    exact cell_moments_of_range p hp _ _ hFx hvx (hsol x hx).1 (hsol x hx).2.1
  · intro hm
    exact exists_normalized_cell_family p hp U hU F hF hFp
      (fun x hx => (hm x hx).1) (fun x hx => (hm x hx).2)

/-- Uniqueness is equality at every point of the open product, with no
artificial condition on a representative's exterior values. -/
theorem normalized_cell_family_unique (p : ℝ) (hp : 1 < p)
    (U : Set E) (hU : IsOpen U) (F v w : E × ℝ → ℝ)
    (hv : IsNormalizedCellFamily p hp U F v)
    (hw : IsNormalizedCellFamily p hp U F w) : EqOn v w (U ×ˢ (univ : Set ℝ)) := by
  intro z hz
  have hvx := Parametric.contDiff_slice U hU v hv.1 z.1 hz.1
  have hwx := Parametric.contDiff_slice U hU w hw.1 z.1 hz.1
  have hvs := hv.2 z.1 hz.1
  have hws := hw.2 z.1 hz.1
  have heq := normalized_cell_solution_unique p hp (fun s => F (z.1, s)) _ _ hvx hwx
    hvs.2.1 hws.2.1 hvs.2.2.1 hws.2.2.1 hvs.2.2.2 hws.2.2.2
  exact congrFun heq z.2

end

end WeightedCalderon.Profile
