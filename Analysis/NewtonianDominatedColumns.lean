module
public import NewtonianTranslatedMass
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! Actual column integrability and r^2 mass from a pointwise Newtonian bound.
Punctured continuity supplies measurability using true atomlessness; no column
integrability is inferred from joint integrability. The Newtonian mass constant
is chosen before every pole, function, room and shrinking radius.
New AI assembly Codex AI; attributed PDEAtlas/Mathlib reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric PotentialTheory
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem punctured_continuous_aestronglyMeasurable
    (s : Set E) (hs : MeasurableSet s) (q : E) (f : E → ℝ)
    (hf : ContinuousOn f (s \ {q})) :
    AEStronglyMeasurable f (volume.restrict s) := by
  have hset : s \ {q} =ᵐ[volume] s := by
    filter_upwards [volume.ae_ne q] with x hx
    simp only [Set.mem_sdiff,mem_singleton_iff,hx,not_false_eq_true,and_true]
  have hm : volume.restrict (s \ {q}) = volume.restrict s :=
    Measure.restrict_congr_set hset
  rw [← hm]
  exact hf.aestronglyMeasurable (hs.diff (measurableSet_singleton q))

theorem exists_uniform_newtonian_dominated_column_mass
    (hn : 3 ≤ n) :
    ∃ I : ℝ,0 ≤ I ∧ ∀ (q : E) (R : ℝ) (f : E → ℝ) (A : ℝ),0≤A →
      ContinuousOn f (ball q R \ {q}) →
      (∀ x∈ball q R,x≠q → |f x|≤A*|fundamentalSolution n (x-q)|) →
      ∀ r : ℝ,0<r → r≤R →
        IntegrableOn f (ball q r) ∧
        (∫ x in ball q r,|f x|) ≤ A*I*r^2 := by
  obtain ⟨I,hI,hMass⟩ := exists_newtonian_absolute_mass_every_ball hn
  refine ⟨I,hI,fun q R f A hA hf hb r hr hrR => ?_⟩
  obtain ⟨hPhi,hPhiInt⟩ := hMass q r hr
  have hsubset : ball q r ⊆ ball q R := ball_subset_ball hrR
  have hfsmall : ContinuousOn f (ball q r \ {q}) :=
    hf.mono (sdiff_subset_sdiff_left hsubset)
  have hfm := punctured_continuous_aestronglyMeasurable
    (ball q r) measurableSet_ball q f hfsmall
  have hbound : ∀ᵐ x ∂volume.restrict (ball q r),
      ‖f x‖ ≤ A*|fundamentalSolution n (x-q)| := by
    filter_upwards [self_mem_ae_restrict measurableSet_ball,
      ae_restrict_of_ae (volume.ae_ne q)] with x hx hxq
    simpa only [Real.norm_eq_abs] using hb x (hsubset hx) hxq
  have hmajor : IntegrableOn (fun x => A*|fundamentalSolution n (x-q)|) (ball q r) :=
    hPhi.const_mul A
  have hfint : IntegrableOn f (ball q r) := hmajor.mono' hfm hbound
  refine ⟨hfint,?_⟩
  calc
    (∫ x in ball q r,|f x|) ≤
        ∫ x in ball q r,A*|fundamentalSolution n (x-q)| :=
      integral_mono_ae
        (by simpa only [IntegrableOn,Real.norm_eq_abs] using hfint.norm)
        hmajor (by
          filter_upwards [hbound] with x hx
          simpa only [Real.norm_eq_abs] using hx)
    _ = A*(r^2*I) := by rw [integral_const_mul,hPhiInt]
    _ = A*I*r^2 := by ring

end WeightedCalderon.DistributionRegularity
