module
public import NewtonianPowerDominance
import Mathlib.Tactic

/-! Pointwise Newtonian power bounds give genuine integrability on bounded
measurable windows and actual O(r^2) closed-ball column mass. No joint-to-column
integrability inference is made. Constants precede every pole and radius.
New AI proof Codex AI; attributed Newtonian/Mathlib tools reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric PotentialTheory PDE.Analysis
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem power_bound_column_integrableOn
    (hn : 3≤n) (s : Set E) (hs : MeasurableSet s)
    (q : E) (R : ℝ) (hR : 0<R) (hsR : s⊆ball q R)
    (f : E → ℝ) (hf : ContinuousOn f (s \ {q}))
    (C : ℝ) (hC : 0≤C)
    (hb : ∀ x∈s,x≠q → |f x|≤C/dist x q^(n-2)) :
    IntegrableOn f s := by
  obtain ⟨I,hI,hMass⟩ := exists_newtonian_absolute_mass_every_ball hn
  have hPhi := ((hMass q R hR).1).mono_set hsR
  let a : ℝ := ((n : ℝ)-2)*(n : ℝ)*unitBallVolume n
  have hmajor : IntegrableOn
      (fun x => (C*a)*|fundamentalSolution n (x-q)|) s :=
    hPhi.const_mul (C*a)
  refine hmajor.mono'
    (punctured_continuous_aestronglyMeasurable s hs q f hf) ?_
  filter_upwards [self_mem_ae_restrict hs,
    ae_restrict_of_ae (volume.ae_ne q)] with x hx hxq
  have he := newtonian_absolute_power_normalization hn C (x-q)
  rw [← he]
  simpa only [Real.norm_eq_abs,dist_eq_norm] using hb x hx hxq

theorem exists_uniform_power_dominated_closedBall_mass
    (hn : 3≤n) :
    ∃ M : ℝ,0≤M ∧ ∀ (q : E) (R : ℝ) (f : E → ℝ) (C : ℝ),0≤C →
      ContinuousOn f (ball q R \ {q}) →
      (∀ x∈ball q R,x≠q → |f x|≤C/dist x q^(n-2)) →
      ∀ r : ℝ,0<r → 2*r≤R →
        IntegrableOn f (closedBall q r) ∧
        (∫ x in closedBall q r,|f x|)≤C*M*r^2 := by
  obtain ⟨M,hM,hMain⟩ := exists_uniform_power_dominated_column_mass hn
  refine ⟨4*M,by positivity,fun q R f C hC hf hb r hr hrR => ?_⟩
  obtain ⟨hint,hbound⟩ := hMain q R f C hC hf hb (2*r) (by positivity) hrR
  have hsubset : closedBall q r⊆ball q (2*r) :=
    closedBall_subset_ball (by linarith)
  have habs : IntegrableOn (fun x => |f x|) (ball q (2*r)) := by
    simpa only [IntegrableOn,Real.norm_eq_abs] using hint.norm
  refine ⟨hint.mono_set hsubset,?_⟩
  calc
    (∫ x in closedBall q r,|f x|) ≤ ∫ x in ball q (2*r),|f x| :=
      setIntegral_mono_set habs
        (ae_of_all _ fun x => abs_nonneg _)
        (ae_of_all _ fun _ hx => hsubset hx)
    _ ≤ C*M*(2*r)^2 := hbound
    _ = C*(4*M)*r^2 := by ring

end WeightedCalderon.DistributionRegularity
