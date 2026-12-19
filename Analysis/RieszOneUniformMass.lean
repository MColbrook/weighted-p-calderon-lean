module
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic
/-! Local integrability and uniform bounds on the mass of Riesz kernels of order one.
The proof uses Mathlib's finite-dimensional Haar power integrability and the
translation argument used in NewtonianTranslatedMass. Mathlib (Apache-2.0)
provides the integral lemmas. The application was developed with Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem locallyIntegrable_inverse_norm_natpow
    (hn : 1≤n) (k : ℕ) (hk : k<n) :
    LocallyIntegrable (fun x : E => (‖x‖^k)⁻¹) volume := by
  have hmeas : Measurable (fun x : E => (‖x‖^k)⁻¹) := by fun_prop
  apply locallyIntegrable_of_norm_le_rpow
    (C := 1) (α := (k : ℝ)) (by simpa only [finrank_euclideanSpace_fin] using hn)
    (by rw [finrank_euclideanSpace_fin];exact_mod_cast hk) ?_ hmeas.aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.rpow_neg (norm_nonneg x),Real.rpow_natCast]
  simp only [one_mul,Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg x) _)),
    le_refl]

theorem riesz_ball_indicator_translate_sub (f : E → ℝ) (q : E) (r : ℝ) :
    (fun x => (ball (0 : E) r).indicator f (x-q)) =
      (ball q r).indicator (fun x => f (x-q)) := by
  funext x
  have hm : x-q ∈ ball (0 : E) r ↔ x ∈ ball q r := by
    simp only [mem_ball,dist_eq_norm,sub_zero]
  by_cases hx : x ∈ ball q r
  · rw [indicator_of_mem (hm.mpr hx),indicator_of_mem hx]
  · rw [indicator_of_notMem (fun h => hx (hm.mp h)),indicator_of_notMem hx]

theorem riesz_translated_ball_integral (f : E → ℝ) (q : E) (r : ℝ) :
    (∫ x in ball q r,f (x-q)) = ∫ x in ball (0 : E) r,f x := by
  have h := integral_sub_right_eq_self (μ := volume) ((ball (0 : E) r).indicator f) q
  rw [riesz_ball_indicator_translate_sub,integral_indicator measurableSet_ball,
    integral_indicator measurableSet_ball] at h
  exact h

theorem inverse_distance_natpow_integrableOn_ball
    (hn : 1≤n) (k : ℕ) (hk : k<n) (q : E) (r : ℝ) :
    IntegrableOn (fun x => ((dist x q)^k)⁻¹) (ball q r) := by
  have hbase : IntegrableOn (fun x : E => (‖x‖^k)⁻¹) (ball 0 r) :=
    ((locallyIntegrable_inverse_norm_natpow hn k hk).integrableOn_isCompact
      (isCompact_closedBall (0 : E) r)).mono_set ball_subset_closedBall
  have htr := (hbase.integrable_indicator measurableSet_ball).comp_sub_right q
  rw [riesz_ball_indicator_translate_sub] at htr
  simpa only [dist_eq_norm] using
    (integrable_indicator_iff measurableSet_ball).mp htr

theorem exists_uniform_inverse_distance_closedBall_mass
    (hn : 1≤n) (k : ℕ) (hk : k<n) (R : ℝ) (hR : 0≤R) :
    ∃ C : ℝ,0≤C ∧ ∀ q ∈ closedBall (0 : E) R,
      IntegrableOn (fun x => ((dist x q)^k)⁻¹) (closedBall (0 : E) R) ∧
      (∫ x in closedBall (0 : E) R,((dist x q)^k)⁻¹)≤C := by
  let C : ℝ := ∫ x in ball (0 : E) (2*R+1),(‖x‖^k)⁻¹
  have hC : 0≤C := integral_nonneg (fun x => inv_nonneg.mpr (pow_nonneg (norm_nonneg x) _))
  refine ⟨C,hC,?_⟩
  intro q hq
  have hs : closedBall (0 : E) R⊆ball q (2*R+1) := by
    intro x hx
    apply mem_ball.mpr
    have hd := dist_triangle x (0 : E) q
    have hxR := mem_closedBall.mp hx
    have hqR : dist (0 : E) q≤R := by simpa only [dist_comm] using mem_closedBall.mp hq
    linarith
  have hi := inverse_distance_natpow_integrableOn_ball hn k hk q (2*R+1)
  refine ⟨hi.mono_set hs,?_⟩
  calc
    _ ≤ ∫ x in ball q (2*R+1),((dist x q)^k)⁻¹ :=
      setIntegral_mono_set hi (ae_of_all _ fun x => by positivity)
        (ae_of_all _ fun _ hx => hs hx)
    _ = C := by
      simpa only [dist_eq_norm] using
        riesz_translated_ball_integral (fun x : E => (‖x‖^k)⁻¹) q (2*R+1)

end WeightedCalderon.DistributionRegularity
