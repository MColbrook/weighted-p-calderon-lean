module

public import ContinuousWeakFlux
public import NoncriticalTensorSmoothness
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The smooth noncritical weak equation is the actual pointwise equation

Local classical-to-weak integration by parts is reused from PDEAtlas
(ClassicalToWeak, Apache-2.0). Mathlib's fundamental lemma and full support
of Lebesgue measure identify the continuous classical divergence with zero.
No pointwise PDE or global regularity of coefficients is assumed.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open PDE.Elliptic.Regularity.Quasilinear.Bootstrap
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

theorem integrable_compact_test_mul_of_continuousOn
    (O : Set (Space n)) (f g : Space n → ℝ) (hf : ContinuousOn f O)
    (hg : Continuous g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ O) :
    Integrable (fun x => f x * g x) volume := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right (f := f) (g := g)).trans (subset_tsupport g))).mp
  exact ContinuousOn.integrableOn_compact hgc ((hf.mono hgs).mul hg.continuousOn)

set_option maxHeartbeats 1500000 in
theorem classical_component_divergence_eq_zero_of_weak
    (O : Set (Space n)) (hO : IsOpen O) (F : Fin n → Space n → ℝ)
    (hF : ∀ i, ContDiffOn ℝ 1 (F i) O) (heq : HasZeroWeakDivergenceOn O F) :
    ∀ x ∈ O, (∑ i : Fin n, PDE.partialDeriv i (F i) x) = 0 := by
  let D : Space n → ℝ := fun x => ∑ i : Fin n, PDE.partialDeriv i (F i) x
  have hDi (i : Fin n) : ContinuousOn (PDE.partialDeriv i (F i)) O := by
    intro x hx
    exact (PDE.contDiffAt_partialDeriv 0 ((hF i).contDiffAt (hO.mem_nhds hx)) i).continuousAt.continuousWithinAt
  have hD : ContinuousOn D O := continuousOn_finset_sum _ (fun i _ => hDi i)
  have hz : ∀ᵐ x ∂volume, x ∈ O → D x = 0 := by
    apply hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hD.locallyIntegrableOn hO.measurableSet)
    intro g hg hgc hgs
    let φ : 𝓓((⊤ : TopologicalSpace.Opens (Space n)), ℝ) := ⟨g, hg, hgc, by simp⟩
    have hp (i : Fin n) : (∫ x : Space n, F i x * PDE.partialDeriv i g x) =
        -(∫ x : Space n, PDE.partialDeriv i (F i) x * g x) := by
      have hw := hasWeakDerivativeOn_of_contDiffAt_one hO
        (fun x hx => (hF i).contDiffAt (hO.mem_nhds hx)) i
      have ht := hw.integral_identity φ hgs
      have hds : tsupport (PDE.partialDeriv i g) ⊆ O :=
        (PDE.tsupport_iteratedPartialDeriv_subset [i] g).trans hgs
      simpa only [PDE.iteratedPartialDeriv, List.length_cons, List.length_nil, Nat.zero_add,
        pow_one, neg_one_mul, φ,
        integral_mul_eq_global_of_tsupport_subset (F i) (PDE.partialDeriv i g) hds,
        integral_mul_eq_global_of_tsupport_subset (PDE.partialDeriv i (F i)) g hgs] using ht
    have hterms (i : Fin n) : Integrable (fun x : Space n => g x * PDE.partialDeriv i (F i) x) volume := by
      exact (integrable_compact_test_mul_of_continuousOn O _ g (hDi i) hg.continuous hgc hgs).congr
        (Filter.Eventually.of_forall fun x => mul_comm _ _)
    have hpair (i : Fin n) : (∫ x : Space n, g x * PDE.partialDeriv i (F i) x) =
        -(∫ x : Space n, F i x * PDE.partialDeriv i g x) := by
      have hc : (∫ x : Space n, g x * PDE.partialDeriv i (F i) x) =
          ∫ x : Space n, PDE.partialDeriv i (F i) x * g x :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
      rw [hc]
      linarith [hp i]
    have hwzero := heq ⟨φ, hgs⟩
    change (∑ i : Fin n, ∫ x : Space n, F i x * PDE.partialDeriv i g x) = 0 at hwzero
    simp only [smul_eq_mul, D, Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => hterms i)]
    simp_rw [hpair]
    rw [Finset.sum_neg_distrib, hwzero, neg_zero]
  have hae : D =ᵐ[volume.restrict O] (fun _ => (0 : ℝ)) :=
    (ae_restrict_iff' hO.measurableSet).mpr hz
  exact Measure.eqOn_open_of_ae_eq hae hO hD continuousOn_const


end WeightedCalderon.Nonlinear
