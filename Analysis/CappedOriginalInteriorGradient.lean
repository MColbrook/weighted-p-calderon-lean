module

public import CappedUniformGradientBound
public import CappedOriginalUniformEnergy

/-!
# Original-data weak capped approximants with a uniform interior gradient cap

The only analytic data are the source smooth bounded domain, arbitrary
real p>1, original smooth positive weight near its closure and ambient
smooth prescribed datum. Actual native H1 Dirichlet approximants and their
relative energy are constructed. On every fixed interior half ball their
literal weak gradients satisfy one actual essential bound chosen before
all epsilon in (0,1] and L>=1. No regularized unknown is assumed smooth.
No original cap-limit, C1 or boundary gradient conclusion is asserted.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace WeakProblem
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem exists_original_data_capped_uniform_interior_gradient {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {V : Set (Space n)} (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVΩ : closure V ⊆ D.carrier) (z : Space n) (R : ℝ) (hR : 0 < R) (hRV : closedBall z R ⊆ V) :
    ∃ (G : WkpSpaceOn n 1 2 (D.carrier : Set (Space n))) (E N : ℝ), 0 ≤ E ∧ 0 < N ∧
      (wkpBaseCoordinateCLM G : Space n → ℝ) =ᵐ[domainMeasure n D.carrier] f ∧
      (wkpGradientCLM G : Space n → Space n) =ᵐ[domainMeasure n D.carrier] gradient f ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ L : ℝ, 1 ≤ L →
        ∃ U : WkpSpaceOn n 1 2 (D.carrier : Set (Space n)),
          U - G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := (D.carrier : Set (Space n))) ∧
          (∀ T : Wkp0SpaceOn n 1 2 (D.carrier : Set (Space n)),
            Integrable (nativeCappedFluxPair p γ ε L U T) (domainMeasure n D.carrier) ∧
            (∫ x, nativeCappedFluxPair p γ ε L U T x ∂domainMeasure n D.carrier) = 0) ∧
          Integrable (nativeCappedRelativeSize p ε L U) (domainMeasure n D.carrier) ∧
          (∫ x, nativeCappedRelativeSize p ε L U x ∂domainMeasure n D.carrier) ≤ E ∧
          (∀ᵐ x ∂volume.restrict (ball z (R / 2)), ‖wkpGradientCLM U x‖ ≤ N) := by
  obtain ⟨G, E, hE, hbase, hgrad, hfamily⟩ :=
    exists_original_data_uniform_capped_weak_Dirichlet_energy D hn p hp γ hγ f hf
  obtain ⟨b, O, _, _, _, hb, hbc, hKO, hmatch, _, _, _, _⟩ := exists_original_weight_global_log_bounds D γ hγ
  have hγeq : (fun x => Real.exp (b x)) =ᵐ[domainMeasure n D.carrier] γ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hmatch x (hKO (subset_closure hx))
  obtain ⟨C, hC, hcap⟩ := exists_uniform_capped_weak_gradient_bound_of_energy
    (by omega : 0 < n) D.carrier.isOpen D.bounded hV hVc hVΩ p hp b hb hbc z R hR hRV
  let N := (2 : ℝ) ^ (1 / 2 : ℝ) * (C * ((domainMeasure n V).real univ + 1 + E)) ^
    ((2 * cappedIterationBaseExponent p)⁻¹)
  have hβ := cappedIterationBaseExponent_pos p hp
  have hμ : 0 ≤ (domainMeasure n V).real univ := ENNReal.toReal_nonneg
  have hN : 0 < N := by
    dsimp [N]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (mul_pos hC (by linarith)) _)
  refine ⟨G, E, N, hE, hN, hbase, hgrad, ?_⟩
  intro ε hε hε1 L hL
  obtain ⟨U, htrace, hweak, hsize, hbudget⟩ := hfamily ε hε hε1 L hL
  have hweakb (T : Wkp0SpaceOn n 1 2 (D.carrier : Set (Space n))) :
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U T) (domainMeasure n D.carrier) ∧
      (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U T x ∂domainMeasure n D.carrier) = 0 := by
    obtain ⟨hi, hz⟩ := hweak T
    have heq : nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U T =ᵐ[domainMeasure n D.carrier]
        nativeCappedFluxPair p γ ε L U T := by
      filter_upwards [hγeq] with x hx
      unfold nativeCappedFluxPair
      simp only [hx]
    exact ⟨hi.congr heq.symm, (integral_congr_ae heq).trans hz⟩
  exact ⟨U, htrace, hweak, hsize, hbudget, hcap E hE ε hε hε1 L hL U hweakb hbudget⟩


end WeightedCalderon.CriticalRegularity
