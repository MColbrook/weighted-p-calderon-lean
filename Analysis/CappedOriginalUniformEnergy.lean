module

public import CappedSmoothDatum

/-!
# Original-data capped Dirichlet family with a uniform initial relative energy

Inputs are only the source smooth bounded domain, arbitrary real p>1,
weight smooth and positive near the closed domain, and ambient smooth
boundary datum. The actual native prescribed H1 graph, compact logarithm
extension, weak Dirichlet solutions and the initial relative-energy budget
are constructed. The original coefficient is retained in the literal PDE.
This does not identify a limit PDE or prove gradient continuity.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace WeakProblem
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem exists_original_data_uniform_capped_weak_Dirichlet_energy {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ (G : WkpSpaceOn n 1 2 (D.carrier : Set (Space n))) (E : ℝ), 0 ≤ E ∧
      (wkpBaseCoordinateCLM G : Space n → ℝ) =ᵐ[domainMeasure n D.carrier] f ∧
      (wkpGradientCLM G : Space n → Space n) =ᵐ[domainMeasure n D.carrier] gradient f ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ L : ℝ, 1 ≤ L →
        ∃ U : WkpSpaceOn n 1 2 (D.carrier : Set (Space n)),
          U - G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := (D.carrier : Set (Space n))) ∧
          (∀ V : Wkp0SpaceOn n 1 2 (D.carrier : Set (Space n)),
            Integrable (nativeCappedFluxPair p γ ε L U V) (domainMeasure n D.carrier) ∧
            (∫ x, nativeCappedFluxPair p γ ε L U V x ∂domainMeasure n D.carrier) = 0) ∧
          Integrable (nativeCappedRelativeSize p ε L U) (domainMeasure n D.carrier) ∧
          (∫ x, nativeCappedRelativeSize p ε L U x ∂domainMeasure n D.carrier) ≤ E := by
  obtain ⟨G, B, hB, hbase, hgrad, hG⟩ :=
    exists_native_H1_smooth_prescribed_datum D.carrier.isOpen D.bounded f hf
  obtain ⟨b, V, c, C, _, hb, hbc, hKV, hmatch, hc, hC, _, hbound⟩ :=
    exists_original_weight_global_log_bounds D γ hγ
  let γ0 : Space n → ℝ := fun x => Real.exp (b x)
  have hγ0 : Measurable γ0 := hb.exp.continuous.measurable
  have hγeq : γ0 =ᵐ[domainMeasure n D.carrier] γ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hmatch x (hKV (subset_closure hx))
  obtain ⟨E, hE, hfamily⟩ := exists_uniform_capped_weak_Dirichlet_relative_energy
    (by omega : 0 < n) D.bounded p hp γ0 hγ0 c C hc hC.le
    (Eventually.of_forall fun x => (hbound x).1)
    (Eventually.of_forall fun x => (hbound x).2.1) G B hB hG
  refine ⟨G, E, hE, hbase, hgrad, ?_⟩
  intro ε hε hε1 L hL
  obtain ⟨U, htrace, hweak, hsize, hbudget⟩ := hfamily ε hε hε1 L hL
  refine ⟨U, htrace, ?_, hsize, hbudget⟩
  intro T
  obtain ⟨hi, hz⟩ := hweak T
  have heq : nativeCappedFluxPair p γ0 ε L U T =ᵐ[domainMeasure n D.carrier]
      nativeCappedFluxPair p γ ε L U T := by
    filter_upwards [hγeq] with x hx
    unfold nativeCappedFluxPair
    rw [hx]
  exact ⟨hi.congr heq, (integral_congr_ae heq).symm.trans hz⟩


end WeightedCalderon.CriticalRegularity
