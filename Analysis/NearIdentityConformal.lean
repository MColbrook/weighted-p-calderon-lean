module

public import ConformalPiolaLocal
public import SmoothFluxMean
public import PositiveMapMetric
public import Proof.CalderonN.ChartUniqueContinuation

/-!
# Actual scalar unique continuation eliminates a near-identity conformal map

For each coordinate separately, Piola gives its actual n-flux equation.
The true segment integral of DJ_n is smooth, symmetric and positive because
the entire segment stays away from zero. The literal FTC identity makes the
coordinate displacement harmonic for its constructed conductivity metric;
the actual scalar Carleman theorem then continues its known zero overlap.
No n-harmonicity, mean equation, ellipticity or UCP conclusion is assumed.
The displayed derivative-nearness and orientation hypotheses will be
obtained from continuity at a closure point of a known identity overlap.
Author: Codex AI; all reused proofs retain their
Mathlib, PDEAtlas and OpenAICalderon attribution in the imported modules.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Matrix Gradient ContDiff Topology

variable {n : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false

theorem fluxSegment_norm_lower_of_unit_close {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e v : E) (he : ‖e‖ = 1) (hv : ‖v-e‖ < 1 / 2)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1 / 4 < ‖fluxSegment e v t‖ := by
  have htbound : ‖t • (v-e)‖ ≤ ‖v-e‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have htri : ‖e‖ ≤ ‖fluxSegment e v t‖ + ‖t • (v-e)‖ := by
    have heq : e = fluxSegment e v t - t • (v-e) := by unfold fluxSegment; abel
    calc
      _ = ‖fluxSegment e v t - t • (v-e)‖ := congrArg norm heq
      _ ≤ _ := norm_sub_le _ _
  rw [he] at htri
  linarith

set_option maxHeartbeats 2000000 in
theorem conformal_eqOn_id_of_close_rows_and_overlap (hn : 2 < n)
    (U : Set (Space n)) (hU : IsOpen U) (hconn : IsConnected U)
    (F : Space n → Space n) (hF : ContDiffOn ℝ ∞ F U)
    (hconf : ∀ x ∈ U, ∃ scale : ℝ, 0 < scale ∧
      CalderonN.coordinateJacobian F x * (CalderonN.coordinateJacobian F x)ᵀ =
        scale ^ 2 • (1 : CalderonN.Mat n))
    (hdet : ∀ x ∈ U, 0 < (CalderonN.coordinateJacobian F x).det)
    (hclose : ∀ x ∈ U, ∀ j : Fin n, ‖coordinateRow F j x - CalderonN.axis j‖ < 1 / 2)
    (O : Set (Space n)) (hO : IsOpen O) (hOne : O.Nonempty) (hOU : O ⊆ U)
    (hknown : EqOn F id O) : EqOn F id U := by
  have hp : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hzero (j : Fin n) : EqOn (fun x ↦ F x j-x j) 0 U := by
    have hv := coordinateRow_contDiffOn U hU F hF j
    have hsegment (x : Space n) (hx : x ∈ U) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        1 / 4 < ‖fluxSegment (CalderonN.axis j) (coordinateRow F j x) t‖ :=
      fluxSegment_norm_lower_of_unit_close _ _ (by simp [CalderonN.axis]) (hclose x hx j) t ht
    obtain ⟨M,hM,hSym,hPos,hIdentity⟩ := exists_smooth_positive_flux_mean
      U hU (n : ℝ) hp (1/4) (by norm_num) (CalderonN.axis j) (coordinateRow F j) hv hsegment
    let f : Space n → ℝ := fun x ↦ F x j-x j
    have hf : ContDiffOn ℝ ∞ f U :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hF).sub
        (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn
    have hDiv (x : Space n) (hx : x ∈ U) :
        CalderonN.coordinateFluxDivergence (fun y ↦ M y (gradient f y)) x = 0 := by
      have he : (fun y ↦ M y (gradient f y)) =ᶠ[𝓝 x]
          (fun y ↦ flux (n : ℝ) 1 (coordinateRow F j y) - flux (n : ℝ) 1 (CalderonN.axis j)) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        have hd := (hF.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
        dsimp only [f]
        rw [gradient_coordinate_displacement F y j hd]
        exact hIdentity y hy
      rw [CalderonN.coordinateFluxDivergence_congr_germ he]
      simpa only [CalderonN.coordinateFluxDivergence,CalderonN.coordDeriv,
        PiLp.sub_apply,fderiv_sub_const] using
        (conformal_coordinate_flux_divergence_of_contDiffOn U hU F hF hconf hdet x hx j)
    obtain ⟨hg,hH⟩ := harmonic_of_smooth_positive_map_divergence hn U hU M hM hSym hPos f hf hDiv
    apply CalderonN.harmonic_eq_zero_of_eqOn_open hU hconn hO hOne hOU hg hH
    intro x hx
    change F x j-x j = 0
    rw [hknown hx]
    exact sub_self _
  intro x hx
  ext j
  exact sub_eq_zero.mp (hzero j hx)

end WeightedCalderon.ConductivityMetric
