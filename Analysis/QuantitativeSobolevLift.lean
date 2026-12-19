module

public import PDE.Analysis.Normed.Operator.InjectiveLift
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
public import PDE.Spaces.Sobolev.GraphSpace.Topology.Completeness

/-!
# Quantitative lift of an actual L2 operator to a Sobolev graph

PDEAtlas's injective Banach-space lift (PDEAtlas Team, Apache-2.0,
commit 5667695a5658fd715b2b0066e961f33fe056b258) gives the actual
bounded linear map. Uniqueness of weak derivatives transfers a displayed
regularity bound to its operator norm. A regularity theorem must still
supply the graph and bound for every input; neither is assumed implicitly.
-/

@[expose] public section

namespace WeightedCalderon.SobolevLift

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {n m : ℕ} {Ω : Set (ℝ^n)}

theorem exists_quantitativeSobolevLift (hΩ : IsOpen Ω)
    (T : E →L[ℝ] DerivLp n 2 Ω) (C : ℝ) (hC : 0 ≤ C)
    (hreg : ∀ f : E, ∃ U : W^{m,2}(Ω),
      wkpBaseCoordinateCLM U = T f ∧ ‖U‖ ≤ C * ‖f‖) :
    ∃ R : E →L[ℝ] W^{m,2}(Ω),
      wkpBaseCoordinateCLM.comp R = T ∧ ‖R‖ ≤ C := by
  obtain ⟨R, hR⟩ := ContinuousLinearMap.exists_lift_of_injective
    (wkpBaseCoordinateCLM (m := m) (p := 2) (Ω := Ω)) T
    (wkpBaseCoordinateCLM_injective hΩ)
    (fun f => by obtain ⟨U, hU, _⟩ := hreg f; exact ⟨U, hU⟩)
  refine ⟨R, hR, R.opNorm_le_bound hC ?_⟩
  intro f
  obtain ⟨U, hU, hUnorm⟩ := hreg f
  have he : R f = U := wkpBaseCoordinateCLM_injective hΩ (by
    calc
      wkpBaseCoordinateCLM (R f) = T f := DFunLike.congr_fun hR f
      _ = wkpBaseCoordinateCLM U := hU.symm)
  rw [he]
  exact hUnorm

def quantitativeSobolevLift (hΩ : IsOpen Ω)
    (T : E →L[ℝ] DerivLp n 2 Ω) (C : ℝ) (hC : 0 ≤ C)
    (hreg : ∀ f : E, ∃ U : W^{m,2}(Ω),
      wkpBaseCoordinateCLM U = T f ∧ ‖U‖ ≤ C * ‖f‖) :
    E →L[ℝ] W^{m,2}(Ω) :=
  (exists_quantitativeSobolevLift hΩ T C hC hreg).choose

theorem quantitativeSobolevLift_base (hΩ : IsOpen Ω)
    (T : E →L[ℝ] DerivLp n 2 Ω) (C : ℝ) (hC : 0 ≤ C)
    (hreg : ∀ f : E, ∃ U : W^{m,2}(Ω),
      wkpBaseCoordinateCLM U = T f ∧ ‖U‖ ≤ C * ‖f‖) (f : E) :
    wkpBaseCoordinateCLM (quantitativeSobolevLift hΩ T C hC hreg f) = T f :=
  DFunLike.congr_fun
    (exists_quantitativeSobolevLift hΩ T C hC hreg).choose_spec.1 f

theorem quantitativeSobolevLift_opNorm (hΩ : IsOpen Ω)
    (T : E →L[ℝ] DerivLp n 2 Ω) (C : ℝ) (hC : 0 ≤ C)
    (hreg : ∀ f : E, ∃ U : W^{m,2}(Ω),
      wkpBaseCoordinateCLM U = T f ∧ ‖U‖ ≤ C * ‖f‖) :
    ‖quantitativeSobolevLift hΩ T C hC hreg‖ ≤ C :=
  (exists_quantitativeSobolevLift hΩ T C hC hreg).choose_spec.2

theorem quantitativeSobolevLift_norm (hΩ : IsOpen Ω)
    (T : E →L[ℝ] DerivLp n 2 Ω) (C : ℝ) (hC : 0 ≤ C)
    (hreg : ∀ f : E, ∃ U : W^{m,2}(Ω),
      wkpBaseCoordinateCLM U = T f ∧ ‖U‖ ≤ C * ‖f‖) (f : E) :
    ‖quantitativeSobolevLift hΩ T C hC hreg f‖ ≤ C * ‖f‖ :=
  ((quantitativeSobolevLift hΩ T C hC hreg).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right
      (quantitativeSobolevLift_opNorm hΩ T C hC hreg) (norm_nonneg f))


end

end WeightedCalderon.SobolevLift
