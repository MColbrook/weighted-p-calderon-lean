module

public import JointFluxCentering

/-! One ACTUAL position window before every joint flux and state radius.
Compact containment chooses a larger fixed compact set first. Each true
compact localization then agrees on that larger compact set, so its
whole interior is a COMMON window independent of the flux, cap or state
radius. Only the global Lipschitz map/constant may depend on the flux
and radius. No regularization-uniform global Lipschitz or coefficient
bound is inferred. Reuse attributed compact-between and actual centered
joint localization. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem exists_actual_uniform_joint_flux_localization_window
    {E G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (K O : Set E) (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ V : Set E,IsOpen V ∧ K ⊆ V ∧ V ⊆ O ∧
      ∀ (T : E×G → H),ContDiffOn ℝ 1 T (O ×ˢ (univ : Set G)) → ∀ R : ℝ,
        ∃ (J : E×G → H) (C : ℝ≥0),ContDiff ℝ 1 J ∧ HasCompactSupport J ∧
          LipschitzWith C J ∧ J 0=0 ∧
          (∀ y ∈ V,∀ z : G,‖z‖ ≤ R → J (y,z)=T (y,z)-T (0,0)) ∧
          (∀ y ∈ V,∀ z : G,‖z‖ < R → fderiv ℝ J (y,z)=fderiv ℝ T (y,z)) := by
  obtain ⟨L,hLc,hKL,hLO⟩ := exists_compact_between hK hO hKO
  refine ⟨interior L,isOpen_interior,hKL,(fun x hx => hLO (interior_subset hx)),?_⟩
  intro T hT R
  obtain ⟨U,J,C,_hU,hLU,_hUO,hJ,hJc,hLip,hJ0,heq,hderiv⟩ :=
    exists_actual_centered_joint_flux_localization L O hLc hO hLO T hT R
  refine ⟨J,C,hJ,hJc,hLip,hJ0,?_,?_⟩
  · intro y hy z hz
    exact heq y (hLU (interior_subset hy)) z hz
  · intro y hy z hz
    exact hderiv y (hLU (interior_subset hy)) z hz

end WeightedCalderon.CriticalRegularity
