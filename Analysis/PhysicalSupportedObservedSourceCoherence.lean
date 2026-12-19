module
public import PhysicalRegularInteriorReadout
/-! A supported physical load sees only genuine local observations.
The full coupled energy is unchanged. Equality of local L2 readouts and actual
zero forcing outside the room derive equality of the SAME entire pair state.
No source-state or PDE identification is assumed. Codex AI;
actual L2 integrals, restricted-measure AE facts and full-energy uniqueness reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ExteriorHilbert
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type*} [MeasurableSpace A] {μ : Measure A}

theorem inner_eq_of_local_readout_and_supported_load
    (W : Set A) (hW : MeasurableSet W) (F R S : Lp ℝ 2 μ)
    (hRead : (R : A → ℝ)=ᵐ[μ.restrict W] (S : A → ℝ))
    (hZero : ∀ᵐ x ∂μ,x∉W → F x=0) :
    ⟪F,R⟫_ℝ=⟪F,S⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  have hConditional := (ae_restrict_iff' hW).mp hRead
  apply integral_congr_ae
  filter_upwards [hConditional,hZero] with x hr hz
  by_cases hx : x∈W
  · rw [hr hx]
  · simp only [hz hx,inner_zero_left]

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem fullPairObservedSource_eq_of_supported_local_readouts
    (B : X→L[ℝ] X→L[ℝ] ℝ) (M : Submodule ℝ Y) [CompleteSpace M]
    (L : X→L[ℝ] Y)
    (R S : (X×M)→L[ℝ] Lp ℝ 2 μ) (hB : IsCoercive B)
    (F : Lp ℝ 2 μ) (W : Set A) (hW : MeasurableSet W)
    (hRead : ∀ t : X×M,(R t : A → ℝ)=ᵐ[μ.restrict W] (S t : A → ℝ))
    (hZero : ∀ᵐ x ∂μ,x∉W → F x=0) :
    fullPairObservedSource B M L R hB F =
      fullPairObservedSource B M L S hB F := by
  apply fullPairObservedSource_eq_of_load_pairings B M L R S hB F F
  intro t
  exact inner_eq_of_local_readout_and_supported_load W hW F (R t) (S t)
    (hRead t) hZero

end WeightedCalderon.ExteriorHilbert
