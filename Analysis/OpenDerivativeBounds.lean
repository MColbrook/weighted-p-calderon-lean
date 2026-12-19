module

public import SlowInverseFamily
public import ScaledPhaseCalculus

/-!
# Actual derivative bounds on open parameter strips

All derivatives are actual ambient Frechet derivatives. Openness is used
to differentiate C-infinity functions on the strip, and compact tubes
provide uniform bounds for each prescribed finite order.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set
open scoped ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

section Vector

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

def slowDirectionalPartial (i : ι) (F : EuclideanSpace ℝ ι × ℝ → G)
    (z : EuclideanSpace ℝ ι × ℝ) : G :=
  fderiv ℝ F z (EuclideanSpace.basisFun ι ℝ i, 0)

def iteratedSlowPartial (F : EuclideanSpace ℝ ι × ℝ → G) : List ι → EuclideanSpace ℝ ι × ℝ → G
  | [] => F
  | i :: is => slowDirectionalPartial i (iteratedSlowPartial F is)

theorem slowDirectionalPartial_contDiffOn (U : Set (EuclideanSpace ℝ ι × ℝ)) (hU : IsOpen U)
    (F : EuclideanSpace ℝ ι × ℝ → G) (hF : ContDiffOn ℝ ∞ F U) (i : ι) :
    ContDiffOn ℝ ∞ (slowDirectionalPartial i F) U :=
  (hF.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem iteratedSlowPartial_contDiffOn (U : Set (EuclideanSpace ℝ ι × ℝ)) (hU : IsOpen U)
    (F : EuclideanSpace ℝ ι × ℝ → G) (hF : ContDiffOn ℝ ∞ F U) (is : List ι) :
    ContDiffOn ℝ ∞ (iteratedSlowPartial F is) U := by
  induction is with
  | nil => exact hF
  | cons i is ih => exact slowDirectionalPartial_contDiffOn U hU _ ih i

theorem iteratedSlowPartial_uniform_compact_bound (ρ δ : ℝ) (hδ : δ < ρ)
    (K : Set (EuclideanSpace ℝ ι)) (hK : IsCompact K)
    (F : EuclideanSpace ℝ ι × ℝ → G) (hF : ContDiffOn ℝ ∞ F {z | |z.2| < ρ}) (is : List ι) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ h : ℝ, |h| ≤ δ → ‖iteratedSlowPartial F is (x, h)‖ ≤ B := by
  have hU : IsOpen {z : EuclideanSpace ℝ ι × ℝ | |z.2| < ρ} := isOpen_lt continuous_snd.abs continuous_const
  have hsub : K ×ˢ Icc (-δ) δ ⊆ {z : EuclideanSpace ℝ ι × ℝ | |z.2| < ρ} := by
    intro z hz
    exact lt_of_le_of_lt (abs_le.mpr hz.2) hδ
  have hcont := (iteratedSlowPartial_contDiffOn _ hU F hF is).continuousOn.mono hsub
  obtain ⟨B, hB⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨max 0 B, le_max_left _ _, fun x hx h hh => ?_⟩
  exact (hB (x, h) ⟨hx, abs_le.mp hh⟩).trans (le_max_right _ _)

end Vector

theorem contDiff_slice_of_strip (ρ h : ℝ) (hh : |h| < ρ)
    (F : EuclideanSpace ℝ ι × ℝ → ℝ) (hF : ContDiffOn ℝ ∞ F {z | |z.2| < ρ}) :
    ContDiff ℝ ∞ (fun x => F (x, h)) := by
  have hU : IsOpen {z : EuclideanSpace ℝ ι × ℝ | |z.2| < ρ} := isOpen_lt continuous_snd.abs continuous_const
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hAt : ContDiffAt ℝ ∞ F (x, h) := hF.contDiffAt (hU.mem_nhds hh)
  convert! hAt.comp x (contDiffAt_id.prodMk contDiffAt_const) using 1

theorem iteratedSlowPartial_eq_iteratedCoordinateDerivative (ρ h : ℝ) (hh : |h| < ρ)
    (F : EuclideanSpace ℝ ι × ℝ → ℝ) (hF : ContDiffOn ℝ ∞ F {z | |z.2| < ρ})
    (is : List ι) (x : EuclideanSpace ℝ ι) :
    iteratedSlowPartial F is (x, h) = iteratedCoordinateDerivative is (fun y => F (y, h)) x := by
  have hU : IsOpen {z : EuclideanSpace ℝ ι × ℝ | |z.2| < ρ} := isOpen_lt continuous_snd.abs continuous_const
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    have hFi := iteratedSlowPartial_contDiffOn _ hU F hF is
    have hDiff : DifferentiableAt ℝ (iteratedSlowPartial F is) (x, h) :=
      (hFi.contDiffAt (hU.mem_nhds hh)).differentiableAt (by simp)
    have hfun : (fun y => iteratedSlowPartial F is (y, h)) =
        iteratedCoordinateDerivative is (fun y => F (y, h)) := funext ih
    have hcoord : coordinateDerivative i (fun y => iteratedSlowPartial F is (y, h)) x =
        slowDirectionalPartial i (iteratedSlowPartial F is) (x, h) := by
      unfold coordinateDerivative slowDirectionalPartial
      rw [(hasFDerivAt_slowSlice _ x h hDiff).fderiv]
      rfl
    change slowDirectionalPartial i (iteratedSlowPartial F is) (x, h) = _
    rw [← hcoord, hfun]
    rfl

end

end WeightedCalderon.Profile
