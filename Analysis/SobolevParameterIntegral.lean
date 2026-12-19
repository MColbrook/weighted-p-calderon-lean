module

public import CompactSupportLpIntegration
public import CoefficientProductSupport

/-!
# Genuine Hm graph of a smooth compact parameter integral

Spatial differentiation and integration commute exactly. The L2 bound
on every actual integrand row passes through the [0,1] integral with
constant one; the finite Hilbert graph assembly is then explicit.
No Sobolev-valued integral or desired Sobolev estimate is an assumption.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Parametric
open scoped ENNReal Sobolev ContDiff Interval

noncomputable section

variable {n : ℕ}

theorem spatialTimeWord_zero_outside_compact
    (F : (ℝ^n) × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (K : Set (ℝ^n)) (hK : IsCompact K)
    (hz : ∀ t : ℝ, ∀ x ∉ K, F (x,t) = 0)
    (α : List (Fin n)) (t : ℝ) (x : ℝ^n) (hx : x ∉ K) :
    spatialTimeWord α F (x,t) = 0 := by
  have hs : Function.support (fun Y => F (Y,t)) ⊆ K := by
    intro Y hY
    by_contra hYK
    exact hY (hz t Y hYK)
  have ht : tsupport (fun Y => F (Y,t)) ⊆ K := closure_minimal hs hK.isClosed
  have hd : tsupport (PDE.iteratedPartialDeriv α (fun Y => F (Y,t))) ⊆ K :=
    (PDE.tsupport_iteratedPartialDeriv_subset α _).trans ht
  have he : PDE.iteratedPartialDeriv α (fun Y => F (Y,t)) x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hh => hx (hd hh))
  exact (congrFun (spatialTimeWord_slice F hF α t) x).symm.trans he

theorem intervalIntegral_common_compact_support
    (F : (ℝ^n) × ℝ → ℝ) (K : Set (ℝ^n)) (hK : IsCompact K)
    (hz : ∀ t : ℝ, ∀ x ∉ K, F (x,t) = 0) :
    HasCompactSupport (fun x => ∫ t in (0 : ℝ)..1, F (x,t)) := by
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hxK
  apply hx
  have heq : (fun t => F (x,t)) = 0 := funext (fun t => hz t x hxK)
  change (∫ t in (0 : ℝ)..1, (fun t => F (x,t)) t) = 0
  rw [heq]
  change (∫ t in (0 : ℝ)..1, (0 : ℝ)) = 0
  exact intervalIntegral.integral_zero

theorem exists_actualSobolev_intervalIntegral_bound
    (m : ℕ) (F : (ℝ^n) × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (K : Set (ℝ^n)) (hK : IsCompact K)
    (hz : ∀ t : ℝ, ∀ x ∉ K, F (x,t) = 0)
    (B : ℝ) (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ α : List (Fin n), α.length ≤ m →
      lpNorm (PDE.iteratedPartialDeriv α (fun Y => F (Y,t))) 2 volume ≤ B) :
    ∃ U : WkpSpaceOn n m 2 univ,
      (∀ d : DerivIndex n m, (wkpCoordinateCLM d U : ℝ^n → ℝ) =ᵐ[volume]
        PDE.iteratedPartialDeriv d.toList (fun x => ∫ t in (0 : ℝ)..1, F (x,t))) ∧
      ‖U‖ ≤ (Fintype.card (DerivIndex n m) : ℝ) * B := by
  let g : ℝ^n → ℝ := fun x => ∫ t in (0 : ℝ)..1, F (x,t)
  have hg : ContDiff ℝ ∞ g := contDiff_intervalIntegral F hF 0 1
  have hc : HasCompactSupport g := intervalIntegral_common_compact_support F K hK hz
  have hrow (α : List (Fin n)) (hα : α.length ≤ m) :
      MemLp (PDE.iteratedPartialDeriv α g) 2 volume ∧
        lpNorm (PDE.iteratedPartialDeriv α g) 2 volume ≤ B := by
    change MemLp (PDE.iteratedPartialDeriv α (fun x => ∫ t in (0 : ℝ)..1, F (x,t))) 2 volume ∧ _
    rw [iteratedPartialDeriv_intervalIntegral_spatial F hF 0 1 α]
    apply memLp_intervalIntegral_common_compact_and_norm_bound
      (spatialTimeWord α F) (spatialTimeWord_contDiff F hF α) K hK
      (fun t x hx => spatialTimeWord_zero_outside_compact F hF K hK hz α t x hx) B
    intro t ht
    rw [← spatialTimeWord_slice F hF α t]
    exact hbound t ht α hα
  let U := mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ) g hg hc
  refine ⟨U, ?_, ?_⟩
  · intro d
    simpa only [domainMeasure, Measure.restrict_univ] using!
      mkWkpSpaceOnOfContDiff_apply_ae (k := m) (p := 2) (Ω := univ) g hg hc d
  · exact actual_smooth_sobolev_norm_le_card_mul_row_bound m g hg hc B
      (fun α hα => (hrow α hα).2)


end

end WeightedCalderon.Nonlinear
