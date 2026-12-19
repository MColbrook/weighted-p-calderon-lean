module

public import SmoothQuadraticPath
public import ActualSmoothGraphRows

/-!
# Convert constructed directional graphs into the actual quadratic difference

This is the integration step of the smooth argument. Its directional
graph bound is supplied by the separate complete tensor estimate;
the input Sobolev norm interpolation is discharged separately.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff Distributions Interval

noncomputable section

variable {n l : ℕ} [NeZero n]

theorem exists_actualSobolev_quadratic_difference_of_path_graphs
    (m : ℕ) (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ)
    (hC : ∀ i j, ContDiff ℝ ∞ (C i j))
    (f g : Fin l → CompactScalar n) (B : ℝ)
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1, ∃ U : WkpSpaceOn n m 2 univ,
      (wkpBaseCoordinateCLM U : ℝ^n → ℝ) =ᵐ[volume]
        (fun x => smoothQuadraticPath C f g (x,t)) ∧ ‖U‖ ≤ B) :
    ∃ U : WkpSpaceOn n m 2 univ,
      (wkpBaseCoordinateCLM U : ℝ^n → ℝ) =ᵐ[volume]
        (fun x => quadraticScalarReaction C x (smoothVectorValue f x) -
          quadraticScalarReaction C x (smoothVectorValue g x)) ∧
      ‖U‖ ≤ (Fintype.card (DerivIndex n m) : ℝ) * B := by
  let K := smoothQuadraticCommonSupport f g
  have hK : IsCompact K := smoothQuadraticCommonSupport_compact f g
  have hF := smoothQuadraticPath_contDiff C hC f g
  have hzero : ∀ t : ℝ, ∀ x ∉ K, smoothQuadraticPath C f g (x,t) = 0 :=
    fun t x hx => smoothQuadraticPath_zero_outside C f g t x hx
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (α : List (Fin n)) (hα : α.length ≤ m) :
      lpNorm (PDE.iteratedPartialDeriv α (fun x => smoothQuadraticPath C f g (x,t))) 2 volume ≤ B := by
    obtain ⟨U,hbase,hn⟩ := hpath t ht
    have hc : HasCompactSupport (fun x => smoothQuadraticPath C f g (x,t)) := by
      apply hK.of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ hK.isClosed
      intro x hx
      by_contra hxK
      exact hx (hzero t x hxK)
    have hf : ContDiff ℝ ∞ (fun x => smoothQuadraticPath C f g (x,t)) :=
      hF.comp (contDiff_id.prodMk contDiff_const)
    exact (lpNorm_smooth_row_le_actual_sobolev_graph_norm _ hf hc U hbase α hα).trans hn
  obtain ⟨U,hr,hn⟩ := exists_actualSobolev_intervalIntegral_bound
    m (smoothQuadraticPath C f g) hF K hK hzero B hbound
  refine ⟨U,?_,hn⟩
  have hb : (wkpBaseCoordinateCLM U : ℝ^n → ℝ) =ᵐ[volume]
      (fun x => ∫ t in (0 : ℝ)..1, smoothQuadraticPath C f g (x,t)) := by
    simpa only [baseIndex_toList, PDE.iteratedPartialDeriv] using! hr (baseIndex n m)
  filter_upwards [hb] with x hx
  exact hx.trans (smoothQuadraticPath_difference C hC f g x).symm


end

end WeightedCalderon.Nonlinear
