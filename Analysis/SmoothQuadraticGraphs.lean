module

public import SmoothBallQuadraticComposition

/-!
# Canonical smooth quadratic reaction graphs and uniqueness of vector bases

Every output component is an actual smooth compact reaction, embedded in
the genuine whole-space Sobolev graph. Equal vector base functions imply
equal graphs by uniqueness of every scalar weak derivative.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff Distributions

noncomputable section

variable {n l r m : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem wholeVectorHs_ext_of_base_ae (U V : WholeVectorHs n r m)
    (h : wholeVectorBase U =ᵐ[volume] wholeVectorBase V) : U = V := by
  apply PiLp.ext
  intro a
  apply wkpBaseCoordinateCLM_injective isOpen_univ
  apply Lp.ext
  simp only [domainMeasure,Measure.restrict_univ]
  exact h.mono (fun x hx => congrArg (fun y : ℝ^r => y a) hx)

theorem wholeVectorBase_sub_ae (U V : WholeVectorHs n r m) :
    wholeVectorBase (U-V) =ᵐ[volume] wholeVectorBase U-wholeVectorBase V := by
  have hi : ∀ a : Fin r, ∀ᵐ x ∂volume,
      wkpBaseCoordinateCLM ((U-V).ofLp a) x =
        wkpBaseCoordinateCLM (U.ofLp a) x-wkpBaseCoordinateCLM (V.ofLp a) x := by
    intro a
    simpa only [map_sub,domainMeasure,Measure.restrict_univ] using!
      Lp.coeFn_sub (wkpBaseCoordinateCLM (U.ofLp a)) (wkpBaseCoordinateCLM (V.ofLp a))
  filter_upwards [ae_all_iff.mpr hi] with x hx
  exact PiLp.ext (fun a => hx a)

theorem smoothQuadraticReaction_contDiff
    (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ)
    (hC : ∀ i j, ContDiff ℝ ∞ (C i j)) (f : Fin l → CompactScalar n) :
    ContDiff ℝ ∞ (fun x => quadraticScalarReaction C x (smoothVectorValue f x)) :=
  (quadraticScalarReaction_contDiff C hC).comp
    (contDiff_id.prodMk (smoothVectorValue_contDiff f))

theorem smoothQuadraticReaction_hasCompactSupport
    (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ)
    (f : Fin l → CompactScalar n) :
    HasCompactSupport (fun x => quadraticScalarReaction C x (smoothVectorValue f x)) := by
  have hs : Function.support (fun x => quadraticScalarReaction C x (smoothVectorValue f x)) ⊆
      tsupport (smoothVectorValue f) := by
    intro x hx
    by_contra hout
    have hz : smoothVectorValue f x = 0 := image_eq_zero_of_notMem_tsupport hout
    exact hx (by simp [hz,quadraticScalarReaction])
  exact (smoothVectorValue_hasCompactSupport f).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal hs (isClosed_tsupport _))

def smoothQuadraticReactionTest
    (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ)
    (hC : ∀ i j, ContDiff ℝ ∞ (C i j)) (f : Fin l → CompactScalar n) :
    CompactScalar n :=
  ⟨fun x => quadraticScalarReaction C x (smoothVectorValue f x),
    smoothQuadraticReaction_contDiff C hC f, smoothQuadraticReaction_hasCompactSupport C f,
    fun _ _ => mem_univ _⟩

def smoothVectorQuadraticGraph (m : ℕ)
    (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ^r)
    (hC : ∀ i j, ContDiff ℝ ∞ (C i j)) (f : Fin l → CompactScalar n) :
    WholeVectorHs n r m :=
  smoothVectorSobolev m (fun a => smoothQuadraticReactionTest
    (fun i j p => C i j p a)
    (fun i j => (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp (hC i j)) f)

theorem smoothVectorQuadraticGraph_base_ae (m : ℕ)
    (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ^r)
    (hC : ∀ i j, ContDiff ℝ ∞ (C i j)) (f : Fin l → CompactScalar n) :
    wholeVectorBase (smoothVectorQuadraticGraph m C hC f) =ᵐ[volume]
      (fun x => vectorQuadraticReaction C x (smoothVectorValue f x)) := by
  have hi (a : Fin r) :
      ∀ᵐ x ∂volume, wkpBaseCoordinateCLM
        ((smoothVectorQuadraticGraph m C hC f).ofLp a) x =
        quadraticScalarReaction (fun i j p => C i j p a) x (smoothVectorValue f x) := by
    simpa only [smoothVectorQuadraticGraph,smoothVectorSobolev,smoothQuadraticReactionTest,
      domainMeasure,Measure.restrict_univ,baseIndex_toList,PDE.iteratedPartialDeriv] using!
        globalTestFunctionToWkpOn_coordinate_ae
          (n := n) (k := m) (p := (2 : ℝ≥0∞)) (Ω := univ)
          (smoothQuadraticReactionTest (fun i j p => C i j p a)
            (fun i j => (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp (hC i j)) f)
          (baseIndex n m)
  filter_upwards [ae_all_iff.mpr hi] with x hx
  apply PiLp.ext
  intro a
  exact (hx a).trans (vectorQuadraticReaction_apply C x (smoothVectorValue f x) a).symm


end

end WeightedCalderon.Nonlinear
