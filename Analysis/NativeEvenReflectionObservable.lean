module

public import NativeEvenReflectionCalculus

/-! Actual observable identities for the genuine even H1 reflection.
An observable even in the first-row variable has exactly the original upper
value and its reflected lower value. The real boundary is null, and boundary
balls are preserved. The integral identity has the literal factor TWO.
No equation, ellipticity, regularity or reflected-PDE statement is assumed.
The functional integrability input is discharged for genuine band measures and
weak-gradient squared rows in subsequent leaves. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false

theorem native_even_reflected_observable_ae {n : ℕ} [Fact (0 < n)]
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n) (R : ℝ)
    (U : WkpSpaceOn n 1 2 (HalfSpace.upper n)) (i : Fin n)
    (F : ℝ → ℝ → ℝ) (hF : ∀ t z,F t (-z)=F t z) :
    let f := (ball P R).indicator (fun x =>
      F (wkpBaseCoordinateCLM U x) (wkpCoordinateCLM (singleDerivIndex n i) U x));
    (ball P R).indicator (fun x => F (wkpBaseCoordinateCLM (nativeEvenH1 U) x)
      (wkpCoordinateCLM (singleDerivIndex n i) (nativeEvenH1 U) x))
      =ᵐ[volume] fun x => (HalfSpace.upper n).indicator f x+
        (HalfSpace.lower n).indicator (fun y => f (HalfSpace.reflect n y)) x := by
  intro f
  filter_upwards [nativeEvenH1_base_piecewise_ae U,
    nativeEvenH1_coordinate_piecewise_ae U i,
    compl_mem_ae_iff.mpr (HalfSpace.volume_boundary (n := n))] with x hb hd hx
  dsimp only [f]
  by_cases hu : x ∈ HalfSpace.upper n
  · have hl : x ∉ HalfSpace.lower n := by
      change ¬x (PDE.Common.lastIndex (n := n))<0
      change 0<x (PDE.Common.lastIndex (n := n)) at hu
      linarith only [hu]
    simp only [Set.indicator_of_mem hu,Set.indicator_of_notMem hl,add_zero]
    by_cases hball : x ∈ ball P R
    · simp only [Set.indicator_of_mem hball,hb,hd,if_pos hu]
    · simp only [Set.indicator_of_notMem hball]
  · have hl : x ∈ HalfSpace.lower n := by
      change x (PDE.Common.lastIndex (n := n))<0
      change ¬0<x (PDE.Common.lastIndex (n := n)) at hu
      change x (PDE.Common.lastIndex (n := n))≠0 at hx
      rcases lt_or_gt_of_ne hx with h | h
      · exact h
      · exact (hu h).elim
    simp only [Set.indicator_of_notMem hu,zero_add,Set.indicator_of_mem hl]
    by_cases hball : x ∈ ball P R
    · have hr := (native_reflect_mem_boundary_ball_iff P hP R x).2 hball
      simp only [Set.indicator_of_mem hball,Set.indicator_of_mem hr,hb,hd,if_neg hu]
      split_ifs <;> simp only [hF]
    · have hr : HalfSpace.reflect n x ∉ ball P R :=
        fun h => hball ((native_reflect_mem_boundary_ball_iff P hP R x).1 h)
      simp only [Set.indicator_of_notMem hball,Set.indicator_of_notMem hr]

theorem native_even_reflected_observable_integral_twice {n : ℕ} [Fact (0 < n)]
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n) (R : ℝ)
    (U : WkpSpaceOn n 1 2 (HalfSpace.upper n)) (i : Fin n)
    (F : ℝ → ℝ → ℝ) (hF : ∀ t z,F t (-z)=F t z)
    (hf : Integrable ((ball P R).indicator (fun x =>
      F (wkpBaseCoordinateCLM U x) (wkpCoordinateCLM (singleDerivIndex n i) U x)))
        (domainMeasure n (HalfSpace.upper n))) :
    Integrable ((ball P R).indicator (fun x =>
      F (wkpBaseCoordinateCLM (nativeEvenH1 U) x)
        (wkpCoordinateCLM (singleDerivIndex n i) (nativeEvenH1 U) x))) volume ∧
    (∫ x in ball P R,F (wkpBaseCoordinateCLM (nativeEvenH1 U) x)
      (wkpCoordinateCLM (singleDerivIndex n i) (nativeEvenH1 U) x))=
        2*(∫ x in ball P R,F (wkpBaseCoordinateCLM U x)
          (wkpCoordinateCLM (singleDerivIndex n i) U x)
            ∂domainMeasure n (HalfSpace.upper n)) := by
  let f := (ball P R).indicator (fun x =>
    F (wkpBaseCoordinateCLM U x) (wkpCoordinateCLM (singleDerivIndex n i) U x))
  have he := native_even_reflected_observable_ae P hP R U i F hF
  obtain ⟨hint,htwo⟩ := native_halfspace_integral_reflection_twice f hf
  refine ⟨hint.congr he.symm,?_⟩
  rw [← integral_indicator isOpen_ball.measurableSet,
    ← integral_indicator isOpen_ball.measurableSet]
  exact (integral_congr_ae he).trans htwo

end WeightedCalderon.CriticalRegularity
