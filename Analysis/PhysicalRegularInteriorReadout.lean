module
public import ExteriorObservedFullSource
public import ActualSuperquadraticExteriorSource
/-! Genuine interior observations of the SAME coupled state.
The physical Hilbert lift is added to the true local completed zero-trace
representative. No arbitrary cutoff extension is used as an interior potential.
The arbitrary-observation coupled Hilbert inverse is reused; cross reciprocity
and source uniqueness compare different actual local rooms.
Codex AI; attributed physical trace/lift and coupled
full-energy Lax--Milgram constructions are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ExteriorHilbert
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y Z W : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
variable [NormedAddCommGroup W] [InnerProductSpace ℝ W]
theorem fullPairObservedSource_cross_reciprocal
    (B : X→L[ℝ] X→L[ℝ] ℝ) (M : Submodule ℝ Y) [CompleteSpace M]
    (L : X→L[ℝ] Y) (R : (X×M)→L[ℝ] Z) (S : (X×M)→L[ℝ] W)
    (hB : IsCoercive B) (hSym : ∀ x y,B x y=B y x) (f : Z) (g : W) :
    ⟪R (fullPairObservedSource B M L S hB g),f⟫_ℝ =
      ⟪g,S (fullPairObservedSource B M L R hB f)⟫_ℝ := by
  rw [real_inner_comm,
    ←fullPairObservedSource_equation B M L R hB f,
    coerciveExtendedForm_symmetric B M L hSym,
    fullPairObservedSource_equation]

theorem fullPairObservedSource_eq_of_load_pairings
    (B : X→L[ℝ] X→L[ℝ] ℝ) (M : Submodule ℝ Y) [CompleteSpace M]
    (L : X→L[ℝ] Y) (R : (X×M)→L[ℝ] Z) (S : (X×M)→L[ℝ] W)
    (hB : IsCoercive B) (f : Z) (g : W)
    (hLoad : ∀ t,⟪f,R t⟫_ℝ=⟪g,S t⟫_ℝ) :
    fullPairObservedSource B M L R hB f=fullPairObservedSource B M L S hB g := by
  apply fullPairObservedSource_unique B M L S hB
  intro t
  exact (fullPairObservedSource_equation B M L R hB f t).trans (hLoad t)

end WeightedCalderon.ExteriorHilbert

namespace WeightedCalderon.PhysicalExterior
open Set MeasureTheory TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal Sobolev ContDiff
variable {m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
def physicalRegularInteriorPairReadout
    (D : SmoothBoundedDomain (m+1)) (O V : Opens (Space (m+1)))
    [Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (S : Set (Space (m+1))) (hVD : (V : Set (Space (m+1)))⊆D.carrier)
    (M : Submodule ℝ Y) (I : M→L[ℝ] H1SpaceOn (m+1) (V : Set (Space (m+1)))) :
    (partialDirichletH1 O S×M)→L[ℝ] H1SpaceOn (m+1) (V : Set (Space (m+1))) :=
  ((restrictCLM V.isOpen.measurableSet hVD).comp
    ((physicalHilbertLifting D).comp (exteriorInnerTrace D O S))).comp
      (ContinuousLinearMap.fst ℝ _ _) +
    I.comp (ContinuousLinearMap.snd ℝ _ _)

theorem physicalRegularInteriorPairReadout_apply
    (D : SmoothBoundedDomain (m+1)) (O V : Opens (Space (m+1)))
    [Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (S : Set (Space (m+1))) (hVD : (V : Set (Space (m+1)))⊆D.carrier)
    (M : Submodule ℝ Y) (I : M→L[ℝ] H1SpaceOn (m+1) (V : Set (Space (m+1))))
    (u : partialDirichletH1 O S) (z : M) :
    physicalRegularInteriorPairReadout D O V S hVD M I (u,z) =
      restrictCLM V.isOpen.measurableSet hVD
        (physicalHilbertLifting D (exteriorInnerTrace D O S u)) + I z := rfl

end WeightedCalderon.PhysicalExterior
