module
public import ExteriorFullEnergyPairSource

/-! A bounded actual observation of the full exterior/interior pair gives
ALL-source forcing and a self-adjoint observed inverse. The source acts on
both coordinates through the SAME observation. No exterior-only truncation,
kernel, source certificate or native execution is used.
Codex AI, reusing the actual Hilbert energy inverse
and Mathlib continuous bilinear composition/real inner product. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ExteriorHilbert
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y Z : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
variable (B : X →L[ℝ] X →L[ℝ] ℝ)
variable (M : Submodule ℝ Y) [CompleteSpace M] (L : X →L[ℝ] Y)
variable (R : (X × M) →L[ℝ] Z)

def fullPairObservationLoad : Z →L[ℝ] StrongDual ℝ (X × M) :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ Z) R

def fullPairObservedSource (hB : IsCoercive B) : Z →L[ℝ] (X × M) :=
  (fullEnergyPairSource B M L hB).comp (fullPairObservationLoad M R)

theorem fullPairObservedSource_equation (hB : IsCoercive B)
    (f : Z) (test : X × M) :
    coerciveExtendedForm B M L (fullPairObservedSource B M L R hB f) test =
      ⟪f,R test⟫_ℝ :=
  fullEnergyPairSource_equation B M L hB (fullPairObservationLoad M R f) test

theorem fullPairObservedSource_unique (hB : IsCoercive B)
    (f : Z) (state : X × M)
    (hs : ∀ test,coerciveExtendedForm B M L state test=⟪f,R test⟫_ℝ) :
    state=fullPairObservedSource B M L R hB f :=
  fullEnergyPairSource_unique B M L hB (fullPairObservationLoad M R f) state hs

theorem fullPairObservedSource_selfadjoint (hB : IsCoercive B)
    (hBsym : ∀ x w : X,B x w=B w x) (f g : Z) :
    ⟪R (fullPairObservedSource B M L R hB f),g⟫_ℝ =
      ⟪f,R (fullPairObservedSource B M L R hB g)⟫_ℝ := by
  calc
    _ = ⟪g,R (fullPairObservedSource B M L R hB f)⟫_ℝ := real_inner_comm _ _
    _ = coerciveExtendedForm B M L (fullPairObservedSource B M L R hB g)
        (fullPairObservedSource B M L R hB f) :=
      (fullPairObservedSource_equation B M L R hB g _).symm
    _ = coerciveExtendedForm B M L (fullPairObservedSource B M L R hB f)
        (fullPairObservedSource B M L R hB g) :=
      coerciveExtendedForm_symmetric B M L hBsym _ _
    _ = _ := fullPairObservedSource_equation B M L R hB f _

end WeightedCalderon.ExteriorHilbert
