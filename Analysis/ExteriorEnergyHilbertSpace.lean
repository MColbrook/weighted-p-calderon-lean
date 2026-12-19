module
public import ExteriorFullSource
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic
/-! Actual Hilbert realization of the extended energy, as a closed subspace
of the genuine Hilbert L2 product X x Y. Its second coordinate is the full
interior state Lx+m, not the zero-trace correction m. The pair parametrization
is a bounded linear equivalence and its norm square is EXACTLY the extended
energy. Completeness is derived, never supplied as an energy-space certificate.
This remains abstract in the exterior space, bounded lift and interior subspace;
the physical collar realization of manuscript4.2 is separate.
Reuse: Mathlib Hilbert products/subspaces (Apache-2.0) and the separately
reviewed six-source exterior reduction. New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ExteriorHilbert
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def energyResidualCLM (L : X →L[ℝ] Y) :
    WithLp 2 (X × Y) →L[ℝ] Y :=
  WithLp.sndL 2 ℝ X Y - L.comp (WithLp.fstL 2 ℝ X Y)

def energyPairSpace (M : Submodule ℝ Y) (L : X →L[ℝ] Y) :
    Submodule ℝ (WithLp 2 (X × Y)) :=
  M.comap (energyResidualCLM L).toLinearMap

theorem energyPairSpace_isClosed (M : Submodule ℝ Y) [CompleteSpace M]
    (L : X →L[ℝ] Y) : IsClosed (energyPairSpace M L : Set (WithLp 2 (X × Y))) := by
  have hM : IsComplete (M : Set Y) := completeSpace_coe_iff_isComplete.mp inferInstance
  exact hM.isClosed.preimage (energyResidualCLM L).continuous

instance energyPairSpace_complete (M : Submodule ℝ Y) [CompleteSpace M]
    [CompleteSpace X] [CompleteSpace Y] (L : X →L[ℝ] Y) :
    CompleteSpace (energyPairSpace M L) := by
  letI : IsClosed (energyPairSpace M L : Set (WithLp 2 (X × Y))) :=
    energyPairSpace_isClosed M L
  exact IsClosed.completeSpace_coe

def energyPairCLM (M : Submodule ℝ Y) (L : X →L[ℝ] Y) :
    (X × M) →L[ℝ] energyPairSpace M L :=
  let A : (X × M) →L[ℝ] WithLp 2 (X × Y) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm : (X × Y) →L[ℝ] _).comp
      ((ContinuousLinearMap.fst ℝ X M).prod (pairInteriorLift M L))
  A.codRestrict (energyPairSpace M L) (by
    rintro ⟨x,m⟩
    change L x+(m:Y)-L x ∈ M
    simpa only [add_sub_cancel_left] using m.property)

theorem energyPairCLM_val (M : Submodule ℝ Y) (L : X →L[ℝ] Y) (p : X × M) :
    (energyPairCLM M L p).val = WithLp.toLp 2 (p.1,L p.1+(p.2:Y)) := rfl

def energyPairUndoCLM (M : Submodule ℝ Y) (L : X →L[ℝ] Y) :
    energyPairSpace M L →L[ℝ] (X × M) :=
  ((WithLp.fstL 2 ℝ X Y).comp (energyPairSpace M L).subtypeL).prod
    (((energyResidualCLM L).comp (energyPairSpace M L).subtypeL).codRestrict M
      (fun p => p.property))

def energyPairEquiv (M : Submodule ℝ Y) (L : X →L[ℝ] Y) :
    (X × M) ≃L[ℝ] energyPairSpace M L where
  toLinearEquiv := {
    toLinearMap := (energyPairCLM M L).toLinearMap
    invFun := energyPairUndoCLM M L
    left_inv := by
      intro p
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change L p.1+(p.2:Y)-L p.1=(p.2:Y)
        abel
    right_inv := by
      intro p
      apply Subtype.ext
      apply WithLp.ofLp_injective 2
      change (p.val.ofLp.1,L p.val.ofLp.1+(p.val.ofLp.2-L p.val.ofLp.1))=p.val.ofLp
      apply Prod.ext
      · rfl
      · dsimp only
        abel }
  continuous_toFun := (energyPairCLM M L).continuous
  continuous_invFun := (energyPairUndoCLM M L).continuous

theorem energyPair_norm_sq (M : Submodule ℝ Y) (L : X →L[ℝ] Y)
    (x : X) (m : M) :
    ‖energyPairEquiv M L (x,m)‖^2=‖x‖^2+‖L x+(m:Y)‖^2 := by
  change ‖WithLp.toLp 2 (x,L x+(m:Y))‖^2=_
  exact WithLp.prod_norm_sq_eq_of_L2 _

theorem energyPair_inner (M : Submodule ℝ Y) (L : X →L[ℝ] Y)
    (state test : X × M) :
    ⟪energyPairEquiv M L state,energyPairEquiv M L test⟫_ℝ =
      extendedForm M L state test := rfl

variable (M : Submodule ℝ Y) [CompleteSpace M] [CompleteSpace X]

def energySource (L : X →L[ℝ] Y) :
    StrongDual ℝ X →L[ℝ] energyPairSpace M L :=
  (energyPairEquiv M L).toContinuousLinearMap.comp (extendedSource M L)

theorem energySource_equation (L : X →L[ℝ] Y) (ell : StrongDual ℝ X)
    (test : energyPairSpace M L) :
    ⟪energySource M L ell,test⟫_ℝ=ell test.val.ofLp.1 := by
  have ht : test=energyPairEquiv M L ((energyPairEquiv M L).symm test) :=
    ((energyPairEquiv M L).apply_symm_apply test).symm
  rw [ht]
  change ⟪energyPairEquiv M L (extendedSource M L ell),
    energyPairEquiv M L ((energyPairEquiv M L).symm test)⟫_ℝ=_
  rw [energyPair_inner,extendedSource_equation]
  rfl

theorem energySource_unique (L : X →L[ℝ] Y) (ell : StrongDual ℝ X)
    (state : energyPairSpace M L)
    (hs : ∀ test : energyPairSpace M L,⟪state,test⟫_ℝ=ell test.val.ofLp.1) :
    state=energySource M L ell := by
  have he : (energyPairEquiv M L).symm state=extendedSource M L ell := by
    apply extendedSource_unique M L ell
    intro p
    have hp := hs (energyPairEquiv M L p)
    rw [← (energyPairEquiv M L).apply_symm_apply state,energyPair_inner] at hp
    exact hp
  change state=energyPairEquiv M L (extendedSource M L ell)
  rw [← he]
  exact ((energyPairEquiv M L).apply_symm_apply state).symm

end WeightedCalderon.ExteriorHilbert
