module
public import ExteriorObservedFullSource
public import ExteriorPhysicalL2Source

/-! Actual rough L2 forcing in an open window of the physical coupled
domain, acting through the SAME bounded global H1 gluing. The full pair
equation retains the literal exterior matrix integral and every interior
variation. The resulting physical H1 readout is genuinely self-adjoint
when the exterior matrix form is symmetric. No Green kernel is an input.
Codex AI; actual physical forms, L2 integrability
and the true closed-Hilbert coupled inverse are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.ExteriorHilbert
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def coupledWindowH1Readout (W : Opens (ℝ^(m+1)))
    (G : P →L[ℝ] HkSpaceOn (m+1) 1 (univ : Set (ℝ^(m+1)))) :
    P →L[ℝ] HkSpaceOn (m+1) 1 (W : Set (ℝ^(m+1))) :=
  (restrictCLM W.isOpen.measurableSet (subset_univ (W : Set (ℝ^(m+1))))).comp G

def coupledWindowBaseReadout (W : Opens (ℝ^(m+1)))
    (G : P →L[ℝ] HkSpaceOn (m+1) 1 (univ : Set (ℝ^(m+1)))) :
    P →L[ℝ] DerivLp (m+1) 2 (W : Set (ℝ^(m+1))) :=
  wkpBaseCoordinateCLM.comp (coupledWindowH1Readout W G)

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable (O W : Opens (ℝ^(m+1)))
variable [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
variable (S : Set (ℝ^(m+1)))
variable (aE : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (ℝ^(m+1))))
variable (hB : IsCoercive (exteriorMatrixForm O S aE))
variable (M : Submodule ℝ Y) [CompleteSpace M] (L : partialDirichletH1 O S →L[ℝ] Y)
variable (G : (partialDirichletH1 O S × M) →L[ℝ]
  HkSpaceOn (m+1) 1 (univ : Set (ℝ^(m+1))))

def exteriorFullWindowSource :
    DerivLp (m+1) 2 (W : Set (ℝ^(m+1))) →L[ℝ] (partialDirichletH1 O S × M) :=
  fullPairObservedSource (X := partialDirichletH1 O S) (Y := Y)
    (Z := DerivLp (m+1) 2 (W : Set (ℝ^(m+1)))) (exteriorMatrixForm O S aE) M L
    (coupledWindowBaseReadout W G) hB

def exteriorFullWindowPotential :
    DerivLp (m+1) 2 (W : Set (ℝ^(m+1))) →L[ℝ]
      HkSpaceOn (m+1) 1 (W : Set (ℝ^(m+1))) :=
  (coupledWindowH1Readout W G).comp (exteriorFullWindowSource O W S aE hB M L G)

theorem exteriorFullWindowSource_equation
    (F : DerivLp (m+1) 2 (W : Set (ℝ^(m+1))))
    (w : partialDirichletH1 O S) (k : M) :
    let state := exteriorFullWindowSource O W S aE hB M L G F
    Integrable (fun x => F x*coupledWindowBaseReadout W G (w,k) x)
      (SobolevSpace.domainMeasure (m+1) (W : Set (ℝ^(m+1)))) ∧
    (∫ x,∑ i,∑ j,aE i j x*
        (wkpGradientCLM state.1.val x) j*(wkpGradientCLM w.val x) i
      ∂SobolevSpace.domainMeasure (m+1) (O : Set (ℝ^(m+1)))) +
        ⟪L state.1+(state.2:Y),L w+(k:Y)⟫_ℝ =
      ∫ x,F x*coupledWindowBaseReadout W G (w,k) x
        ∂SobolevSpace.domainMeasure (m+1) (W : Set (ℝ^(m+1))) := by
  dsimp only
  have hi := L2.integrable_inner (𝕜 := ℝ) F (coupledWindowBaseReadout W G (w,k))
  have h := fullPairObservedSource_equation (exteriorMatrixForm O S aE) M L
    (coupledWindowBaseReadout W G) hB F (w,k)
  change coerciveExtendedForm (exteriorMatrixForm O S aE) M L
    (exteriorFullWindowSource O W S aE hB M L G F) (w,k) = _ at h
  rw [coerciveExtendedForm_apply,
    (exteriorMatrixForm_integral O S aE _ w).2,L2.inner_def] at h
  refine ⟨hi.congr ?_,h.trans ?_⟩
  · filter_upwards with x
    simp [RCLike.inner_apply,mul_comm]
  · apply integral_congr_ae
    filter_upwards with x
    simp [RCLike.inner_apply,mul_comm]

theorem exteriorFullWindowPotential_selfadjoint
    (hBsym : ∀ u v : partialDirichletH1 O S,
      exteriorMatrixForm O S aE u v=exteriorMatrixForm O S aE v u)
    (F H : DerivLp (m+1) 2 (W : Set (ℝ^(m+1)))) :
    ⟪wkpBaseCoordinateCLM (exteriorFullWindowPotential O W S aE hB M L G F),H⟫_ℝ =
      ⟪F,wkpBaseCoordinateCLM (exteriorFullWindowPotential O W S aE hB M L G H)⟫_ℝ :=
by
  have h := fullPairObservedSource_selfadjoint
    (X := partialDirichletH1 O S) (Y := Y)
    (Z := DerivLp (m+1) 2 (W : Set (ℝ^(m+1))))
    (exteriorMatrixForm O S aE) M L (coupledWindowBaseReadout W G) hB hBsym F H
  simpa only [exteriorFullWindowPotential,exteriorFullWindowSource,
    coupledWindowBaseReadout,ContinuousLinearMap.comp_apply] using h

end WeightedCalderon.PhysicalExterior
