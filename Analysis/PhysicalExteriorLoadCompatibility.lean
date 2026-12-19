module
public import PhysicalObservedFullSource
public import SupportedL2Source

/-! Exterior-supported forcing for the genuine full-window coupled source
is EXACTLY the previously constructed exterior variational source. The
same actual global H1 observation is used in both full-pair test slots;
its true exterior restriction reduces the load. This anchors the new
Green initialization to the exterior sources actually compared by DATA.
ALL rough L2 loads on every measurable J contained in O and W are allowed.
Codex AI; genuine zero-extension pairing, graph
restriction and uniqueness of the literal coercive form are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.ExteriorHilbert WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {Y : Type*}
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable (O W : Opens (ℝ^(m+1)))
variable [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
variable (S : Set (ℝ^(m+1)))
variable (aE : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (ℝ^(m+1))))
variable (hB : IsCoercive (exteriorMatrixForm O S aE))
variable (M : Submodule ℝ Y) [CompleteSpace M] (L : partialDirichletH1 O S →L[ℝ] Y)
variable (G : (partialDirichletH1 O S × M) →L[ℝ]
  HkSpaceOn (m+1) 1 (univ : Set (ℝ^(m+1))))
variable (hG : ∀ u z,
  restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (ℝ^(m+1))))
    (G (u,z))=u.val)
variable (J : Set (ℝ^(m+1))) (hJ : MeasurableSet J)
variable (hJO : J⊆O) (hJW : J⊆W)

include hG hJO hJW in
theorem fullWindow_observation_eq_exterior_on_subregion
    (w : partialDirichletH1 O S) (k : M) :
    (coupledWindowBaseReadout W G (w,k) : ℝ^(m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) J] exteriorBaseCLM O S w := by
  have hw := restrictCLM_apply_ae W.isOpen.measurableSet
    (subset_univ (W : Set (ℝ^(m+1)))) (G (w,k)) (baseIndex (m+1) 1)
  have ho := restrictCLM_apply_ae O.isOpen.measurableSet
    (subset_univ (O : Set (ℝ^(m+1)))) (G (w,k)) (baseIndex (m+1) 1)
  rw [hG w k] at ho
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hJW hw,
    ae_restrict_of_ae_restrict_of_subset hJO ho] with x hw ho
  exact hw.trans ho.symm

include hG hJO hJW in
theorem exteriorFullWindowSource_on_supported_exterior
    (F : DerivLp (m+1) 2 J) :
    exteriorFullWindowSource O W S aE hB M L G
        (sourceExtension (W : Set (ℝ^(m+1))) J hJ F) =
      exteriorMatrixSource O S aE hB M L
        (sourceExtension (O : Set (ℝ^(m+1))) J hJ F) := by
  let FW : DerivLp (m+1) 2 (W : Set (ℝ^(m+1))) := sourceExtension (W : Set (ℝ^(m+1))) J hJ F
  let FO : DerivLp (m+1) 2 (O : Set (ℝ^(m+1))) := sourceExtension (O : Set (ℝ^(m+1))) J hJ F
  have hpair (f g : DerivLp (m+1) 2 (W : Set (ℝ^(m+1)))) :
      ⟪f,g⟫_ℝ = ∫ x,f x*g x
        ∂SobolevSpace.domainMeasure (m+1) (W : Set (ℝ^(m+1))) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards with x
    simp [RCLike.inner_apply,mul_comm]
  have hload (w : partialDirichletH1 O S) (k : M) :
      ⟪FW,coupledWindowBaseReadout W G (w,k)⟫_ℝ = exteriorL2Load O S FO w := by
    calc
      _ = ∫ x,FW x*coupledWindowBaseReadout W G (w,k) x
          ∂SobolevSpace.domainMeasure (m+1) (W : Set (ℝ^(m+1))) := by
        exact hpair FW (coupledWindowBaseReadout W G (w,k))
      _ = ∫ x,F x*coupledWindowBaseReadout W G (w,k) x
          ∂SobolevSpace.domainMeasure (m+1) J :=
        sourceExtension_pairing (W : Set (ℝ^(m+1))) J hJ hJW F _
      _ = ∫ x,F x*exteriorBaseCLM O S w x
          ∂SobolevSpace.domainMeasure (m+1) J := by
        apply integral_congr_ae
        filter_upwards [fullWindow_observation_eq_exterior_on_subregion
          O W S M G hG J hJO hJW w k] with x hx
        rw [hx]
      _ = ∫ x,FO x*exteriorBaseCLM O S w x
          ∂SobolevSpace.domainMeasure (m+1) (O : Set (ℝ^(m+1))) :=
        (sourceExtension_pairing (O : Set (ℝ^(m+1))) J hJ hJO F _).symm
      _ = _ := (exteriorL2Load_apply O S FO w).symm
  have he := coerciveExtendedSource_unique (exteriorMatrixForm O S aE) M L hB
    (exteriorL2Load O S FO) (exteriorFullWindowSource O W S aE hB M L G FW) (by
      rintro ⟨w,k⟩
      have hh := fullPairObservedSource_equation
        (X := partialDirichletH1 O S) (Y := Y)
        (Z := DerivLp (m+1) 2 (W : Set (ℝ^(m+1))))
        (exteriorMatrixForm O S aE) M L (coupledWindowBaseReadout W G) hB FW (w,k)
      exact hh.trans (hload w k))
  exact he

end WeightedCalderon.PhysicalExterior
