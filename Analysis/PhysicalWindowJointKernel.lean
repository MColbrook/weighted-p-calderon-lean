module

public import PhysicalSourceWindows
public import ReciprocalFamilyKernel

/-! Actual two-sided smooth inverse kernel of a physical Sobolev source
operator on separated regular windows. Literal compact-test source
identity and symmetry of its actual L2 value map imply the homogeneous
families and reciprocity, rather than assuming either desired bridge.
The downstream singular theorem supplies the constructed physical inverse.
New bridge: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ}

 theorem exists_physical_window_joint_kernel
    (Ω : TopologicalSpace.Opens (Space (m+1)))
    (S : DerivLp (m+1) 2 (Ω : Set (Space (m+1))) →L[ℝ] H¹((Ω : Set (Space (m+1)))))
    (U V : Set (Space (m+1))) (hU : IsOpen U) (hV : IsOpen V)
    (hUΩ : U ⊆ (Ω : Set (Space (m+1)))) (hVΩ : V ⊆ (Ω : Set (Space (m+1))))
    (hUV : Disjoint U V)
    (p c C δU δV N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C)
    (hδU : 0 < δU) (hδV : 0 < δV) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγU : ContDiffOn ℝ (⊤ : ℕ∞) γ U) (haU' : ContDiffOn ℝ (⊤ : ℕ∞) a U)
    (hγV : ContDiffOn ℝ (⊤ : ℕ∞) γ V) (haV' : ContDiffOn ℝ (⊤ : ℕ∞) a V)
    (hloU : ∀ x ∈ U, c ≤ γ x) (hhiU : ∀ x ∈ U, γ x ≤ C)
    (haU : ∀ x ∈ U, δU ≤ ‖a x‖) (hahiU : ∀ x ∈ U, ‖a x‖ ≤ N)
    (hloV : ∀ x ∈ V, c ≤ γ x) (hhiV : ∀ x ∈ V, γ x ≤ C)
    (haV : ∀ x ∈ V, δV ≤ ‖a x‖) (hahiV : ∀ x ∈ V, ‖a x‖ ≤ N)
    (hsource : ∀ F : DerivLp (m+1) 2 (Ω : Set (Space (m+1))), ∀ ψ : SmoothTest Ω,
      (∀ y ∈ tsupport (ψ : Space (m+1) → ℝ), a y ≠ 0) →
      (∫ y, ⟪fluxDerivative p (γ y) (a y) (wkpGradientCLM (S F) y),
        gradient (ψ : Space (m+1) → ℝ) y⟫_ℝ ∂domainMeasure Ω) =
        ∫ y, F y * ψ y ∂domainMeasure Ω)
    (hsym : ∀ F G : DerivLp (m+1) 2 (Ω : Set (Space (m+1))),
      ⟪wkpBaseCoordinateCLM (S F),G⟫_ℝ = ⟪F,wkpBaseCoordinateCLM (S G)⟫_ℝ) :
    let SU := sourceExtension (Ω : Set (Space (m+1))) U hU.measurableSet
    let SV := sourceExtension (Ω : Set (Space (m+1))) V hV.measurableSet
    let EU := (restrictCLM hU.measurableSet hUΩ).comp (S.comp SV)
    let EV := (restrictCLM hV.measurableSet hVΩ).comp (S.comp SU)
    ∃ K : Space (m+1) × Space (m+1) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) K (V ×ˢ U) ∧
      (∀ x ∈ V, MemLp (fun y => K (x,y)) 2 (SobolevSpace.domainMeasure (m+1) U)) ∧
      (∀ y ∈ U, MemLp (fun x => K (x,y)) 2 (SobolevSpace.domainMeasure (m+1) V)) ∧
      (∀ F : DerivLp (m+1) 2 U, ∃ f : Space (m+1) → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) f V ∧
        f =ᵐ[SobolevSpace.domainMeasure (m+1) V]
          (wkpBaseCoordinateCLM (EV F) : Space (m+1) → ℝ) ∧
        ∀ x ∈ V, Integrable (fun y => K (x,y) * F y) (SobolevSpace.domainMeasure (m+1) U) ∧
          (∫ y, K (x,y) * F y ∂SobolevSpace.domainMeasure (m+1) U) = f x) ∧
      (∀ G : DerivLp (m+1) 2 V, ∃ g : Space (m+1) → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) g U ∧
        g =ᵐ[SobolevSpace.domainMeasure (m+1) U]
          (wkpBaseCoordinateCLM (EU G) : Space (m+1) → ℝ) ∧
        ∀ y ∈ U, Integrable (fun x => K (x,y) * G x) (SobolevSpace.domainMeasure (m+1) V) ∧
          (∫ x, K (x,y) * G x ∂SobolevSpace.domainMeasure (m+1) V) = g y) ∧
      (∀ x ∈ V, ∀ y ∈ U, (∑ i : Fin (m+1), PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient (fun w => K (x,w)) z) i) y) = 0) ∧
      (∀ y ∈ U, ∀ x ∈ V, (∑ i : Fin (m+1), PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient (fun w => K (w,y)) z) i) x) = 0) := by
  let SU := sourceExtension (Ω : Set (Space (m+1))) U hU.measurableSet
  let SV := sourceExtension (Ω : Set (Space (m+1))) V hV.measurableSet
  let EU : DerivLp (m+1) 2 V →L[ℝ] H¹(U) := (restrictCLM hU.measurableSet hUΩ).comp (S.comp SV)
  let EV : DerivLp (m+1) 2 U →L[ℝ] H¹(V) := (restrictCLM hV.measurableSet hVΩ).comp (S.comp SU)
  have hEU (G : DerivLp (m+1) 2 V) (φ : TestFunctionOn (m+1) U) :
      (∫ y, ⟪fluxDerivative p (γ y) (a y) (wkpGradientCLM (EU G) y),
        gradient φ.1.toFun y⟫_ℝ ∂SobolevSpace.domainMeasure (m+1) U) = 0 :=
    physical_source_homogeneous_on_disjoint_window Ω p γ a S hsource V U hV hU hUΩ hUV.symm
      (fun y hy => norm_pos_iff.mp (lt_of_lt_of_le hδU (haU y hy))) G φ
  have hEV (F : DerivLp (m+1) 2 U) (φ : TestFunctionOn (m+1) V) :
      (∫ y, ⟪fluxDerivative p (γ y) (a y) (wkpGradientCLM (EV F) y),
        gradient φ.1.toFun y⟫_ℝ ∂SobolevSpace.domainMeasure (m+1) V) = 0 :=
    physical_source_homogeneous_on_disjoint_window Ω p γ a S hsource U V hU hV hVΩ hUV
      (fun y hy => norm_pos_iff.mp (lt_of_lt_of_le hδV (haV y hy))) F φ
  have hrecip (F : DerivLp (m+1) 2 U) (G : DerivLp (m+1) 2 V) :
      (∫ y, G y * wkpBaseCoordinateCLM (EV F) y ∂SobolevSpace.domainMeasure (m+1) V) =
        ∫ y, F y * wkpBaseCoordinateCLM (EU G) y ∂SobolevSpace.domainMeasure (m+1) U :=
    physical_source_window_reciprocity (Ω : Set (Space (m+1))) S hsym
      U V hU.measurableSet hV.measurableSet hUΩ hVΩ F G
  exact LinearizedLocal.exists_two_sided_reciprocal_family_kernel U V hU hV
    p c C δU δV N hp hc hC hδU hδV hN γ a hγU haU' hγV haV'
    hloU hhiU haU hahiU hloV hhiV haV hahiV EU EV hEU hEV hrecip
end WeightedCalderon.GreenSource
end
