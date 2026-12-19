module

public import JointInverseKernel

/-! Full two-sided smooth source representation of the actually
constructed reciprocal-family kernel. This packages the earlier
kernel/readout theorems for reuse by physical H1 source operators.
Its displayed tested equations and integral reciprocity are proved
for those operators downstream. Includes dimension two and all p>1.
New packaging proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.LinearizedLocal
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ}

 theorem exists_two_sided_reciprocal_family_kernel
    (U V : Set (Space (m+1))) (hU : IsOpen U) (hV : IsOpen V)
    (p c C δU δV N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C)
    (hδU : 0 < δU) (hδV : 0 < δV) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγU : ContDiffOn ℝ (⊤ : ℕ∞) γ U) (haU' : ContDiffOn ℝ (⊤ : ℕ∞) a U)
    (hγV : ContDiffOn ℝ (⊤ : ℕ∞) γ V) (haV' : ContDiffOn ℝ (⊤ : ℕ∞) a V)
    (hloU : ∀ x ∈ U, c ≤ γ x) (hhiU : ∀ x ∈ U, γ x ≤ C)
    (haU : ∀ x ∈ U, δU ≤ ‖a x‖) (hahiU : ∀ x ∈ U, ‖a x‖ ≤ N)
    (hloV : ∀ x ∈ V, c ≤ γ x) (hhiV : ∀ x ∈ V, γ x ≤ C)
    (haV : ∀ x ∈ V, δV ≤ ‖a x‖) (hahiV : ∀ x ∈ V, ‖a x‖ ≤ N)
    (EU : DerivLp (m+1) 2 V →L[ℝ] H¹(U)) (EV : DerivLp (m+1) 2 U →L[ℝ] H¹(V))
    (hEU : ∀ G : DerivLp (m+1) 2 V, ∀ φ : TestFunctionOn (m+1) U,
      (∫ y, ⟪fluxDerivative p (γ y) (a y) (wkpGradientCLM (EU G) y),
        gradient φ.1.toFun y⟫_ℝ ∂SobolevSpace.domainMeasure (m+1) U) = 0)
    (hEV : ∀ F : DerivLp (m+1) 2 U, ∀ φ : TestFunctionOn (m+1) V,
      (∫ y, ⟪fluxDerivative p (γ y) (a y) (wkpGradientCLM (EV F) y),
        gradient φ.1.toFun y⟫_ℝ ∂SobolevSpace.domainMeasure (m+1) V) = 0)
    (hrecip : ∀ (F : DerivLp (m+1) 2 U) (G : DerivLp (m+1) 2 V),
      (∫ y, G y * wkpBaseCoordinateCLM (EV F) y ∂SobolevSpace.domainMeasure (m+1) V) =
        ∫ y, F y * wkpBaseCoordinateCLM (EU G) y ∂SobolevSpace.domainMeasure (m+1) U) :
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
  have hp1 : 1 < p := hp
  let K := LinearizedLocal.sourceFamilyKernel U V hU hV p c C δU δV N hp1 hc hC hδU hδV hN
    γ a hγU haU' hγV haV' hloU hhiU haU hahiU hloV hhiV haV hahiV EU EV hEU hEV
  refine ⟨K,?_,?_,?_,?_,?_,?_,?_⟩
  · exact LinearizedLocal.sourceFamilyKernel_contDiffOn U V hU hV p c C δU δV N hp1 hc hC hδU hδV hN
      γ a hγU haU' hγV haV' hloU hhiU haU hahiU hloV hhiV haV hahiV EU EV hEU hEV
  · intro x hx
    have hcol := LinearizedLocal.sourceFamilyKernel_column_ae U V hU hV p c C δU δV N hp1 hc hC hδU hδV hN
      γ a hγU haU' hγV haV' hloU hhiU haU hahiU hloV hhiV haV hahiV EU EV hEU hEV x
    exact (memLp_congr_ae hcol).mpr (Lp.memLp (wkpBaseCoordinateCLM (EU
      (LinearizedLocal.familyEvaluationSource V hV p c C δV N hp1 hc hC hδV hN γ a
        hγV haV' hloV hhiV haV hahiV EV hEV x))))
  · intro y hy
    have hrow := LinearizedLocal.sourceFamilyKernel_row_ae U V hU hV p c C δU δV N hp1 hc hC hδU hδV hN
      γ a hγU haU' hγV haV' hloU hhiU haU hahiU hloV hhiV haV hahiV EU EV hEU hEV hrecip y hy
    exact (memLp_congr_ae hrow).mpr (Lp.memLp (wkpBaseCoordinateCLM (EV
      (LinearizedLocal.familyEvaluationSource U hU p c C δU N hp1 hc hC hδU hN γ a
        hγU haU' hloU hhiU haU hahiU EU hEU y))))
  · intro F
    let f := LinearizedLocal.familyRepresentative V hV p c C δV N hp1 hc hC hδV hN γ a
      hγV haV' hloV hhiV haV hahiV EV hEV F
    have hs := LinearizedLocal.familyRepresentative_spec V hV p c C δV N hp1 hc hC hδV hN γ a
      hγV haV' hloV hhiV haV hahiV EV hEV F
    refine ⟨f,hs.1,hs.2,fun x hx => ?_⟩
    have hp := LinearizedLocal.sourceFamilyKernel_integral U V hU hV p c C δU δV N hp1 hc hC hδU hδV hN
      γ a hγU haU' hγV haV' hloU hhiU haU hahiU hloV hhiV haV hahiV EU EV hEU hEV hrecip x hx F
    exact ⟨hp.1,hp.2.trans (LinearizedLocal.familyPointReadout_pair V hV p c C δV N hp1 hc hC hδV hN γ a
      hγV haV' hloV hhiV haV hahiV EV hEV x hx F)⟩
  · intro G
    let g := LinearizedLocal.familyRepresentative U hU p c C δU N hp1 hc hC hδU hN γ a
      hγU haU' hloU hhiU haU hahiU EU hEU G
    have hs := LinearizedLocal.familyRepresentative_spec U hU p c C δU N hp1 hc hC hδU hN γ a
      hγU haU' hloU hhiU haU hahiU EU hEU G
    refine ⟨g,hs.1,hs.2,fun y hy => ?_⟩
    let Kswap := LinearizedLocal.sourceFamilyKernel V U hV hU p c C δV δU N hp1 hc hC hδV hδU hN
      γ a hγV haV' hγU haU' hloV hhiV haV hahiV hloU hhiU haU hahiU EV EU hEV hEU
    have hrecipSwap (F : DerivLp (m+1) 2 V) (H : DerivLp (m+1) 2 U) :
        (∫ z, H z * wkpBaseCoordinateCLM (EU F) z ∂SobolevSpace.domainMeasure (m+1) U) =
          ∫ z, F z * wkpBaseCoordinateCLM (EV H) z ∂SobolevSpace.domainMeasure (m+1) V :=
      (hrecip H F).symm
    have hpairSwap := LinearizedLocal.sourceFamilyKernel_integral V U hV hU p c C δV δU N hp1 hc hC hδV hδU hN
      γ a hγV haV' hγU haU' hloV hhiV haV hahiV hloU hhiU haU hahiU EV EU hEV hEU hrecipSwap y hy G
    have heq : (fun x => Kswap (y,x) * G x) =ᵐ[SobolevSpace.domainMeasure (m+1) V]
        fun x => K (x,y) * G x := by
      filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
      have hk : K (x,y) = Kswap (y,x) := LinearizedLocal.sourceFamilyKernel_reciprocal
        U V hU hV p c C δU δV N hp1 hc hC hδU hδV hN
        γ a hγU haU' hγV haV' hloU hhiU haU hahiU hloV hhiV haV hahiV EU EV hEU hEV hrecip x y hx hy
      exact congrArg (fun t => t * G x) hk.symm
    exact ⟨hpairSwap.1.congr heq,(integral_congr_ae heq).symm.trans
      (hpairSwap.2.trans (LinearizedLocal.familyPointReadout_pair U hU p c C δU N hp1 hc hC hδU hN γ a
        hγU haU' hloU hhiU haU hahiU EU hEU y hy G))⟩
  · intro x hx
    exact LinearizedLocal.sourceFamilyKernel_column_PDE U V hU hV p c C δU δV N hp1 hc hC hδU hδV hN
      γ a hγU haU' hγV haV' hloU hhiU haU hahiU hloV hhiV haV hahiV EU EV hEU hEV x
  · intro y hy
    exact LinearizedLocal.sourceFamilyKernel_row_PDE U V hU hV p c C δU δV N hp1 hc hC hδU hδV hN
      γ a hγU haU' hγV haV' hloU hhiU haU hahiU hloV hhiV haV hahiV EU EV hEU hEV hrecip y hy

end WeightedCalderon.LinearizedLocal
end
