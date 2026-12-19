module

public import JointInverseKernel
public import WindowSourceReciprocity

/-! Actual jointly smooth inverse kernel on two disjoint regular
windows of the superquadratic weighted completion. The explicit window
adjoints supply reciprocal families; their genuine compact-test equations
prove all homogeneous PDE hypotheses. Canonical smooth L2 evaluation
sources then construct the kernel, its true L2-source representation and
both actual off-diagonal homogeneous equations. No reciprocity, smooth
kernel or inverse certificate is assumed. The actual H1 readings and
compact-test agreement are provided by the proved collar/anchored
construction. This includes dimension two; global patching and the
diagonal point-source/comparison clauses remain downstream.
New assembly: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))

local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  C hp hC γ a hγm hγnonneg hγC ha
local notation "e" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha

 theorem exists_jointly_smooth_window_inverse_kernel
    (U V : Set (Space (m+1))) (hU : IsOpen U) (hV : IsOpen V)
    (hUΩ : U ⊆ (D.carrier : Set (Space (m+1))))
    (hVΩ : V ⊆ (D.carrier : Set (Space (m+1)))) (hUV : Disjoint U V)
    (I : (M).toSubmodule →L[ℝ] H¹(U)) (J : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ ψ : SmoothTest D.carrier, I (e ψ) = testRestriction D U hU ψ)
    (hj : ∀ ψ : SmoothTest D.carrier, J (e ψ) = testRestriction D V hV ψ)
    (c δU δV N : ℝ) (hc : 0 < c) (hδU : 0 < δU) (hδV : 0 < δV) (hN : 0 < N)
    (hγSmooth : ContDiffOn ℝ (⊤ : ℕ∞) γ (U ∪ V))
    (haSmooth : ContDiffOn ℝ (⊤ : ℕ∞) a (U ∪ V))
    (hlo : ∀ y ∈ U ∪ V, c ≤ γ y) (hhi : ∀ y ∈ U ∪ V, γ y ≤ C)
    (haU : ∀ y ∈ U, δU ≤ ‖a y‖) (haV : ∀ y ∈ V, δV ≤ ‖a y‖)
    (hahi : ∀ y ∈ U ∪ V, ‖a y‖ ≤ N) :
    let TU := windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha U I
    let TV := windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha V J
    let SU := sourceExtension (D.carrier : Set (Space (m+1))) U hU.measurableSet
    let SV := sourceExtension (D.carrier : Set (Space (m+1))) V hV.measurableSet
    let E := J.comp (TU.comp SU)
    ∃ K : Space (m+1) × Space (m+1) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) K (V ×ˢ U) ∧
      (∀ x ∈ V, MemLp (fun y => K (x,y)) 2 (SobolevSpace.domainMeasure (m+1) U)) ∧
      (∀ y ∈ U, MemLp (fun x => K (x,y)) 2 (SobolevSpace.domainMeasure (m+1) V)) ∧
      (∀ F : DerivLp (m+1) 2 U, ∃ f : Space (m+1) → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) f V ∧
        f =ᵐ[SobolevSpace.domainMeasure (m+1) V]
          (wkpBaseCoordinateCLM (E F) : Space (m+1) → ℝ) ∧
        ∀ x ∈ V, Integrable (fun y => K (x,y) * F y) (SobolevSpace.domainMeasure (m+1) U) ∧
          (∫ y, K (x,y) * F y ∂SobolevSpace.domainMeasure (m+1) U) = f x) ∧
      (∀ G : DerivLp (m+1) 2 V, ∃ g : Space (m+1) → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) g U ∧
        g =ᵐ[SobolevSpace.domainMeasure (m+1) U]
          (wkpBaseCoordinateCLM (I (TV (SV G))) : Space (m+1) → ℝ) ∧
        ∀ y ∈ U, Integrable (fun x => K (x,y) * G x) (SobolevSpace.domainMeasure (m+1) V) ∧
          (∫ x, K (x,y) * G x ∂SobolevSpace.domainMeasure (m+1) V) = g y) ∧
      (∀ x ∈ V, ∀ y ∈ U, (∑ i : Fin (m+1), PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient (fun w => K (x,w)) z) i) y) = 0) ∧
      (∀ y ∈ U, ∀ x ∈ V, (∑ i : Fin (m+1), PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient (fun w => K (w,y)) z) i) x) = 0) := by
  let TU := windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha U I
  let TV := windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha V J
  let SU := sourceExtension (D.carrier : Set (Space (m+1))) U hU.measurableSet
  let SV := sourceExtension (D.carrier : Set (Space (m+1))) V hV.measurableSet
  let EU : DerivLp (m+1) 2 V →L[ℝ] H¹(U) := I.comp (TV.comp SV)
  let EV : DerivLp (m+1) 2 U →L[ℝ] H¹(V) := J.comp (TU.comp SU)
  have hEU (G : DerivLp (m+1) 2 V) (φ : TestFunctionOn (m+1) U) :
      (∫ y, ⟪fluxDerivative p (γ y) (a y) (wkpGradientCLM (EU G) y),
        gradient φ.1.toFun y⟫_ℝ ∂SobolevSpace.domainMeasure (m+1) U) = 0 := by
    exact extended_source_homogeneous_on_disjoint_window
      D C hp hC γ a hγm hγnonneg hγC ha V U hV hU hUΩ hUV.symm J I hj hi G φ
  have hEV (F : DerivLp (m+1) 2 U) (φ : TestFunctionOn (m+1) V) :
      (∫ y, ⟪fluxDerivative p (γ y) (a y) (wkpGradientCLM (EV F) y),
        gradient φ.1.toFun y⟫_ℝ ∂SobolevSpace.domainMeasure (m+1) V) = 0 := by
    exact extended_source_homogeneous_on_disjoint_window
      D C hp hC γ a hγm hγnonneg hγC ha U V hU hV hVΩ hUV I J hi hj F φ
  have hrecip (F : DerivLp (m+1) 2 U) (G : DerivLp (m+1) 2 V) :
      (∫ y, G y * wkpBaseCoordinateCLM (EV F) y ∂SobolevSpace.domainMeasure (m+1) V) =
        ∫ y, F y * wkpBaseCoordinateCLM (EU G) y ∂SobolevSpace.domainMeasure (m+1) U := by
    exact separated_window_source_reciprocity D C hp hC γ a hγm hγnonneg hγC ha
      U V hU hV hUΩ hVΩ I J F G
  have hp1 : 1 < p := by linarith
  have hγU := hγSmooth.mono (subset_union_left : U ⊆ U ∪ V)
  have hγV := hγSmooth.mono (subset_union_right : V ⊆ U ∪ V)
  have haU' := haSmooth.mono (subset_union_left : U ⊆ U ∪ V)
  have haV' := haSmooth.mono (subset_union_right : V ⊆ U ∪ V)
  have hloU (y) (hy : y ∈ U) := hlo y (Or.inl hy)
  have hloV (y) (hy : y ∈ V) := hlo y (Or.inr hy)
  have hhiU (y) (hy : y ∈ U) := hhi y (Or.inl hy)
  have hhiV (y) (hy : y ∈ V) := hhi y (Or.inr hy)
  have hahiU (y) (hy : y ∈ U) := hahi y (Or.inl hy)
  have hahiV (y) (hy : y ∈ V) := hahi y (Or.inr hy)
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

end WeightedCalderon.SuperquadraticSource
end
