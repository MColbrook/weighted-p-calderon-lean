module

public import PhysicalKernelCoherence
public import NoncriticalWindows

/-! Concrete coherent kernel rectangles of an actual physical Sobolev
source operator. Every field is constructed by the existence theorem
from the literal source equation and true physical symmetry. The record
is output bookkeeping, not a desired Green assumption in source results.
New proof: Codex AI. -/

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
variable (Ω : TopologicalSpace.Opens (Space (m+1))) (p : ℝ)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (S : DerivLp (m+1) 2 (Ω : Set (Space (m+1))) →L[ℝ] H¹((Ω : Set (Space (m+1)))))

 structure PhysicalKernelRectangle (R : Set (Space (m+1))) where
  U : Set (Space (m+1))
  V : Set (Space (m+1))
  hU : IsOpen U
  hV : IsOpen V
  hUc : IsCompact (closure U)
  hVc : IsCompact (closure V)
  hUR : closure U ⊆ R
  hVR : closure V ⊆ R
  hUΩ : U ⊆ (Ω : Set (Space (m+1)))
  hVΩ : V ⊆ (Ω : Set (Space (m+1)))
  separated : Disjoint (closure U) (closure V)
  kernel : Space (m+1) × Space (m+1) → ℝ
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) kernel (V ×ˢ U)
  colLp : ∀ x ∈ V, MemLp (fun y => kernel (x,y)) 2 (SobolevSpace.domainMeasure (m+1) U)
  rowLp : ∀ y ∈ U, MemLp (fun x => kernel (x,y)) 2 (SobolevSpace.domainMeasure (m+1) V)
  sourceRepresentation : ∀ F : DerivLp (m+1) 2 U, ∃ f : Space (m+1) → ℝ,
    ContDiffOn ℝ (⊤ : ℕ∞) f V ∧
    f =ᵐ[SobolevSpace.domainMeasure (m+1) V]
      (wkpBaseCoordinateCLM (restrictCLM hV.measurableSet hVΩ
        (S (sourceExtension Ω U hU.measurableSet F))) : Space (m+1) → ℝ) ∧
    ∀ x ∈ V, Integrable (fun y => kernel (x,y) * F y) (SobolevSpace.domainMeasure (m+1) U) ∧
      (∫ y, kernel (x,y) * F y ∂SobolevSpace.domainMeasure (m+1) U) = f x
  reverseRepresentation : ∀ G : DerivLp (m+1) 2 V, ∃ g : Space (m+1) → ℝ,
    ContDiffOn ℝ (⊤ : ℕ∞) g U ∧
    g =ᵐ[SobolevSpace.domainMeasure (m+1) U]
      (wkpBaseCoordinateCLM (restrictCLM hU.measurableSet hUΩ
        (S (sourceExtension Ω V hV.measurableSet G))) : Space (m+1) → ℝ) ∧
    ∀ y ∈ U, Integrable (fun x => kernel (x,y) * G x) (SobolevSpace.domainMeasure (m+1) V) ∧
      (∫ x, kernel (x,y) * G x ∂SobolevSpace.domainMeasure (m+1) V) = g y
  columnPDE : ∀ x ∈ V, ∀ y ∈ U, (∑ i : Fin (m+1), PDE.partialDeriv i
    (fun z => fluxDerivative p (γ z) (a z) (gradient (fun w => kernel (x,w)) z) i) y) = 0
  rowPDE : ∀ y ∈ U, ∀ x ∈ V, (∑ i : Fin (m+1), PDE.partialDeriv i
    (fun z => fluxDerivative p (γ z) (a z) (gradient (fun w => kernel (w,y)) z) i) x) = 0

local notation "Rect" => PhysicalKernelRectangle Ω p γ a S

 def PhysicalKernelRectangle.flip {R : Set (Space (m+1))} (r : Rect R) : Rect R where
  U := r.V
  V := r.U
  hU := r.hV
  hV := r.hU
  hUc := r.hVc
  hVc := r.hUc
  hUR := r.hVR
  hVR := r.hUR
  hUΩ := r.hVΩ
  hVΩ := r.hUΩ
  separated := r.separated.symm
  kernel := fun q => r.kernel (q.2,q.1)
  smooth := r.smooth.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ hq => ⟨hq.2,hq.1⟩)
  colLp := r.rowLp
  rowLp := r.colLp
  sourceRepresentation := r.reverseRepresentation
  reverseRepresentation := r.sourceRepresentation
  columnPDE := r.rowPDE
  rowPDE := r.columnPDE

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
 theorem PhysicalKernelRectangle.agree {R : Set (Space (m+1))} (r s : Rect R) :
    EqOn r.kernel s.kernel ((r.V ∩ s.V) ×ˢ (r.U ∩ s.U)) :=
  @physical_inverse_kernels_agree m (Ω : Set (Space (m+1))) S r.U s.U r.V s.V r.hU s.hU r.hV s.hV
    r.hUΩ s.hUΩ r.hVΩ s.hVΩ r.kernel s.kernel r.smooth.continuousOn s.smooth.continuousOn
    r.colLp s.colLp r.sourceRepresentation s.sourceRepresentation

 theorem exists_physical_kernel_rectangle_at
    (R : Set (Space (m+1))) (hR : IsOpen R) (hRΩ : R ⊆ (Ω : Set (Space (m+1))))
    (c C N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 < N)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ R) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a R)
    (hlo : ∀ z ∈ R, c ≤ γ z) (hhi : ∀ z ∈ R, γ z ≤ C)
    (hane : ∀ z ∈ R, a z ≠ 0) (hahi : ∀ z ∈ R, ‖a z‖ ≤ N)
    (hsource : ∀ F : DerivLp (m+1) 2 (Ω : Set (Space (m+1))), ∀ ψ : SmoothTest Ω,
      (∀ y ∈ tsupport (ψ : Space (m+1) → ℝ), a y ≠ 0) →
      (∫ y, ⟪fluxDerivative p (γ y) (a y) (wkpGradientCLM (S F) y),
        gradient (ψ : Space (m+1) → ℝ) y⟫_ℝ ∂domainMeasure Ω) =
        ∫ y, F y * ψ y ∂domainMeasure Ω)
    (hsym : ∀ F G : DerivLp (m+1) 2 (Ω : Set (Space (m+1))),
      ⟪wkpBaseCoordinateCLM (S F),G⟫_ℝ = ⟪F,wkpBaseCoordinateCLM (S G)⟫_ℝ)
    (x y : Space (m+1)) (hx : x ∈ R) (hy : y ∈ R) (hne : x ≠ y) :
    ∃ r : Rect R, x ∈ r.V ∧ y ∈ r.U := by
  obtain ⟨δU,δV,U,V,hU,hV,hδU,hδV,hyU,hxV,hUc,hVc,hUR,hVR,hsep,hbandU,hbandV⟩ :=
    exists_disjoint_noncritical_windows R hR a ha.continuousOn hane x y hx hy hne
  have hUΩ : U ⊆ (Ω : Set (Space (m+1))) := subset_closure.trans (hUR.trans hRΩ)
  have hVΩ : V ⊆ (Ω : Set (Space (m+1))) := subset_closure.trans (hVR.trans hRΩ)
  have hUsub : U ⊆ R := subset_closure.trans hUR
  have hVsub : V ⊆ R := subset_closure.trans hVR
  obtain ⟨K,hK,hcol,hrow,hforward,hreverse,hPDEcol,hPDErow⟩ :=
    exists_physical_window_joint_kernel Ω S U V hU hV hUΩ hVΩ
      (hsep.mono subset_closure subset_closure) p c C δU δV N hp hc hC hδU hδV hN γ a
      (hγ.mono hUsub) (ha.mono hUsub) (hγ.mono hVsub) (ha.mono hVsub)
      (fun z hz => hlo z (hUsub hz)) (fun z hz => hhi z (hUsub hz)) hbandU
      (fun z hz => hahi z (hUsub hz)) (fun z hz => hlo z (hVsub hz))
      (fun z hz => hhi z (hVsub hz)) hbandV (fun z hz => hahi z (hVsub hz)) hsource hsym
  let r : Rect R :=
    { U := U
      V := V
      hU := hU
      hV := hV
      hUc := hUc
      hVc := hVc
      hUR := hUR
      hVR := hVR
      hUΩ := hUΩ
      hVΩ := hVΩ
      separated := hsep
      kernel := K
      smooth := hK
      colLp := hcol
      rowLp := hrow
      sourceRepresentation := hforward
      reverseRepresentation := hreverse
      columnPDE := hPDEcol
      rowPDE := hPDErow }
  exact ⟨r,hxV,hyU⟩

end WeightedCalderon.GreenSource
end
