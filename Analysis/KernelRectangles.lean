module

public import RegularReadingFrames
public import KernelRectangleCompatibility

/-! Concrete records of the constructed two-sided inverse-kernel
rectangles. The existence theorem below constructs every field from
actual anchored readings and actual weighted adjoints; no rectangle or
desired analytic conclusion is a source hypothesis. The record is only
output bookkeeping for the subsequent gluing proof. Its flip and overlap
agreement retain actual source operators and both variable equations.
Fixed-background closure continuity and smoothness on the regular region
remain displayed. New construction: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource WeightedCalderon.Accessibility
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

 structure KernelRectangle (R : Set (Space (m+1))) where
  U : Set (Space (m+1))
  V : Set (Space (m+1))
  hU : IsOpen U
  hV : IsOpen V
  hUc : IsCompact (closure U)
  hVc : IsCompact (closure V)
  hUR : closure U ⊆ R
  hVR : closure V ⊆ R
  hUΩ : U ⊆ (D.carrier : Set (Space (m+1)))
  hVΩ : V ⊆ (D.carrier : Set (Space (m+1)))
  separated : Disjoint (closure U) (closure V)
  I : (M).toSubmodule →L[ℝ] H¹(U)
  J : (M).toSubmodule →L[ℝ] H¹(V)
  hi : ∀ ψ : SmoothTest D.carrier, I (e ψ) = testRestriction D U hU ψ
  hj : ∀ ψ : SmoothTest D.carrier, J (e ψ) = testRestriction D V hV ψ
  kernel : Space (m+1) × Space (m+1) → ℝ
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) kernel (V ×ˢ U)
  colLp : ∀ x ∈ V, MemLp (fun y => kernel (x,y)) 2 (SobolevSpace.domainMeasure (m+1) U)
  rowLp : ∀ y ∈ U, MemLp (fun x => kernel (x,y)) 2 (SobolevSpace.domainMeasure (m+1) V)
  sourceRepresentation : ∀ F : DerivLp (m+1) 2 U, ∃ f : Space (m+1) → ℝ,
    ContDiffOn ℝ (⊤ : ℕ∞) f V ∧
    f =ᵐ[SobolevSpace.domainMeasure (m+1) V]
      (wkpBaseCoordinateCLM (J (windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha U I
        (sourceExtension D.carrier U hU.measurableSet F))) : Space (m+1) → ℝ) ∧
    ∀ x ∈ V, Integrable (fun y => kernel (x,y) * F y) (SobolevSpace.domainMeasure (m+1) U) ∧
      (∫ y, kernel (x,y) * F y ∂SobolevSpace.domainMeasure (m+1) U) = f x
  reverseRepresentation : ∀ G : DerivLp (m+1) 2 V, ∃ g : Space (m+1) → ℝ,
    ContDiffOn ℝ (⊤ : ℕ∞) g U ∧
    g =ᵐ[SobolevSpace.domainMeasure (m+1) U]
      (wkpBaseCoordinateCLM (I (windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha V J
        (sourceExtension D.carrier V hV.measurableSet G))) : Space (m+1) → ℝ) ∧
    ∀ y ∈ U, Integrable (fun x => kernel (x,y) * G x) (SobolevSpace.domainMeasure (m+1) V) ∧
      (∫ x, kernel (x,y) * G x ∂SobolevSpace.domainMeasure (m+1) V) = g y
  columnPDE : ∀ x ∈ V, ∀ y ∈ U, (∑ i : Fin (m+1), PDE.partialDeriv i
    (fun z => fluxDerivative p (γ z) (a z) (gradient (fun w => kernel (x,w)) z) i) y) = 0
  rowPDE : ∀ y ∈ U, ∀ x ∈ V, (∑ i : Fin (m+1), PDE.partialDeriv i
    (fun z => fluxDerivative p (γ z) (a z) (gradient (fun w => kernel (w,y)) z) i) x) = 0

local notation "Rect" => KernelRectangle D C hp hC γ a hγm hγnonneg hγC ha

 def KernelRectangle.flip {R : Set (Space (m+1))} (r : Rect R) : Rect R where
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
  I := r.J
  J := r.I
  hi := r.hj
  hj := r.hi
  kernel := fun q => r.kernel (q.2,q.1)
  smooth := r.smooth.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ hq => ⟨hq.2,hq.1⟩)
  colLp := r.rowLp
  rowLp := r.colLp
  sourceRepresentation := r.reverseRepresentation
  reverseRepresentation := r.sourceRepresentation
  columnPDE := r.rowPDE
  rowPDE := r.columnPDE

 theorem KernelRectangle.agree {R : Set (Space (m+1))} (r s : Rect R) :
    EqOn r.kernel s.kernel ((r.V ∩ s.V) ×ˢ (r.U ∩ s.U)) :=
  window_inverse_kernels_agree D C hp hC γ a hγm hγnonneg hγC ha
    r.U s.U r.V s.V r.hU s.hU r.hV s.hV r.hUΩ s.hUΩ
    r.I s.I r.J s.J r.hi s.hi r.hj s.hj r.kernel s.kernel
    r.smooth.continuousOn s.smooth.continuousOn r.colLp s.colLp r.sourceRepresentation s.sourceRepresentation

 theorem exists_kernel_rectangle_at
    (c N : ℝ) (hc : 0 < c) (hN : 0 < N)
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγlo : ∀ x ∈ D.carrier, c ≤ γ x) (hγhi : ∀ x ∈ D.carrier, γ x ≤ C)
    (hahi : ∀ x ∈ D.carrier, ‖a x‖ ≤ N)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (Γ : Set (Space (m+1))) (hΓ : Γ ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hΓne : ∀ b ∈ Γ, a b ≠ 0)
    (hγR : ContDiffOn ℝ (⊤ : ℕ∞) γ (boundaryJoinedRegular D.carrier a Γ))
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a (boundaryJoinedRegular D.carrier a Γ))
    (x y : Space (m+1)) (hx : x ∈ boundaryJoinedRegular D.carrier a Γ)
    (hy : y ∈ boundaryJoinedRegular D.carrier a Γ) (hne : x ≠ y) :
    ∃ r : Rect (boundaryJoinedRegular D.carrier a Γ), x ∈ r.V ∧ y ∈ r.U := by
  obtain ⟨δU,δV,U,V,hU,hV,hδU,hδV,hyU,hxV,hUc,hVc,hUR,hVR,hsep,hbandU,hbandV,I,J,hi,hj⟩ :=
    exists_disjoint_regular_reading_frames D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne x y hx hy hne
  have hUΩ : U ⊆ (D.carrier : Set (Space (m+1))) := fun z hz =>
    (boundaryJoinedRegular_subset_regular D.carrier a Γ (hUR (subset_closure hz))).1
  have hVΩ : V ⊆ (D.carrier : Set (Space (m+1))) := fun z hz =>
    (boundaryJoinedRegular_subset_regular D.carrier a Γ (hVR (subset_closure hz))).1
  have hUVR : U ∪ V ⊆ boundaryJoinedRegular D.carrier a Γ := by
    rintro z (hz|hz)
    · exact hUR (subset_closure hz)
    · exact hVR (subset_closure hz)
  have hUVΩ : U ∪ V ⊆ (D.carrier : Set (Space (m+1))) := union_subset hUΩ hVΩ
  obtain ⟨K,hK,hcol,hrow,hforward,hreverse,hPDEcol,hPDErow⟩ :=
    exists_jointly_smooth_window_inverse_kernel D C hp hC γ a hγm hγnonneg hγC ha
      U V hU hV hUΩ hVΩ (hsep.mono subset_closure subset_closure) I J hi hj
      c δU δV N hc hδU hδV hN (hγR.mono hUVR) (haR.mono hUVR)
      (fun z hz => hγlo z (hUVΩ hz)) (fun z hz => hγhi z (hUVΩ hz)) hbandU hbandV
      (fun z hz => hahi z (hUVΩ hz))
  let r : Rect (boundaryJoinedRegular D.carrier a Γ) :=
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
      I := I
      J := J
      hi := hi
      hj := hj
      kernel := K
      smooth := hK
      colLp := hcol
      rowLp := hrow
      sourceRepresentation := hforward
      reverseRepresentation := hreverse
      columnPDE := hPDEcol
      rowPDE := hPDErow }
  exact ⟨r,hxV,hyU⟩

end WeightedCalderon.SuperquadraticSource
end
