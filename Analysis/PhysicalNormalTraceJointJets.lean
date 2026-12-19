module
public import ClosedTargetCompactJetComposition
public import ClosedProductSpatialDerivative
public import SmoothDomainClosureUniqueDiff

/-! Actual normal-curve trace jets of a genuine relative-smooth physical
family. The true boundary chart/side places the face in closure(D), the
physical derivative equals the SAME full within derivative, and closed-target
Faa di Bruno plus bilinear evaluation bound every full frequency/tangential jet.
No boundary readout or derivative estimate is inserted. Codex AI
Codex AI; attributed actual chart geometry/Mathlib chains reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.DistributionRegularity
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

def physicalFamilyNormalTrace
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (f : P × X (n+1) → ℝ) (q : P × X n) : ℝ :=
  deriv (fun t : ℝ => f (q.1,E (signedLayerCoordinates (q.2,t)))) 0

theorem exists_closed_product_physical_normal_trace_jet_budget
    (D : SmoothBoundedDomain (n+1))
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    {J : Set (P × X n)} (hJ : IsCompact J)
    (hJU : J⊆(univ : Set P) ×ˢ {y | signedLayerCoordinates (y,(0:ℝ))∈E.source})
    (N : ℕ) :
    let S := (univ : Set P) ×ˢ closure (D.carrier : Set (X (n+1)))
    let U := (univ : Set P) ×ˢ {y | signedLayerCoordinates (y,(0:ℝ))∈E.source}
    ∃ A : ℝ,0≤A ∧ ∀ (f : P × X (n+1) → ℝ),ContDiffOn ℝ ∞ f S →
      (∀ p,ContDiff ℝ ∞ (fun x => f (p,x))) →
      ∀ C W : ℝ,0≤C → 0≤W →
      (∀ q∈J,∀ i≤N+1,
        ‖iteratedFDerivWithin ℝ i f S (q.1,E (signedLayerCoordinates (q.2,0)))‖≤C*W) →
      ContDiffOn ℝ ∞ (physicalFamilyNormalTrace E f) U ∧
        ∀ q∈J,∀ j≤N,‖iteratedFDeriv ℝ j (physicalFamilyNormalTrace E f) q‖≤A*C*W := by
  dsimp only
  let S := (univ : Set P) ×ˢ closure (D.carrier : Set (X (n+1)))
  let U := (univ : Set P) ×ˢ {y | signedLayerCoordinates (y,(0:ℝ))∈E.source}
  let Z := fun q : P × X n => signedLayerCoordinates (q.2,(0:ℝ))
  let T := fun q : P × X n => (q.1,E (Z q))
  let w := signedLayerCoordinates ((0:X n),(1:ℝ))
  let c := fun q : P × X n => ((0:P),fderiv ℝ E (Z q) w)
  let B : (P × X (n+1)) →L[ℝ] ((P × X (n+1)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.id ℝ ((P × X (n+1)) →L[ℝ] ℝ)).flip
  have hZ : ContDiff ℝ ∞ Z :=
    signedLayerCoordinates.contDiff.comp (contDiff_snd.prodMk contDiff_const)
  have hT : ContDiff ℝ ∞ T := contDiff_fst.prodMk (hE.comp hZ)
  have hc : ContDiff ℝ ∞ c := contDiff_const.prodMk
    (((hE.fderiv_right (m := ∞) (by simp)).comp hZ).clm_apply contDiff_const)
  have hU : IsOpen U := isOpen_univ.prod (E.open_source.preimage
    (signedLayerCoordinates.continuous.comp (continuous_id.prodMk continuous_const)))
  have hSideInv : ∀ x∈E.symm.source,
      x∈(D.carrier : Set (X (n+1))) ↔ 0<E.symm x 0 := by
    intro x hx
    simpa only [E.right_inv hx] using hSide (E.symm x) (E.map_target hx)
  have hFace (y : X n) (hy : signedLayerCoordinates (y,(0:ℝ))∈E.source) :
      E (signedLayerCoordinates (y,0))∈frontier (D.carrier : Set (X (n+1))) :=
    inverse_chart_face_mem_frontier (D.carrier : Set (X (n+1))) E.symm 0 hSideInv
      (signedLayerCoordinates (y,0)) ⟨hy,signedLayerCoordinates_height (y,0)⟩
  have hTU : MapsTo T U S := fun q hq =>
    ⟨mem_univ _,frontier_subset_closure (hFace q.2 hq.2)⟩
  have hUnique : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (smoothDomain_uniqueDiffOn_closure D)
  obtain ⟨A,hA,hRead⟩ := exists_compact_closed_target_bilinear_readout_jet_budget
    hU hUnique hJ hJU T hT.contDiffOn hTU c hc.contDiffOn B N
  refine ⟨A,hA,?_⟩
  intro f hf hSlice C W hC hW hBounds
  let F := fderivWithin ℝ f S
  have hF : ContDiffOn ℝ ∞ F S := hf.fderivWithin hUnique (by simp)
  have hB := hRead F hF C W hC hW (fun q hq i hi => by
    change ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ f S) S (T q)‖≤C*W
    rw [norm_iteratedFDerivWithin_fderivWithin hUnique (hTU (hJU hq))]
    exact hBounds q hq (i+1) (Nat.succ_le_succ hi))
  have he : EqOn (physicalFamilyNormalTrace E f) (fun q => B (c q) (F (T q))) U := by
    intro q hq
    have hγ0 : HasDerivAt (fun t : ℝ => signedLayerCoordinates (q.2,t)) w 0 :=
      signedLayerCoordinates.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const (0:ℝ) q.2).prodMk (hasDerivAt_id (0:ℝ)))
    have hγ := (hE.differentiable (by simp) (Z q)).hasFDerivAt.comp_hasDerivAt 0 hγ0
    have hId := closed_product_normal_curve_derivative (smoothDomain_uniqueDiffOn_closure D)
      f hf q.1 (fun t : ℝ => E (signedLayerCoordinates (q.2,t))) _ hγ
      (frontier_subset_closure (hFace q.2 hq.2))
      ((hSlice q.1).differentiable (by simp) (E (Z q)))
    exact hId
  have hSmooth : ContDiffOn ℝ ∞ (fun q => B (c q) (F (T q))) U := by
    change ContDiffOn ℝ ∞ (fun q => (F (T q)) (c q)) U
    exact (hF.comp hT.contDiffOn hTU).clm_apply hc.contDiffOn
  refine ⟨hSmooth.congr he,?_⟩
  intro q hq j hj
  have hEq : physicalFamilyNormalTrace E f=ᶠ[nhds q](fun q => B (c q) (F (T q))) :=
    Filter.mem_of_superset (hU.mem_nhds (hJU hq)) he
  rw [(hEq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hB q hq j hj

end WeightedCalderon.GreenSource
