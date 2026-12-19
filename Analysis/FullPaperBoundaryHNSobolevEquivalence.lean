module
public import FullPaperBoundaryHNClosedGraph
/-! Complete carrier equivalence for the literal pure boundary H^N space.
Both rough recovery directions are constructed; base injectivity uses
actual weak-derivative uniqueness, and closed graph lifting produces
the genuine continuous linear equivalence. No membership/closed-range
certificate is supplied. Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.C1
open WeightedCalderon.BoundarySobolev
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_boundaryHN_of_source {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D) (N : ℕ) :
    letI := smoothBoundaryAtlasToNative D A
    ∀ u : boundaryIntegerGraph m N (D.carrier : Set (Space (m+1))),
      ∃ v : BoundaryHN D A N,
        boundaryHNBase D A N v=
          boundaryIntegerBase m N (D.carrier : Set (Space (m+1))) u := by
  letI := smoothBoundaryAtlasToNative D A
  intro u
  let r : BoundaryHNRaw D A N := WithLp.toLp 2
    (boundaryIntegerBase m N (D.carrier : Set (Space (m+1))) u,
      WithLp.toLp 2 (fun i : Fin A.N =>
        (boundaryIntegerCoordinate m N (D.carrier : Set (Space (m+1))) i u :
          WkpAmbientOn m N 2 univ)))
  have hr : r∈sourceBoundaryHNRawSubmodule D A N := by
    apply (sourceBoundaryHNRawSubmodule_mem_iff D A N r).mpr
    intro i
    exact ⟨(boundaryIntegerCoordinate m N (D.carrier : Set (Space (m+1))) i u).property,
      (boundaryIntegerCoordinate_base m N (D.carrier : Set (Space (m+1))) u i).symm⟩
  have hp : r∈boundaryHNSubmodule D A N := by
    rw [boundaryHNSubmodule_eq_source_graph]
    exact hr
  exact ⟨⟨r,hp⟩,rfl⟩

theorem exists_source_of_boundaryHN {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D) (N : ℕ) :
    letI := smoothBoundaryAtlasToNative D A
    ∀ u : BoundaryHN D A N,
      ∃ v : boundaryIntegerGraph m N (D.carrier : Set (Space (m+1))),
        boundaryIntegerBase m N (D.carrier : Set (Space (m+1))) v=
          boundaryHNBase D A N u := by
  letI := smoothBoundaryAtlasToNative D A
  intro u
  have hu : u.val∈sourceBoundaryHNRawSubmodule D A N := by
    rw [←boundaryHNSubmodule_eq_source_graph]
    exact u.property
  have hs := (sourceBoundaryHNRawSubmodule_mem_iff D A N u.val).mp hu
  let J (i : Fin A.N) : WholeIntegerSobolev m N :=
    ⟨sourceBoundaryHNRawJet D A N i u.val,(hs i).1⟩
  let r : BoundaryIntegerAmbient m N (D.carrier : Set (Space (m+1))) :=
    WithLp.toLp 2 (boundaryHNBase D A N u,WithLp.toLp 2 J)
  have hr : r∈boundaryIntegerGraph m N (D.carrier : Set (Space (m+1))) :=
    (finiteObservationGraph_mem_iff _ _ _ _ r).mpr (fun i => (hs i).2)
  exact ⟨⟨r,hr⟩,rfl⟩

theorem boundaryHNBase_injective {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D) (N : ℕ) :
    Function.Injective (boundaryHNBase D A N) := by
  letI := smoothBoundaryAtlasToNative D A
  intro u v huv
  have hu : u.val∈sourceBoundaryHNRawSubmodule D A N := by
    rw [←boundaryHNSubmodule_eq_source_graph]
    exact u.property
  have hv : v.val∈sourceBoundaryHNRawSubmodule D A N := by
    rw [←boundaryHNSubmodule_eq_source_graph]
    exact v.property
  have hsU := (sourceBoundaryHNRawSubmodule_mem_iff D A N u.val).mp hu
  have hsV := (sourceBoundaryHNRawSubmodule_mem_iff D A N v.val).mp hv
  change sourceBoundaryHNRawBase D A N u.val=sourceBoundaryHNRawBase D A N v.val at huv
  apply Subtype.ext
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  apply Prod.ext huv
  apply PiLp.ext
  intro i
  let Ju : WholeIntegerSobolev m N :=
    ⟨sourceBoundaryHNRawJet D A N i u.val,(hsU i).1⟩
  let Jv : WholeIntegerSobolev m N :=
    ⟨sourceBoundaryHNRawJet D A N i v.val,(hsV i).1⟩
  have hb : wholeIntegerBase m N Ju=wholeIntegerBase m N Jv :=
    ((hsU i).2.symm).trans
      ((congrArg
        (Fractional.localizedBoundaryCoordinates (Ω:=(D.carrier : Set (Space (m+1))))
          (hΩ:=smoothBoundaryAtlasToNative D A) 2 i) huv).trans (hsV i).2)
  exact congrArg Subtype.val (wholeIntegerBase_injective m N hb)

theorem exists_boundaryHN_source_equivalence {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D) (N : ℕ) :
    letI := smoothBoundaryAtlasToNative D A
    ∃ e : boundaryIntegerGraph m N (D.carrier : Set (Space (m+1))) ≃L[ℝ] BoundaryHN D A N,
      ∀ u,boundaryHNBase D A N (e u)=
        boundaryIntegerBase m N (D.carrier : Set (Space (m+1))) u := by
  letI := smoothBoundaryAtlasToNative D A
  obtain ⟨F,hF⟩ := ContinuousLinearMap.exists_lift_of_injective
    (boundaryHNBase D A N)
    (boundaryIntegerBase m N (D.carrier : Set (Space (m+1))))
    (boundaryHNBase_injective D A N) (exists_boundaryHN_of_source D A N)
  obtain ⟨G,hG⟩ := ContinuousLinearMap.exists_lift_of_injective
    (boundaryIntegerBase m N (D.carrier : Set (Space (m+1))))
    (boundaryHNBase D A N)
    (boundaryIntegerBase_injective m N (D.carrier : Set (Space (m+1))))
    (exists_source_of_boundaryHN D A N)
  have hFPoint (u) : boundaryHNBase D A N (F u)=
      boundaryIntegerBase m N (D.carrier : Set (Space (m+1))) u :=
    congrArg (fun L : boundaryIntegerGraph m N (D.carrier : Set (Space (m+1))) →L[ℝ]
      Lp ℝ 2 (boundarySurfaceMeasure D) => L u) hF
  have hGPoint (u) : boundaryIntegerBase m N (D.carrier : Set (Space (m+1))) (G u)=
      boundaryHNBase D A N u :=
    congrArg (fun L : BoundaryHN D A N →L[ℝ] Lp ℝ 2 (boundarySurfaceMeasure D) => L u) hG
  have hGF (u) : G (F u)=u :=
    boundaryIntegerBase_injective m N (D.carrier : Set (Space (m+1)))
      ((hGPoint (F u)).trans (hFPoint u))
  have hFG (u) : F (G u)=u :=
    boundaryHNBase_injective D A N ((hFPoint (G u)).trans (hGPoint u))
  let e : boundaryIntegerGraph m N (D.carrier : Set (Space (m+1))) ≃L[ℝ] BoundaryHN D A N :=
    { toLinearEquiv := { F.toLinearMap with invFun := G,left_inv := hGF,right_inv := hFG }
      continuous_toFun := F.continuous
      continuous_invFun := G.continuous }
  exact ⟨e,hFPoint⟩

end PalomarPaper
end
