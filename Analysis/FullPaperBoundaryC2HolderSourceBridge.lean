module
public import FullPaperBoundaryAtlasSourceBridge
/-! Both directions and the actual full topology for the pure C2,alpha boundary
space. Every genuine smooth atlas is retained; identity-on-values atlas
homeomorphisms and genuine compact scalar lifts are reused with attribution.
Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set TopologicalSpace SobolevSpace WeightedCalderon.CriticalRegularity
open scoped ContDiff NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev NativeBoundaryC2Holder {m : ℕ} (D : SmoothBoundedDomain (m+1)) (a : ℝ≥0) :=
  ActualBoundaryC2Holder
    (A := WeightedCalderon.WeakProblem.sourceBoundarySmoothAtlas (toSourceDomain D))
    (Ω := (D.carrier : Set (Space (m+1)))) a

instance nativeBoundaryC2HolderMetric {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (a : ℝ≥0) :
    MetricSpace (NativeBoundaryC2Holder D a) :=
  actualBoundaryC2HolderMetric
    (A := WeightedCalderon.WeakProblem.sourceBoundarySmoothAtlas (toSourceDomain D)) a

def fullBoundaryC2ToAtlas {m : ℕ} (D : SmoothBoundedDomain (m+1)) (a : ℝ≥0)
    (f : FullBoundaryC2Holder D a) (A : SmoothBoundaryAtlas D) :
    ActualBoundaryC2Holder (A := smoothBoundaryAtlasToNative D A)
      (Ω := (D.carrier : Set (Space (m+1)))) a := by
  refine ⟨f.1,?_⟩
  intro i
  have h := f.2 A i
  rw [boundaryLocalizedCoordinate_eq_native] at h
  exact ⟨h.1,h.2.2⟩

def fullBoundaryC2ToSource {m : ℕ} (D : SmoothBoundedDomain (m+1)) (a : ℝ≥0)
    (f : FullBoundaryC2Holder D a) : NativeBoundaryC2Holder D a := by
  have h := fullBoundaryC2ToAtlas D a f (sourceSmoothBoundaryAtlas D)
  simpa only [sourceSmoothBoundaryAtlas,smoothBoundaryAtlasToNative_fromNative] using h

def fullBoundaryC2FromSource {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (a : ℝ≥0) (ha : a≤1) (f : NativeBoundaryC2Holder D a) :
    FullBoundaryC2Holder D a := by
  refine ⟨f.1,?_⟩
  intro A i
  let g := actualBoundaryC2AtlasMap
    (WeightedCalderon.WeakProblem.sourceBoundarySmoothAtlas (toSourceDomain D))
    (smoothBoundaryAtlasToNative D A)
    (WeightedCalderon.WeakProblem.source_boundary_atlas_forward_smooth (toSourceDomain D))
    A.inverse_smooth a ha f
  have h := (actualBoundaryC2HolderFrame (A := smoothBoundaryAtlasToNative D A) g i).2
  change ContDiff ℝ 2 (actualBoundaryLocalizedCoordinate
      (A := smoothBoundaryAtlasToNative D A) f.1 i) ∧
    (∀ j : ℕ,j≤2 → ∃ M : ℝ,∀ x,
      ‖iteratedFDeriv ℝ j (actualBoundaryLocalizedCoordinate
        (A := smoothBoundaryAtlasToNative D A) f.1 i) x‖≤M) ∧
    MemHolder a (iteratedFDeriv ℝ 2 (actualBoundaryLocalizedCoordinate
      (A := smoothBoundaryAtlasToNative D A) f.1 i)) at h
  simpa only [←boundaryLocalizedCoordinate_eq_native] using h

def fullBoundaryC2SourceEquiv {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (a : ℝ≥0) (ha : a≤1) :
    FullBoundaryC2Holder D a ≃ NativeBoundaryC2Holder D a where
  toFun := fullBoundaryC2ToSource D a
  invFun := fullBoundaryC2FromSource D a ha
  left_inv f := Subtype.ext rfl
  right_inv f := Subtype.ext rfl

theorem fullBoundaryC2AtlasDistance_eq_source {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (a : ℝ≥0) (A : SmoothBoundaryAtlas D)
    (f g : FullBoundaryC2Holder D a) :
    fullBoundaryC2AtlasDistance D a A f g=
      actualBoundaryC2HolderDistance (A := smoothBoundaryAtlasToNative D A)
        (fullBoundaryC2ToAtlas D a f A) (fullBoundaryC2ToAtlas D a g A) := by
  unfold fullBoundaryC2AtlasDistance
  change (∑ i : Fin A.N,_)=∑ i : Fin A.N,_
  apply Finset.sum_congr rfl
  intro i _
  have hf : fullBoundaryC2Frame f A i=
      actualBoundaryC2HolderFrame (A := smoothBoundaryAtlasToNative D A) (fullBoundaryC2ToAtlas D a f A) i := by
    apply Subtype.ext
    exact boundaryLocalizedCoordinate_eq_native D A f.1 i
  have hg : fullBoundaryC2Frame g A i=
      actualBoundaryC2HolderFrame (A := smoothBoundaryAtlasToNative D A) (fullBoundaryC2ToAtlas D a g A) i := by
    apply Subtype.ext
    exact boundaryLocalizedCoordinate_eq_native D A g.1 i
  rw [hf,hg]
  rfl

theorem fullBoundaryC2AtlasNorm_eq_source {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (a : ℝ≥0) (A : SmoothBoundaryAtlas D)
    (f : FullBoundaryC2Holder D a) :
    fullBoundaryC2AtlasNorm D a A f=
      actualBoundaryC2HolderNorm (A := smoothBoundaryAtlasToNative D A) (fullBoundaryC2ToAtlas D a f A) := by
  unfold fullBoundaryC2AtlasNorm actualBoundaryC2HolderNorm
  apply Finset.sum_congr rfl
  intro i _
  have hf : fullBoundaryC2Frame f A i=
      actualBoundaryC2HolderFrame (A := smoothBoundaryAtlasToNative D A) (fullBoundaryC2ToAtlas D a f A) i := by
    apply Subtype.ext
    exact boundaryLocalizedCoordinate_eq_native D A f.1 i
  rw [hf]
  rfl

theorem fullBoundaryC2_selected_distance {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (a : ℝ≥0)
    (f g : FullBoundaryC2Holder D a) :
    fullBoundaryC2AtlasDistance D a (sourceSmoothBoundaryAtlas D) f g=
      dist (fullBoundaryC2ToSource D a f) (fullBoundaryC2ToSource D a g) := by
  change fullBoundaryC2AtlasDistance D a (sourceSmoothBoundaryAtlas D) f g=
    actualBoundaryC2HolderDistance
      (A := WeightedCalderon.WeakProblem.sourceBoundarySmoothAtlas (toSourceDomain D))
      (fullBoundaryC2ToSource D a f) (fullBoundaryC2ToSource D a g)
  simpa only [fullBoundaryC2ToSource,sourceSmoothBoundaryAtlas,
    smoothBoundaryAtlasToNative_fromNative] using
    fullBoundaryC2AtlasDistance_eq_source D a (sourceSmoothBoundaryAtlas D) f g

def fullBoundaryC2SourceHomeomorph {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (a : ℝ≥0) (ha : a≤1) :
    FullBoundaryC2Holder D a ≃ₜ NativeBoundaryC2Holder D a where
  toEquiv := fullBoundaryC2SourceEquiv D a ha
  continuous_toFun := by
    rw [continuous_def]
    intro U hU
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hU (fullBoundaryC2ToSource D a x) hx
    refine ⟨{g | fullBoundaryC2AtlasDistance D a (sourceSmoothBoundaryAtlas D) x g<r},
      ?_,?_,?_⟩
    · intro g hg
      apply hsub
      change dist (fullBoundaryC2ToSource D a g) (fullBoundaryC2ToSource D a x)<r
      rw [dist_comm,←fullBoundaryC2_selected_distance]
      exact hg
    · exact isOpen_generateFrom_of_mem ⟨sourceSmoothBoundaryAtlas D,x,r,hr,rfl⟩
    · change fullBoundaryC2AtlasDistance D a (sourceSmoothBoundaryAtlas D) x x<r
      rw [fullBoundaryC2_selected_distance,dist_self]
      exact hr
  continuous_invFun := by
    rw [continuous_generateFrom_iff]
    rintro U ⟨A,f,r,hr,rfl⟩
    let L := actualBoundaryC2AtlasMap
      (WeightedCalderon.WeakProblem.sourceBoundarySmoothAtlas (toSourceDomain D))
      (smoothBoundaryAtlasToNative D A)
      (WeightedCalderon.WeakProblem.source_boundary_atlas_forward_smooth (toSourceDomain D))
      A.inverse_smooth a ha
    obtain ⟨K,hK⟩ := exists_actual_boundary_C2_atlas_map_lipschitz
      (WeightedCalderon.WeakProblem.sourceBoundarySmoothAtlas (toSourceDomain D))
      (smoothBoundaryAtlasToNative D A)
      (WeightedCalderon.WeakProblem.source_boundary_atlas_forward_smooth (toSourceDomain D))
      A.inverse_smooth a ha
    letI : MetricSpace (ActualBoundaryC2Holder
        (A := smoothBoundaryAtlasToNative D A) (Ω := (D.carrier : Set (Space (m+1)))) a) :=
      actualBoundaryC2HolderMetric (A := smoothBoundaryAtlasToNative D A) a
    have hcont : Continuous (fun g : NativeBoundaryC2Holder D a =>
        dist (fullBoundaryC2ToAtlas D a f A) (L g)) :=
      continuous_const.dist hK.continuous
    have hopen : IsOpen ((fun g : NativeBoundaryC2Holder D a =>
        dist (fullBoundaryC2ToAtlas D a f A) (L g)) ⁻¹' Iio r) :=
      isOpen_Iio.preimage hcont
    convert hopen using 1
    ext g
    change fullBoundaryC2AtlasDistance D a A f (fullBoundaryC2FromSource D a ha g)<r ↔
      dist (fullBoundaryC2ToAtlas D a f A) (L g)<r
    rw [fullBoundaryC2AtlasDistance_eq_source]
    have he : fullBoundaryC2ToAtlas D a (fullBoundaryC2FromSource D a ha g) A=L g :=
      Subtype.ext rfl
    rw [he]
    rfl

theorem fullBoundaryC2SourceHomeomorph_value {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (a : ℝ≥0) (ha : a≤1)
    (f : FullBoundaryC2Holder D a) :
    (fullBoundaryC2SourceHomeomorph D a ha f).1=f.1 := rfl

theorem fullBoundaryC2_exists_actual_C1_lift {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (a : ℝ≥0) (ha : a≤1)
    (f : FullBoundaryC2Holder D a) :
    ∃ F : Space (m+1) → ℝ,ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
      ∀ P : frontier (D.carrier : Set (Space (m+1))),F P=f.1 P := by
  obtain ⟨K,_hK,hLift⟩ := exists_actual_boundary_C2_bounded_scalar_lift
    (A := WeightedCalderon.WeakProblem.sourceBoundarySmoothAtlas (toSourceDomain D))
    (WeightedCalderon.WeakProblem.source_boundary_atlas_forward_smooth (toSourceDomain D)) a ha
  obtain ⟨v,_hv,hcomp,hvalues,_hbound⟩ := hLift (fullBoundaryC2ToSource D a f)
  exact ⟨v.1,v.2.1.of_le (by norm_num),hcomp,hvalues⟩

theorem smoothBoundaryFunction_iff_source {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (f : frontier (D.carrier : Set (Space (m+1))) → ℝ) :
    SmoothBoundaryFunction D f ↔
      WeightedCalderon.WeakProblem.SourceSmoothBoundaryFunction (toSourceDomain D) f := by
  constructor
  · intro hf
    have h := hf (sourceSmoothBoundaryAtlas D)
    change ∀ i,ContDiff ℝ ∞ _ at h
    intro i
    simpa only [boundaryLocalizedCoordinate_eq_native,sourceSmoothBoundaryAtlas,
      smoothBoundaryAtlasToNative_fromNative] using h i
  · intro hf A i
    obtain ⟨H,hH,hcomp,hval⟩ :=
      (WeightedCalderon.WeakProblem.source_smooth_boundary_iff_compact_ambient
        (toSourceDomain D) f).mp hf
    have h := (actual_smooth_boundary_iff_compact_ambient
      (A := smoothBoundaryAtlasToNative D A) A.smooth A.inverse_smooth f).mpr
        ⟨H,hH,hcomp,hval⟩
    simpa only [boundaryLocalizedCoordinate_eq_native] using h i

theorem smoothBoundaryFunction_iff_compact_ambient {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (f : frontier (D.carrier : Set (Space (m+1))) → ℝ) :
    SmoothBoundaryFunction D f ↔
      ∃ H : Space (m+1) → ℝ,ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
        ∀ P : frontier (D.carrier : Set (Space (m+1))),H P=f P := by
  rw [smoothBoundaryFunction_iff_source]
  exact WeightedCalderon.WeakProblem.source_smooth_boundary_iff_compact_ambient
    (toSourceDomain D) f

end PalomarPaper
