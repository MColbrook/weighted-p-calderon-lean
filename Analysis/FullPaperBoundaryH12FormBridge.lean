module
public import FullPaperBoundaryH12NormBridge
/-! Full rough H^(1/2) forms from actual native bounded bilinear forms.
All operations and almost-everywhere invariance are derived from the injective
physical trace value. The same datum is used in both slots; the atlas norm
bound applies before every rough boundary representative. AI
Codex AI, reusing the attributed complete trace construction. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem boundaryZeroExtension_add {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (f g : frontier (D.carrier : Set (Space (m+1))) → ℝ) :
    boundaryZeroExtension D (f+g)=boundaryZeroExtension D f+boundaryZeroExtension D g := by
  funext x
  by_cases hx : x∈frontier (D.carrier : Set (Space (m+1)))
  · simp [boundaryZeroExtension,hx]
  · simp [boundaryZeroExtension,hx]

theorem boundaryZeroExtension_smul {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (c : ℝ) (f : frontier (D.carrier : Set (Space (m+1))) → ℝ) :
    boundaryZeroExtension D (c • f)=c • boundaryZeroExtension D f := by
  funext x
  by_cases hx : x∈frontier (D.carrier : Set (Space (m+1)))
  · simp [boundaryZeroExtension,hx]
  · simp [boundaryZeroExtension,hx]

def boundaryH12NativeDatum {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (f : frontier (D.carrier : Set (Space (m+1))) → ℝ) :
    WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ) := by
  classical
  exact if hf : MemBoundaryH12 D f then
    Classical.choose ((memBoundaryH12_iff_exists_native_boundaryDatum D f).mp hf)
    else 0

theorem boundaryH12NativeDatum_value {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (f : frontier (D.carrier : Set (Space (m+1))) → ℝ) (hf : MemBoundaryH12 D f) :
    (WeakProblem.boundaryValue (toSourceDomain D) (boundaryH12NativeDatum D f) :
      Space (m+1) → ℝ) =ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D f := by
  classical
  unfold boundaryH12NativeDatum
  rw [dif_pos hf]
  exact Classical.choose_spec ((memBoundaryH12_iff_exists_native_boundaryDatum D f).mp hf)

theorem boundaryH12NativeDatum_eq {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (f : frontier (D.carrier : Set (Space (m+1))) → ℝ) (hf : MemBoundaryH12 D f)
    (F : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ))
    (hF : (WeakProblem.boundaryValue (toSourceDomain D) F : Space (m+1) → ℝ)
      =ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D f) :
    boundaryH12NativeDatum D f=F := by
  apply WeakProblem.boundaryValue_injective (toSourceDomain D)
  apply Lp.ext
  exact (boundaryH12NativeDatum_value D f hf).trans hF.symm

theorem memBoundaryH12_add_and_datum {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (f g : frontier (D.carrier : Set (Space (m+1))) → ℝ)
    (hf : MemBoundaryH12 D f) (hg : MemBoundaryH12 D g) :
    MemBoundaryH12 D (f+g) ∧
      boundaryH12NativeDatum D (f+g)=boundaryH12NativeDatum D f+boundaryH12NativeDatum D g := by
  let Ds := toSourceDomain D
  have hVal : (WeakProblem.boundaryValue Ds
      (boundaryH12NativeDatum D f+boundaryH12NativeDatum D g) : Space (m+1) → ℝ)
      =ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D (f+g) := by
    rw [map_add]
    filter_upwards [Lp.coeFn_add (WeakProblem.boundaryValue Ds (boundaryH12NativeDatum D f))
      (WeakProblem.boundaryValue Ds (boundaryH12NativeDatum D g)),
      boundaryH12NativeDatum_value D f hf,boundaryH12NativeDatum_value D g hg]
      with x hx hfx hgx
    calc
      _ = WeakProblem.boundaryValue Ds (boundaryH12NativeDatum D f) x+
        WeakProblem.boundaryValue Ds (boundaryH12NativeDatum D g) x := by
          simpa only [Pi.add_apply] using hx
      _ = boundaryZeroExtension D f x+boundaryZeroExtension D g x := by rw [hfx,hgx]
      _ = _ := (congrFun (boundaryZeroExtension_add D f g) x).symm
  have hMem := (memBoundaryH12_iff_exists_native_boundaryDatum D (f+g)).mpr
    ⟨boundaryH12NativeDatum D f+boundaryH12NativeDatum D g,hVal⟩
  exact ⟨hMem,boundaryH12NativeDatum_eq D (f+g) hMem _ hVal⟩

theorem memBoundaryH12_smul_and_datum {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (c : ℝ) (f : frontier (D.carrier : Set (Space (m+1))) → ℝ)
    (hf : MemBoundaryH12 D f) :
    MemBoundaryH12 D (c • f) ∧
      boundaryH12NativeDatum D (c • f)=c • boundaryH12NativeDatum D f := by
  let Ds := toSourceDomain D
  have hVal : (WeakProblem.boundaryValue Ds (c • boundaryH12NativeDatum D f) :
      Space (m+1) → ℝ) =ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D (c • f) := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (WeakProblem.boundaryValue Ds
      (boundaryH12NativeDatum D f)),boundaryH12NativeDatum_value D f hf]
      with x hx hfx
    calc
      _ = c • WeakProblem.boundaryValue Ds (boundaryH12NativeDatum D f) x := by
        simpa only [Pi.smul_apply] using hx
      _ = c • boundaryZeroExtension D f x := by rw [hfx]
      _ = _ := (congrFun (boundaryZeroExtension_smul D c f) x).symm
  have hMem := (memBoundaryH12_iff_exists_native_boundaryDatum D (c • f)).mpr
    ⟨c • boundaryH12NativeDatum D f,hVal⟩
  exact ⟨hMem,boundaryH12NativeDatum_eq D (c • f) hMem _ hVal⟩

theorem boundaryH12NativeDatum_eq_of_ae {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (f g : frontier (D.carrier : Set (Space (m+1))) → ℝ)
    (hf : MemBoundaryH12 D f) (hg : MemBoundaryH12 D g)
    (hfg : boundaryZeroExtension D f =ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D g) :
    boundaryH12NativeDatum D f=boundaryH12NativeDatum D g := by
  apply WeakProblem.boundaryValue_injective (toSourceDomain D)
  apply Lp.ext
  exact ((boundaryH12NativeDatum_value D f hf).trans hfg).trans
    (boundaryH12NativeDatum_value D g hg).symm

def boundaryH12FormOfNative {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (Q : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ) →L[ℝ]
      StrongDual ℝ (WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ)))
    (f g : frontier (D.carrier : Set (Space (m+1))) → ℝ) : ℝ :=
  Q (boundaryH12NativeDatum D f) (boundaryH12NativeDatum D g)

theorem boundaryH12AtlasNorm_nonneg {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (f : frontier (D.carrier : Set (Space (m+1))) → ℝ) :
    0 ≤ boundaryH12AtlasNorm D A f :=
  add_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg (fun _ _ => add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))

theorem boundaryH12FormOfNative_bounded_symmetric {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (Q : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ) →L[ℝ]
      StrongDual ℝ (WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ)))
    (hSym : ∀ F G,Q F G=Q G F)
    (hNativeBound : ∃ C : ℝ,0 ≤ C ∧ ∀ F G,|Q F G| ≤ C*‖F‖*‖G‖) :
    IsBoundedSymmetricBoundaryH12Form D A (boundaryH12FormOfNative D Q) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro f g _ _
    exact hSym _ _
  · intro f g h hf hg _hh
    have hAdd := (memBoundaryH12_add_and_datum D f g hf hg).2
    simp only [boundaryH12FormOfNative,hAdd,map_add,ContinuousLinearMap.add_apply]
    exact ⟨True.intro,True.intro⟩
  · intro c f g hf hg
    have hcf := (memBoundaryH12_smul_and_datum D c f hf).2
    have hcg := (memBoundaryH12_smul_and_datum D c g hg).2
    simp only [boundaryH12FormOfNative,hcf,hcg,map_smul,ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    exact ⟨True.intro,True.intro⟩
  · intro f f' g g' hf hf' hg hg' hff' hgg'
    unfold boundaryH12FormOfNative
    rw [boundaryH12NativeDatum_eq_of_ae D f f' hf hf' hff',
      boundaryH12NativeDatum_eq_of_ae D g g' hg hg' hgg']
  · obtain ⟨CQ,hCQ,hQBound⟩ := hNativeBound
    obtain ⟨C,hC,hBound⟩ := exists_native_boundaryH12_norm_bound D A
    refine ⟨CQ*C^2,mul_nonneg hCQ (sq_nonneg _),?_⟩
    intro f g hf hg
    have hfBound := hBound (boundaryH12NativeDatum D f) f
      (boundaryH12NativeDatum_value D f hf)
    have hgBound := hBound (boundaryH12NativeDatum D g) g
      (boundaryH12NativeDatum_value D g hg)
    have hProd := mul_le_mul hfBound hgBound (norm_nonneg _)
      (mul_nonneg hC (boundaryH12AtlasNorm_nonneg D A f))
    calc
      |boundaryH12FormOfNative D Q f g| ≤
          CQ*‖boundaryH12NativeDatum D f‖*‖boundaryH12NativeDatum D g‖ :=
        hQBound _ _
      _ = CQ*(‖boundaryH12NativeDatum D f‖*‖boundaryH12NativeDatum D g‖) :=
        mul_assoc _ _ _
      _ ≤ CQ*((C*boundaryH12AtlasNorm D A f)*(C*boundaryH12AtlasNorm D A g)) :=
        mul_le_mul_of_nonneg_left hProd hCQ
      _ = (CQ*C^2)*boundaryH12AtlasNorm D A f*boundaryH12AtlasNorm D A g := by ring

end PalomarPaper
end
