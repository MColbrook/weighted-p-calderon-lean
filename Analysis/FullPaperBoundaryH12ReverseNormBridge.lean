module
public import FullPaperBoundaryH12NormBridge
public import FullPaperLocalH12ReverseNormBridge
/-! Genuine reverse norm control for EVERY actual smooth boundary atlas.
The actual source lift followed by the other atlas's actual fractional trace
constructs the reverse bounded map and preserves the SAME physical value.
Each real finite graph component is controlled before summing the displayed
full Gagliardo norm. No reverse-continuity or atlas-compatibility certificate.
Codex AI, attributed pinned trace/lift invariance. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon SobolevSpace MeasureTheory Set
open SobolevSpace.Trace.C1
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

def nativeBoundaryH12ReverseAtlasTransfer {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D) :
    WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ) →L[ℝ]
      BoundaryFractional.Space (Ω := (D.carrier : Set (Space (m+1))))
        (atlas := smoothBoundaryAtlasToNative D A) (2 : ℝ) :=
  letI := smoothBoundaryAtlasToNative D A
  (BoundaryFractional.fractionalTraceOperator (2 : ℝ) (by norm_num)).comp
    (BoundaryFractional.lift (atlas := (toSourceDomain D).geometricAtlas)
      (2 : ℝ) (by norm_num))

theorem nativeBoundaryH12ReverseAtlasTransfer_value {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (F : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ)) :
    BoundaryFractional.physicalValue (atlas := smoothBoundaryAtlasToNative D A)
      2 (nativeBoundaryH12ReverseAtlasTransfer D A F)=
        WeakProblem.boundaryValue (toSourceDomain D) F := by
  let Ds := toSourceDomain D
  let AA := smoothBoundaryAtlasToNative D A
  letI := AA
  dsimp only [nativeBoundaryH12ReverseAtlasTransfer,ContinuousLinearMap.comp_apply]
  rw [BoundaryFractional.physicalValue_fractionalTraceOperator]
  calc
    _ = traceLp (hΩ := Ds.geometricAtlas) 2
        (BoundaryFractional.lift (atlas := Ds.geometricAtlas) 2 (by norm_num) F) :=
      congrArg (fun T => T
        (BoundaryFractional.lift (atlas := Ds.geometricAtlas) 2 (by norm_num) F))
        (traceLp_eq_of_atlases AA Ds.geometricAtlas (2 : ℝ))
    _ = _ := BoundaryFractional.trace_lift (atlas := Ds.geometricAtlas)
      2 (by norm_num) F

theorem boundaryH12AtlasNorm_le_native_atlas_norm {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (F : BoundaryFractional.Space (Ω := (D.carrier : Set (Space (m+1))))
      (atlas := smoothBoundaryAtlasToNative D A) (2 : ℝ))
    (f : frontier (D.carrier : Set (Space (m+1)))→ℝ)
    (hF : (BoundaryFractional.physicalValue
      (atlas := smoothBoundaryAtlasToNative D A) 2 F : Space (m+1)→ℝ)
        =ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D f) :
    boundaryH12AtlasNorm D A f ≤ (1+2*(A.N : ℝ))*‖F‖ := by
  letI := smoothBoundaryAtlasToNative D A
  have hSq : ‖F‖^2=‖BoundaryFractional.physicalValue 2 F‖^2+
      ∑ i : Fin A.N,‖BoundaryFractional.chartValue 2 i F‖^2 := by
    simpa only [Real.rpow_ofNat] using! (BoundaryFractional.norm_rpow 2 (by norm_num) F)
  have hSum0 : 0 ≤ ∑ i : Fin A.N,‖BoundaryFractional.chartValue 2 i F‖^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hPhysicalLe : ‖BoundaryFractional.physicalValue 2 F‖≤‖F‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg F)).mp
    linarith
  have hChartLe (i : Fin A.N) : ‖BoundaryFractional.chartValue 2 i F‖≤‖F‖ := by
    have hSingle : ‖BoundaryFractional.chartValue 2 i F‖^2 ≤
        ∑ j : Fin A.N,‖BoundaryFractional.chartValue 2 j F‖^2 :=
      Finset.single_le_sum (f := fun j : Fin A.N => ‖BoundaryFractional.chartValue 2 j F‖^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg F)).mp
    nlinarith [sq_nonneg ‖BoundaryFractional.physicalValue 2 F‖]
  have hLocal (i : Fin A.N) :
      localH12Norm (boundaryLocalizedCoordinate D A f i)≤2*‖F‖ := by
    have hPull := boundary_localized_coordinate_of_Lp_ae D A f
      (BoundaryFractional.physicalValue 2 F) hF i
    have hRep : (Fractional.GagliardoSpace.toLp m (1-1/(2 : ℝ)) univ
        (BoundaryFractional.chartValue 2 i F) : Space m→ℝ)
          =ᵐ[volume] boundaryLocalizedCoordinate D A f i := by
      have hg := BoundaryFractional.localValue_coe_ae m 2
        (BoundaryFractional.chartValue 2 i F)
      rw [BoundaryFractional.physical_chartValue 2 i F] at hg
      exact hg.symm.trans hPull
    exact (localH12Norm_le_two_native_norm _ _ hRep).trans
      (mul_le_mul_of_nonneg_left (hChartLe i) (by norm_num))
  have hPhysical : ‖BoundaryFractional.physicalValue 2 F‖=
      (eLpNorm (boundaryZeroExtension D f) 2 (boundarySurfaceMeasure D)).toReal := by
    rw [Lp.norm_def]
    apply congrArg ENNReal.toReal
    calc
      _ = eLpNorm (boundaryZeroExtension D f) (ENNReal.ofReal (2 : ℝ))
          (boundarySurfaceMeasure D) := eLpNorm_congr_ae hF
      _ = _ := by norm_num
  calc
    boundaryH12AtlasNorm D A f =
        ‖BoundaryFractional.physicalValue 2 F‖+
          ∑ i : Fin A.N,localH12Norm (boundaryLocalizedCoordinate D A f i) := by
      rw [hPhysical]
      rfl
    _ ≤ ‖F‖+∑ _i : Fin A.N,(2*‖F‖) :=
      add_le_add hPhysicalLe (Finset.sum_le_sum (fun i _ => hLocal i))
    _ = (1+2*(A.N : ℝ))*‖F‖ := by simp;ring

theorem exists_boundaryH12Atlas_norm_bound_by_native {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D) :
    ∃ C : ℝ,0≤C ∧
      ∀ (F : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ))
        (f : frontier (D.carrier : Set (Space (m+1)))→ℝ),
      (WeakProblem.boundaryValue (toSourceDomain D) F : Space (m+1)→ℝ)
        =ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D f →
      boundaryH12AtlasNorm D A f≤C*‖F‖ := by
  let B := nativeBoundaryH12ReverseAtlasTransfer D A
  have hB0 : 0≤‖B‖ := by simpa only [B] using! (norm_nonneg B)
  have hK0 : 0≤1+2*(A.N : ℝ) := by positivity
  refine ⟨(1+2*(A.N : ℝ))*‖B‖,mul_nonneg hK0 hB0,?_⟩
  intro F f hF
  have hRep : (BoundaryFractional.physicalValue
      (atlas := smoothBoundaryAtlasToNative D A) 2 (B F) : Space (m+1)→ℝ)
        =ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D f := by
    rw [nativeBoundaryH12ReverseAtlasTransfer_value]
    exact hF
  calc
    _ ≤ (1+2*(A.N : ℝ))*‖B F‖ :=
      boundaryH12AtlasNorm_le_native_atlas_norm D A (B F) f hRep
    _ ≤ (1+2*(A.N : ℝ))*(‖B‖*‖F‖) :=
      mul_le_mul_of_nonneg_left (B.le_opNorm F) hK0
    _ = _ := by ring

end PalomarPaper
end
