module
public import FullPaperLocalH12NormBridge
public import FractionalTraceOperator
/-! Genuine atlas norm comparison for the full rough physical H^(1/2) space.
A bounded trace after the actual lifting transfers arbitrary atlas data to the
source atlas. The physical value is unchanged and the native graph norm is
bounded by the displayed pure surface/Gagliardo norm. Codex AI;
the attributed actual trace, lifting and finite graph norm are reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon SobolevSpace MeasureTheory Set
open SobolevSpace.Trace.C1
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

def nativeBoundaryH12AtlasTransfer {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D) :
    BoundaryFractional.Space (Ω := (D.carrier : Set (Space (m+1))))
        (atlas := smoothBoundaryAtlasToNative D A) (2 : ℝ) →L[ℝ]
      WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ) :=
  letI := (toSourceDomain D).geometricAtlas
  (BoundaryFractional.fractionalTraceOperator (2 : ℝ) (by norm_num)).comp
    (BoundaryFractional.lift (atlas := smoothBoundaryAtlasToNative D A)
      (2 : ℝ) (by norm_num))


theorem nativeBoundaryH12AtlasTransfer_value {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (F : BoundaryFractional.Space (Ω := (D.carrier : Set (Space (m+1))))
      (atlas := smoothBoundaryAtlasToNative D A) (2 : ℝ)) :
    WeakProblem.boundaryValue (toSourceDomain D) (nativeBoundaryH12AtlasTransfer D A F)=
      BoundaryFractional.physicalValue (atlas := smoothBoundaryAtlasToNative D A) 2 F := by
  let Ds := toSourceDomain D
  let AA := smoothBoundaryAtlasToNative D A
  letI := Ds.geometricAtlas
  dsimp only [nativeBoundaryH12AtlasTransfer,WeakProblem.boundaryValue,
    ContinuousLinearMap.comp_apply]
  rw [BoundaryFractional.physicalValue_fractionalTraceOperator]
  calc
    _ = traceLp (hΩ := AA) 2 (BoundaryFractional.lift (atlas := AA) 2 (by norm_num) F) :=
      congrArg (fun T => T (BoundaryFractional.lift (atlas := AA) 2 (by norm_num) F))
        (traceLp_eq_of_atlases Ds.geometricAtlas AA (2 : ℝ))
    _ = _ := BoundaryFractional.trace_lift (atlas := AA) 2 (by norm_num) F


theorem native_atlas_boundaryH12_norm_le {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (F : BoundaryFractional.Space (Ω := (D.carrier : Set (Space (m+1))))
      (atlas := smoothBoundaryAtlasToNative D A) (2 : ℝ))
    (f : frontier (D.carrier : Set (Space (m+1))) → ℝ)
    (hF : (BoundaryFractional.physicalValue
      (atlas := smoothBoundaryAtlasToNative D A) 2 F : Space (m+1) → ℝ)
        =ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D f) :
    ‖F‖ ≤ boundaryH12AtlasNorm D A f := by
  letI := smoothBoundaryAtlasToNative D A
  let b : Fin A.N → ℝ := fun i => localH12Norm (boundaryLocalizedCoordinate D A f i)
  let a0 := (eLpNorm (boundaryZeroExtension D f) 2 (boundarySurfaceMeasure D)).toReal
  have hb0 (i : Fin A.N) : 0 ≤ b i := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have ha0 : 0 ≤ a0 := ENNReal.toReal_nonneg
  have hChart (i : Fin A.N) : ‖BoundaryFractional.chartValue 2 i F‖ ≤ b i := by
    have hLocal := boundary_localized_coordinate_of_Lp_ae D A f
      (BoundaryFractional.physicalValue 2 F) hF i
    have hRead : (Fractional.GagliardoSpace.toLp m (1-1/(2 : ℝ)) univ
        (BoundaryFractional.chartValue 2 i F) : Space m → ℝ)
          =ᵐ[volume] boundaryLocalizedCoordinate D A f i := by
      have hg := BoundaryFractional.localValue_coe_ae m 2
        (BoundaryFractional.chartValue 2 i F)
      rw [BoundaryFractional.physical_chartValue 2 i F] at hg
      exact hg.symm.trans hLocal
    exact native_localH12_norm_le _ _ hRead
  have hPhysical : ‖BoundaryFractional.physicalValue 2 F‖=a0 := by
    rw [Lp.norm_def]
    apply congrArg ENNReal.toReal
    calc
      _ = eLpNorm (boundaryZeroExtension D f) (ENNReal.ofReal (2 : ℝ))
          (boundarySurfaceMeasure D) := eLpNorm_congr_ae hF
      _ = _ := by norm_num
  have hSq : ‖F‖^2=‖BoundaryFractional.physicalValue 2 F‖^2+
      ∑ i : Fin A.N,‖BoundaryFractional.chartValue 2 i F‖^2 := by
    simpa only [Real.rpow_ofNat] using! (BoundaryFractional.norm_rpow 2 (by norm_num) F)
  have hSumChart : (∑ i : Fin A.N,‖BoundaryFractional.chartValue 2 i F‖^2) ≤
      ∑ i : Fin A.N,(b i)^2 := by
    apply Finset.sum_le_sum
    intro i _
    exact (sq_le_sq₀ (norm_nonneg _) (hb0 i)).mpr (hChart i)
  have hbi (i : Fin A.N) : b i ≤ ∑ j : Fin A.N,b j :=
    Finset.single_le_sum (fun j _ => hb0 j) (Finset.mem_univ i)
  have hSumSq : (∑ i : Fin A.N,(b i)^2) ≤ (∑ i : Fin A.N,b i)^2 := by
    calc
      _ ≤ ∑ i : Fin A.N,b i*(∑ j : Fin A.N,b j) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [pow_two] using mul_le_mul_of_nonneg_left (hbi i) (hb0 i)
      _ = _ := by rw [←Finset.sum_mul]; ring
  have hSum0 : 0 ≤ ∑ i : Fin A.N,b i := Finset.sum_nonneg (fun i _ => hb0 i)
  change ‖F‖ ≤ a0+∑ i : Fin A.N,b i
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg ha0 hSum0)).mp
  rw [hSq,hPhysical]
  nlinarith [mul_nonneg ha0 hSum0]


theorem exists_native_boundaryH12_norm_bound {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D) :
    ∃ C : ℝ,0 ≤ C ∧
      ∀ (F : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ))
        (f : frontier (D.carrier : Set (Space (m+1))) → ℝ),
      (WeakProblem.boundaryValue (toSourceDomain D) F : Space (m+1) → ℝ)
          =ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D f →
      ‖F‖ ≤ C*boundaryH12AtlasNorm D A f := by
  let AA := smoothBoundaryAtlasToNative D A
  have hNorm0 : (0 : ℝ) ≤ ‖nativeBoundaryH12AtlasTransfer D A‖ := by
    simpa only [] using! (norm_nonneg (nativeBoundaryH12AtlasTransfer D A))
  refine ⟨‖nativeBoundaryH12AtlasTransfer D A‖,hNorm0,?_⟩
  intro F f hF
  have hReg := (nativeBoundaryValue_range_iff_atlas_H12 D A
    (WeakProblem.boundaryValue (toSourceDomain D) F)).mp ⟨F,rfl⟩
  obtain ⟨FA,hFA⟩ := (BoundaryFractional.mem_range_physicalValue_iff
    (atlas := AA) 2 (WeakProblem.boundaryValue (toSourceDomain D) F)).mpr hReg
  have hFAfun : (BoundaryFractional.physicalValue (atlas := AA) 2 FA : Space (m+1) → ℝ)=
      (WeakProblem.boundaryValue (toSourceDomain D) F : Space (m+1) → ℝ) :=
    congrArg (fun v : Lp ℝ (ENNReal.ofReal (2 : ℝ)) (boundarySurfaceMeasure D) =>
      (v : Space (m+1) → ℝ)) hFA
  have hFARep : (BoundaryFractional.physicalValue (atlas := AA) 2 FA : Space (m+1) → ℝ)
      =ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D f :=
    by rw [hFAfun]; exact hF
  have hId : nativeBoundaryH12AtlasTransfer D A FA=F := by
    apply WeakProblem.boundaryValue_injective (toSourceDomain D)
    exact (nativeBoundaryH12AtlasTransfer_value D A FA).trans hFA
  rw [←hId]
  exact (nativeBoundaryH12AtlasTransfer D A).le_opNorm FA |>.trans
    (mul_le_mul_of_nonneg_left (native_atlas_boundaryH12_norm_le D A FA f hFARep)
      hNorm0)

end PalomarPaper
end
