module
public import ActualBoundaryIntegerSobolev
public import ParametricNativeIntegerSobolev
public import SmoothCompactKernelL2Readout
/-! The actual rows of one compact smooth boundary kernel in FULL H^k.
The same surface-L2 row and genuine finite weak-jet coordinates are
constructed together. Their H^k-valued parameter map is globally smooth
and compactly supported; no row-regularity certificate is assumed.
Codex AI, using the actual PDEAtlas atlas and
the checked common-compact Sobolev family calculus with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.BoundarySobolev
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace TopologicalSpace
open SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open SobolevSpace.Boundary.C1ExtensionAtlas.DerivedCutoffs
open WeightedCalderon.CriticalRegularity WeightedCalderon.GreenSource
open scoped ENNReal ContDiff Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_boundary_coordinate_uniform_support (m : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin (m+1))))
    [A : Boundary.C1ExtensionAtlas (m+1) Ω] (i : Fin A.N) :
    IsCompact (flatProjection '' boundarySupportInTarget (n:=m+1) (Ω:=Ω) i) ∧
    ∀ f : frontier Ω → ℝ,
      tsupport (actualBoundaryLocalizedCoordinate f i) ⊆
        flatProjection '' boundarySupportInTarget (n:=m+1) (Ω:=Ω) i := by
  have hK : IsCompact (flatProjection '' boundarySupportInTarget (n:=m+1) (Ω:=Ω) i) :=
    (isCompact_boundarySupportInTarget (n:=m+1) (Ω:=Ω) i).image
      (flatProjectionContinuousLinearMap (n:=m)).continuous
  refine ⟨hK,fun f => closure_minimal (fun y hy => ?_) hK.isClosed⟩
  have hyD : y∈chartBoundaryParameterDomain (Ω:=Ω) i := by
    by_contra hn
    exact hy (by simp only [actualBoundaryLocalizedCoordinate,indicator_of_notMem hn])
  have hβ : (A.boundaryCutoff i).toFun (chartBoundaryParametrization (Ω:=Ω) i y)≠0 := by
    intro hz
    exact hy (by simp only [actualBoundaryLocalizedCoordinate,indicator_of_mem hyD,hz,zero_mul])
  refine ⟨flatEmbedding y,?_,by simp⟩
  exact ⟨chartBoundaryParametrization (Ω:=Ω) i y,subset_tsupport _ hβ,
    (A.chart i).right_inv hyD⟩

theorem exists_smooth_boundaryInteger_kernel_rows
    (m k : ℕ) [NeZero m]
    (Ω : Set (EuclideanSpace ℝ (Fin (m+1))))
    [A : Boundary.C1ExtensionAtlas (m+1) Ω]
    (hInv : ∀ i,ContDiff ℝ ∞ (A.chart i).symm)
    (K : EuclideanSpace ℝ (Fin (m+1)) × EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K) :
    letI : IsFiniteMeasure (surfaceMeasure Ω) :=
      ⟨surfaceMeasure_lt_top_of_isC1ExtensionAtlas (Ω:=Ω)⟩
    ∃ R : EuclideanSpace ℝ (Fin (m+1)) → boundaryIntegerGraph m k Ω,
      ContDiff ℝ ∞ R ∧ HasCompactSupport R ∧
      (∀ x,boundaryIntegerBase m k Ω (R x)=
        smoothCompactKernelRow (surfaceMeasure Ω) K hK hKc x) ∧
      ∃ C : ℝ,0≤C ∧ ∀ x,‖R x‖≤C := by
  classical
  letI : IsFiniteMeasure (surfaceMeasure Ω) :=
    ⟨surfaceMeasure_lt_top_of_isC1ExtensionAtlas (Ω:=Ω)⟩
  let τ (i : Fin A.N) :
      EuclideanSpace ℝ (Fin (m+1)) × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun z => (targetSupportCutoff (n:=m+1) (Ω:=Ω) i).toFun (flatEmbedding z.2) *
      ((A.boundaryCutoff i).toFun (chartBoundaryParametrization i z.2) *
        K (z.1,chartBoundaryParametrization i z.2))
  have hτ (i : Fin A.N) : ContDiff ℝ ∞ (τ i) := by
    have hφ := smooth_chartBoundaryParametrization i (hInv i)
    exact (((targetSupportCutoff (n:=m+1) (Ω:=Ω) i).contDiff.comp
      (flatEmbeddingContinuousLinearMap (n:=m)).contDiff).comp contDiff_snd).mul
      ((((A.boundaryCutoff i).contDiff.comp hφ).comp contDiff_snd).mul
        (hK.comp (contDiff_fst.prodMk (hφ.comp contDiff_snd))))
  have hτeq (i : Fin A.N) (x : EuclideanSpace ℝ (Fin (m+1))) :
      (fun y => τ i (x,y))=
        actualBoundaryLocalizedCoordinate (fun P : frontier Ω => K (x,P)) i :=
    (actual_boundary_localized_ambient_restriction (fun y => K (x,y)) i).symm
  have hFamilies (i : Fin A.N) :
      ∃ J : EuclideanSpace ℝ (Fin (m+1)) → WholeIntegerSobolev m k,
        ContDiff ℝ ∞ J ∧ ∀ x a,
        ((J x : WkpAmbientOn m k (2:ℝ≥0∞) univ) a : EuclideanSpace ℝ (Fin m) → ℝ)
          =ᵐ[domainMeasure m univ]
            PDE.iteratedPartialDeriv a.toList (fun y => τ i (x,y)) := by
    let B : Compacts (EuclideanSpace ℝ (Fin m)) :=
      ⟨flatProjection '' boundarySupportInTarget (n:=m+1) (Ω:=Ω) i,
        (actual_boundary_coordinate_uniform_support m Ω i).1⟩
    apply exists_smooth_nativeSobolev_family m k B (τ i) (hτ i)
    intro x y hy
    rw [congrFun (hτeq i x) y]
    exact image_eq_zero_of_notMem_tsupport (fun hz =>
      hy ((actual_boundary_coordinate_uniform_support m Ω i).2 _ hz))
  choose J hJSmooth hJ using hFamilies
  let Raw (x : EuclideanSpace ℝ (Fin (m+1))) : BoundaryIntegerAmbient m k Ω :=
    WithLp.toLp 2 (smoothCompactKernelRow (surfaceMeasure Ω) K hK hKc x,
      WithLp.toLp 2 (fun i => J i x))
  have hRawSmooth : ContDiff ℝ ∞ Raw := by
    have hPi := (PiLp.continuousLinearEquiv (𝕜:=ℝ) (p:=2)
      (β:=fun _ : Fin A.N => WholeIntegerSobolev m k)).symm.contDiff.comp
        (contDiff_pi.mpr hJSmooth)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.contDiff.comp
      ((smoothCompactKernelRow_contDiff (surfaceMeasure Ω) K hK hKc).prodMk hPi)
  have hBase (x : EuclideanSpace ℝ (Fin (m+1))) (i : Fin A.N) :
      wholeIntegerBase m k (J i x)=
        Fractional.localizedBoundaryCoordinates 2 i
          (smoothCompactKernelRow (surfaceMeasure Ω) K hK hKc x) := by
    apply Lp.ext
    have hJ0 : (wkpBaseCoordinateCLM (J i x) : EuclideanSpace ℝ (Fin m) → ℝ)
        =ᵐ[volume] (fun y => τ i (x,y)) := by
      simpa only [wkpBaseCoordinateCLM_apply,domainMeasure,Measure.restrict_univ,
        baseIndex_toList,PDE.iteratedPartialDeriv] using hJ i x (baseIndex m k)
    rw [hτeq i x] at hJ0
    exact (wholeSpaceL2Equiv_ae (wkpBaseCoordinateCLM (J i x))).trans
      (hJ0.trans (actual_localized_boundary_ambient_ae m Ω (fun y => K (x,y))
        (smoothCompactKernelRow (surfaceMeasure Ω) K hK hKc x)
        (smoothCompactKernelRow_ae (surfaceMeasure Ω) K hK hKc x) i).symm)
  have hGraph (x : EuclideanSpace ℝ (Fin (m+1))) : Raw x∈boundaryIntegerGraph m k Ω :=
    (finiteObservationGraph_mem_iff _ _ _ _ (Raw x)).mpr (fun i => (hBase x i).symm)
  let R (x : EuclideanSpace ℝ (Fin (m+1))) : boundaryIntegerGraph m k Ω :=
    ⟨Raw x,hGraph x⟩
  have hRSmooth : ContDiff ℝ ∞ R :=
    contDiff_closed_hilbert_submodule (boundaryIntegerGraph m k Ω) R hRawSmooth
  have hRB (x) : boundaryIntegerBase m k Ω (R x)=
      smoothCompactKernelRow (surfaceMeasure Ω) K hK hKc x := rfl
  have hRCompact : HasCompactSupport R := by
    have hKC : IsCompact (Prod.fst '' tsupport K) := hKc.image continuous_fst
    apply hKC.of_isClosed_subset isClosed_closure
    apply closure_minimal ?_ hKC.isClosed
    intro x hx
    by_contra hxK
    have hKzero (y : EuclideanSpace ℝ (Fin (m+1))) : K (x,y)=0 :=
      image_eq_zero_of_notMem_tsupport (fun hz => hxK ⟨(x,y),hz,rfl⟩)
    have hRowZero : smoothCompactKernelRow (surfaceMeasure Ω) K hK hKc x=0 := by
      apply Lp.ext
      filter_upwards [smoothCompactKernelRow_ae (surfaceMeasure Ω) K hK hKc x,
        Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=surfaceMeasure Ω)] with y hy h0
      rw [hy,h0,hKzero]
      rfl
    apply hx
    apply boundaryIntegerBase_injective m k Ω
    rw [hRB,map_zero,hRowZero]
  obtain ⟨C,hC⟩ := hRCompact.bddAbove_image hRSmooth.continuous.norm.continuousOn
  refine ⟨R,hRSmooth,hRCompact,hRB,max 0 C,le_max_left _ _,fun x => ?_⟩
  by_cases hx : x∈tsupport R
  · exact (hC ⟨x,hx,rfl⟩).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
    exact le_max_left _ _

end WeightedCalderon.BoundarySobolev
end
