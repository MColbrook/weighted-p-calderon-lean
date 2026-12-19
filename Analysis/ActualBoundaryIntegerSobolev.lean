module
public import FiniteCompatibleObservationGraph
public import ActualBoundarySmoothCoordinates
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
public import PDE.Spaces.Sobolev.GraphSpace.Operators.WholeSpaceL2
public import PDE.Spaces.Sobolev.Approximation.Density.Constructors
public import Mathlib.Analysis.InnerProductSpace.ProdL2
/-! The full boundary H^k graph in one genuine finite smooth atlas.
Surface L2 and ALL native weak Sobolev jets are tied by the actual
localized-coordinate CLMs. The Hilbert norm is the sum of their squared
norms. No smooth-only carrier and no regularity bound are assumed.
Codex AI. PDEAtlas Team, Apache-2.0, supplies
the actual graph spaces, chart measure transport, and closed graph lift. -/
@[expose] public noncomputable section
namespace WeightedCalderon.BoundarySobolev
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open WeightedCalderon.CriticalRegularity
open scoped ENNReal ContDiff Sobolev
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev WholeIntegerSobolev (m k : ℕ) :=
  WkpSpaceOn m k (2:ℝ≥0∞) (univ : Set (EuclideanSpace ℝ (Fin m)))

def wholeIntegerBase (m k : ℕ) :
    WholeIntegerSobolev m k →L[ℝ] Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
  (wholeSpaceL2Equiv (n:=m)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (wkpBaseCoordinateCLM (n:=m) (m:=k) (p:=2) (Ω:=univ))

theorem wholeIntegerBase_injective (m k : ℕ) :
    Function.Injective (wholeIntegerBase m k) :=
  (wholeSpaceL2Equiv (n:=m)).injective.comp
    (wkpBaseCoordinateCLM_injective isOpen_univ)

abbrev BoundaryIntegerAmbient (m k : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin (m+1))))
    [A : Boundary.C1ExtensionAtlas (m+1) Ω] :=
  WithLp 2 (Lp ℝ 2 (surfaceMeasure Ω) ×
    PiLp 2 (fun _ : Fin A.N => WholeIntegerSobolev m k))

def boundaryIntegerAmbientBase (m k : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin (m+1))))
    [A : Boundary.C1ExtensionAtlas (m+1) Ω] :
    BoundaryIntegerAmbient m k Ω →L[ℝ] Lp ℝ 2 (surfaceMeasure Ω) :=
  WithLp.fstL 2 ℝ _ _

def boundaryIntegerAmbientCoordinate (m k : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin (m+1))))
    [A : Boundary.C1ExtensionAtlas (m+1) Ω] (i : Fin A.N) :
    BoundaryIntegerAmbient m k Ω →L[ℝ] WholeIntegerSobolev m k :=
  (PiLp.proj (𝕜:=ℝ) (p:=2) (β:=fun _ : Fin A.N => WholeIntegerSobolev m k) i).comp
    (WithLp.sndL 2 ℝ _ _)

def boundaryIntegerGraph (m k : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin (m+1))))
    [A : Boundary.C1ExtensionAtlas (m+1) Ω] :
    Submodule ℝ (BoundaryIntegerAmbient m k Ω) :=
  finiteObservationGraph
    (Fractional.localizedBoundaryCoordinates (Ω:=Ω) (hΩ:=A) 2)
    (boundaryIntegerAmbientBase m k Ω)
    (boundaryIntegerAmbientCoordinate m k Ω) (wholeIntegerBase m k)

instance boundaryIntegerGraphComplete (m k : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin (m+1))))
    [A : Boundary.C1ExtensionAtlas (m+1) Ω] :
    CompleteSpace (boundaryIntegerGraph m k Ω) :=
  finiteObservationGraphComplete _ _ _ _

def boundaryIntegerBase (m k : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin (m+1))))
    [A : Boundary.C1ExtensionAtlas (m+1) Ω] :
    boundaryIntegerGraph m k Ω →L[ℝ] Lp ℝ 2 (surfaceMeasure Ω) :=
  finiteObservationBase _ _ _ _

def boundaryIntegerCoordinate (m k : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin (m+1))))
    [A : Boundary.C1ExtensionAtlas (m+1) Ω] (i : Fin A.N) :
    boundaryIntegerGraph m k Ω →L[ℝ] WholeIntegerSobolev m k :=
  finiteObservationCoordinate _ _ _ _ i

theorem boundaryIntegerAmbient_joint_injective (m k : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin (m+1))))
    [A : Boundary.C1ExtensionAtlas (m+1) Ω]
    (u v : BoundaryIntegerAmbient m k Ω)
    (h0 : boundaryIntegerAmbientBase m k Ω u=boundaryIntegerAmbientBase m k Ω v)
    (hc : ∀ i,boundaryIntegerAmbientCoordinate m k Ω i u=
      boundaryIntegerAmbientCoordinate m k Ω i v) : u=v := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  apply Prod.ext h0
  apply PiLp.ext
  exact hc

theorem boundaryIntegerBase_injective (m k : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin (m+1))))
    [A : Boundary.C1ExtensionAtlas (m+1) Ω] :
    Function.Injective (boundaryIntegerBase m k Ω) :=
  finiteObservationBase_injective _ _ _ _
    (boundaryIntegerAmbient_joint_injective m k Ω)
    (wholeIntegerBase_injective m k)

theorem boundaryIntegerCoordinate_base (m k : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin (m+1))))
    [A : Boundary.C1ExtensionAtlas (m+1) Ω]
    (u : boundaryIntegerGraph m k Ω) (i : Fin A.N) :
    wholeIntegerBase m k (boundaryIntegerCoordinate m k Ω i u)=
      Fractional.localizedBoundaryCoordinates 2 i (boundaryIntegerBase m k Ω u) :=
  (finiteObservation_compatible _ _ _ _ u i).symm

theorem actual_localized_boundary_ambient_ae (m : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin (m+1))))
    [A : Boundary.C1ExtensionAtlas (m+1) Ω]
    (H : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (F : Lp ℝ 2 (surfaceMeasure Ω))
    (hF : (F : EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[surfaceMeasure Ω] H)
    (i : Fin A.N) :
    (Fractional.localizedBoundaryCoordinates 2 i F : EuclideanSpace ℝ (Fin m) → ℝ)
      =ᵐ[volume] actualBoundaryLocalizedCoordinate (fun x : frontier Ω => H x) i := by
  have hRef := (chartBoundaryReferenceMeasure_absolutelyContinuous_surfaceMeasure i).ae_eq hF
  have hParam := (Fractional.measurePreserving_chartBoundaryParametrization
    (m:=m) (Ω:=Ω) (hΩ:=A) i).quasiMeasurePreserving.ae hRef
  have hProd :
      (chartBoundaryParameterDomain (Ω:=Ω) i).indicator
        (fun y => (A.boundaryCutoff i).toFun (chartBoundaryParametrization i y) *
          F (chartBoundaryParametrization i y)) =ᵐ[volume]
      (chartBoundaryParameterDomain (Ω:=Ω) i).indicator
        (fun y => (A.boundaryCutoff i).toFun (chartBoundaryParametrization i y) *
          H (chartBoundaryParametrization i y)) := by
    apply (ae_eq_restrict_iff_indicator_ae_eq
      (isOpen_chartBoundaryParameterDomain (Ω:=Ω) i).measurableSet).mp
    filter_upwards [hParam] with y hy
    rw [hy]
  have hRaw :
      (chartBoundaryParameterDomain (Ω:=Ω) i).indicator
        (fun y => (A.boundaryCutoff i).toFun (chartBoundaryParametrization i y) *
          H (chartBoundaryParametrization i y)) =
      actualBoundaryLocalizedCoordinate (fun x : frontier Ω => H x) i := by
    funext y
    by_cases hy : y∈chartBoundaryParameterDomain (Ω:=Ω) i
    · have hp : chartBoundaryParametrization (Ω:=Ω) i y∈frontier Ω :=
        ((image_chartBoundaryParametrization i).subset (mem_image_of_mem _ hy)).2
      simp only [actualBoundaryLocalizedCoordinate,indicator_of_mem hy,
        actualBoundaryZeroExtension,dif_pos hp]
    · simp only [actualBoundaryLocalizedCoordinate,indicator_of_notMem hy]
  exact (Fractional.localizedBoundaryCoordinates_apply_ae 2 i F).trans
    (hProd.trans (.of_forall (congrFun hRaw)))

theorem exists_boundaryInteger_of_smooth_ambient_reading (m k : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin (m+1))))
    [A : Boundary.C1ExtensionAtlas (m+1) Ω]
    (hInv : ∀ i,ContDiff ℝ ∞ (A.chart i).symm)
    (H : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hH : ContDiff ℝ ∞ H)
    (F : Lp ℝ 2 (surfaceMeasure Ω))
    (hF : (F : EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[surfaceMeasure Ω] H) :
    ∃ u : boundaryIntegerGraph m k Ω,boundaryIntegerBase m k Ω u=F := by
  classical
  have hSmooth := actual_smooth_boundary_function_of_ambient hInv H hH
  let J (i : Fin A.N) : WholeIntegerSobolev m k :=
    mkWkpSpaceOnOfContDiff
      (actualBoundaryLocalizedCoordinate (fun x : frontier Ω => H x) i)
      ((hSmooth i).of_le (by exact_mod_cast le_top))
      (actual_boundary_localized_coordinate_hasCompactSupport _ i)
  have hBase (i : Fin A.N) :
      wholeIntegerBase m k (J i)=
        Fractional.localizedBoundaryCoordinates 2 i F := by
    apply Lp.ext
    have hJ := mkWkpSpaceOnOfContDiff_apply_ae (n:=m) (k:=k) (p:=2) (Ω:=univ)
      (actualBoundaryLocalizedCoordinate (fun x : frontier Ω => H x) i)
      ((hSmooth i).of_le (by exact_mod_cast le_top))
      (actual_boundary_localized_coordinate_hasCompactSupport _ i) (baseIndex m k)
    have hJi : (wkpBaseCoordinateCLM (J i) : EuclideanSpace ℝ (Fin m) → ℝ)
        =ᵐ[volume] actualBoundaryLocalizedCoordinate (fun x : frontier Ω => H x) i := by
      simpa only [J,wkpBaseCoordinateCLM_apply,domainMeasure,Measure.restrict_univ,
        baseIndex_toList,PDE.iteratedPartialDeriv] using hJ
    exact (wholeSpaceL2Equiv_ae (wkpBaseCoordinateCLM (J i))).trans
      (hJi.trans (actual_localized_boundary_ambient_ae m Ω H F hF i).symm)
  let v : BoundaryIntegerAmbient m k Ω := WithLp.toLp 2 (F,WithLp.toLp 2 J)
  have hv : v∈boundaryIntegerGraph m k Ω :=
    (finiteObservationGraph_mem_iff _ _ _ _ v).mpr (fun i => (hBase i).symm)
  exact ⟨⟨v,hv⟩,rfl⟩

theorem exists_bounded_boundaryInteger_lift_of_smooth_readings
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (m k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin (m+1))))
    [A : Boundary.C1ExtensionAtlas (m+1) Ω]
    (hInv : ∀ i,ContDiff ℝ ∞ (A.chart i).symm)
    (T : E →L[ℝ] Lp ℝ 2 (surfaceMeasure Ω))
    (hSmooth : ∀ e : E,∃ H : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
      ContDiff ℝ ∞ H ∧
      (T e : EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[surfaceMeasure Ω] H) :
    ∃ L : E →L[ℝ] boundaryIntegerGraph m k Ω,
      (boundaryIntegerBase m k Ω).comp L=T ∧
      ∃ C : ℝ,0<C ∧ ∀ e : E,‖L e‖≤C*‖e‖ := by
  have hRange : ∀ e : E,∃ u : boundaryIntegerGraph m k Ω,
      boundaryIntegerBase m k Ω u=T e := by
    intro e
    obtain ⟨H,hH,hAE⟩ := hSmooth e
    exact exists_boundaryInteger_of_smooth_ambient_reading m k Ω hInv H hH (T e) hAE
  obtain ⟨L,hL⟩ := ContinuousLinearMap.exists_lift_of_injective
    (boundaryIntegerBase m k Ω) T (boundaryIntegerBase_injective m k Ω) hRange
  refine ⟨L,hL,‖L‖+1,by positivity,fun e => ?_⟩
  exact (L.le_opNorm e).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)) (norm_nonneg e))

end WeightedCalderon.BoundarySobolev
end
