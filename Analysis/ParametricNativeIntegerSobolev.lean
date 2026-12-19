module
public import CompactFamilyLp
public import ParametricSpatialJets
public import PDE.Spaces.Sobolev.Approximation.Density.Constructors
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
/-! Genuine smooth parameter dependence in the FULL native H^k norm.
All weak derivative rows are built from the jointly smooth family, with a
common compact spatial support. Smoothness in the closed Hilbert graph is
derived by orthogonal projection of the actual finite derivative tuple.
Codex AI, reusing the attributed PDEAtlas graph
constructor and the checked compact-family and mixed-derivative calculus. -/
@[expose] public noncomputable section
namespace WeightedCalderon.BoundarySobolev
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace TopologicalSpace
open scoped ENNReal ContDiff Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem contDiff_closed_hilbert_submodule
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Submodule ℝ H) [CompleteSpace S] (f : E → S)
    (hf : ContDiff ℝ ∞ (fun x => (f x : H))) :
    ContDiff ℝ ∞ f := by
  have hp := S.orthogonalProjectionOnto.contDiff.comp hf
  convert hp using 1
  funext x
  exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (f x)).symm

theorem contDiff_nativeSobolev_of_common_compact_support
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m k : ℕ) [NeZero m]
    (K : Compacts (EuclideanSpace ℝ (Fin m)))
    (τ : E × EuclideanSpace ℝ (Fin m) → ℝ)
    (hτ : ContDiff ℝ ∞ τ)
    (hSupport : ∀ x y,y∉(K : Set (EuclideanSpace ℝ (Fin m))) → τ (x,y)=0)
    (J : E → WkpSpaceOn m k (2:ℝ≥0∞) (univ : Set (EuclideanSpace ℝ (Fin m))))
    (hJ : ∀ x a,
      ((J x : WkpAmbientOn m k (2:ℝ≥0∞) univ) a : EuclideanSpace ℝ (Fin m) → ℝ)
        =ᵐ[domainMeasure m univ]
          PDE.iteratedPartialDeriv a.toList (fun y => τ (x,y))) :
    ContDiff ℝ ∞ J := by
  have hSuppSlice (x : E) :
      tsupport (fun y => τ (x,y)) ⊆ (K : Set (EuclideanSpace ℝ (Fin m))) := by
    apply closure_minimal ?_ K.isCompact.isClosed
    intro y hy
    by_contra hyK
    exact hy (hSupport x y hyK)
  letI : IsFiniteMeasure ((domainMeasure m univ).restrict (K : Set (EuclideanSpace ℝ (Fin m)))) :=
    ⟨by simpa only [domainMeasure,Measure.restrict_univ,Measure.restrict_apply_univ] using K.isCompact.measure_lt_top⟩
  have hCoords (a : DerivIndex m k) :
      ContDiff ℝ ∞
        (fun x => (J x : WkpAmbientOn m k (2:ℝ≥0∞) univ) a) := by
    let H : E × EuclideanSpace ℝ (Fin m) → ℝ :=
      fun z => PDE.iteratedPartialDeriv a.toList (fun y => τ (z.1,y)) z.2
    have hH : ContDiff ℝ ∞ H :=
      WeightedCalderon.DistributionRegularity.contDiff_parametric_spatial_word τ hτ a.toList
    have hHSupp : ∀ x y,y∉(K : Set (EuclideanSpace ℝ (Fin m))) → H (x,y)=0 := by
      intro x y hy
      change PDE.iteratedPartialDeriv a.toList (fun y => τ (x,y)) y=0
      apply image_eq_zero_of_notMem_tsupport
      intro hD
      exact hy (hSuppSlice x (PDE.tsupport_iteratedPartialDeriv_subset a.toList _ hD))
    exact WeightedCalderon.Parametric.contDiff_Lp_of_common_compact_support
      (μ:=domainMeasure m univ) K H hH hHSupp
      (fun x => (J x : WkpAmbientOn m k (2:ℝ≥0∞) univ) a) (fun x => hJ x a)
  have hPi : ContDiff ℝ ∞
      (fun x => fun a : DerivIndex m k =>
        (J x : WkpAmbientOn m k (2:ℝ≥0∞) univ) a) :=
    contDiff_pi.mpr hCoords
  have hRaw : ContDiff ℝ ∞
      (fun x => (J x : WkpAmbientOn m k (2:ℝ≥0∞) univ)) := by
    have h := (PiLp.continuousLinearEquiv (𝕜:=ℝ) (p:=2)
      (β:=fun _ : DerivIndex m k => DerivLp m 2 univ)).symm.contDiff.comp hPi
    exact h
  exact contDiff_closed_hilbert_submodule (wkpSubmoduleOn m k 2 univ) J hRaw

theorem exists_smooth_nativeSobolev_family
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m k : ℕ) [NeZero m]
    (K : Compacts (EuclideanSpace ℝ (Fin m)))
    (τ : E × EuclideanSpace ℝ (Fin m) → ℝ)
    (hτ : ContDiff ℝ ∞ τ)
    (hSupport : ∀ x y,y∉(K : Set (EuclideanSpace ℝ (Fin m))) → τ (x,y)=0) :
    ∃ J : E → WkpSpaceOn m k (2:ℝ≥0∞) (univ : Set (EuclideanSpace ℝ (Fin m))),
      ContDiff ℝ ∞ J ∧ ∀ x a,
      ((J x : WkpAmbientOn m k (2:ℝ≥0∞) univ) a : EuclideanSpace ℝ (Fin m) → ℝ)
        =ᵐ[domainMeasure m univ]
          PDE.iteratedPartialDeriv a.toList (fun y => τ (x,y)) := by
  have hcs (x : E) : HasCompactSupport (fun y => τ (x,y)) := by
    apply K.isCompact.of_isClosed_subset isClosed_closure
    apply closure_minimal ?_ K.isCompact.isClosed
    intro y hy
    by_contra hyK
    exact hy (hSupport x y hyK)
  let J (x : E) : WkpSpaceOn m k (2:ℝ≥0∞) univ :=
    mkWkpSpaceOnOfContDiff (fun y => τ (x,y))
      ((hτ.prod_right_slice x).of_le (by exact_mod_cast le_top)) (hcs x)
  have hJ (x : E) (a : DerivIndex m k) :
      ((J x : WkpAmbientOn m k (2:ℝ≥0∞) univ) a : EuclideanSpace ℝ (Fin m) → ℝ)
        =ᵐ[domainMeasure m univ]
          PDE.iteratedPartialDeriv a.toList (fun y => τ (x,y)) :=
    mkWkpSpaceOnOfContDiff_apply_ae _ _ _ _
  exact ⟨J,contDiff_nativeSobolev_of_common_compact_support m k K τ hτ hSupport J hJ,hJ⟩

end WeightedCalderon.BoundarySobolev
end
