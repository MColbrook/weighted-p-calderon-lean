module
public import ShiftedPhysicalH2
public import ShiftedNativePairing
public import NativeSmoothDatumShift
public import ApproximationCalculus

/-! Actual nonlinear physical boundary H2 from smooth nonconstant data.
The PDE unknown is only its native H1 graph. Genuine smooth ambient data
and the actual affine H10 trace construct the translated equation and its
actual scalar L2 source. The proved position-dependent chart theorem then
constructs the actual physical H2 graph. The prescribed datum is added
back using a genuinely constructed smooth Sobolev graph, so the final
value is the cutoff times the ORIGINAL unknown. No H2 unknown, derivative
trace, boundary continuity or regularity certificate is a premise.
Reuse: PDEAtlas Team Apache-2.0 chart/H2 and classical-to-weak construction,
true native datum lifting by Codex AI, pinned Mathlib
Lp identities. New physical assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set TopologicalSpace Filter
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 9200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

theorem exists_native_physical_boundary_H2_of_smooth_Dirichlet_data
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (hΩb : Bornology.IsBounded Ω)
    (a : Fin hΩ.N) (hE : ContDiff ℝ 2 (fun x => hΩ.chart a x))
    (hSymm : ContDiff ℝ 2 (fun y => (hΩ.chart a).symm y))
    (ψ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hψ : tsupport ψ.toFun ⊆ (hΩ.chart a).source)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hJ : ContDiff ℝ 1 J)
    (C L : ℝ≥0) (hC : LipschitzWith C J) (hL : LipschitzWith L (fderiv ℝ J))
    (m : ℝ) (hm : 0 < m) (hmono : ∀ z w,m*‖z-w‖^2≤⟪J z-J w,z-w⟫_ℝ)
    (f0 : EuclideanSpace ℝ (Fin n) → ℝ) (hf0 : ContDiff ℝ (⊤ : ℕ∞) f0)
    (G : WkpSpaceOn n 1 2 Ω)
    (hG : (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] f0)
    (U : WkpSpaceOn n 1 2 Ω)
    (htrace : U-G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω))
    (f : DerivLp n 2 Ω)
    (hweak : ∀ w : Wkp0SpaceOn n 1 2 Ω,
      Integrable (fun x => ⟪J (wkpGradientCLM U x),wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω) x⟫_ℝ)
        (domainMeasure n Ω) ∧
      (∫ x,⟪J (wkpGradientCLM U x),wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω) x⟫_ℝ ∂domainMeasure n Ω)=
        ∫ x,f x*wkpBaseCoordinateCLM (w : WkpSpaceOn n 1 2 Ω) x ∂domainMeasure n Ω) :
    ∃ W : WkpSpaceOn n 2 2 Ω,
      (baseRepresentative W : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
        fun x => ψ.toFun x*wkpBaseCoordinateCLM U x := by
  obtain ⟨V,F,hV,_,hEquation⟩ := exists_actual_native_smooth_datum_shifted_equation
    hΩ.isOpen hΩb J hJ C hC f0 hf0 G hG U htrace f hweak
  have hgf : ContDiff ℝ 1 (gradient f0) := (Profile.gradient_contDiff f0 hf0).of_le (by simp)
  let q := actualShiftedFluxCoordinate Ω J C hC (gradient f0) hgf.continuous V
  have hq : ∀ᵐ x ∂domainMeasure n Ω,
      J (WithLp.toLp 2 (fun i => derivCoordCLM i V x)+gradient f0 x)-J (gradient f0 x)=
        WithLp.toLp 2 (fun i => q i x) := by
    have hcoords := ae_all_iff.mpr fun i => actualShiftedFluxCoordinate_ae Ω J C hC (gradient f0) hgf.continuous V i
    filter_upwards [Lp.euclideanTuple_apply_ae (fun i => derivCoordCLM i V),hcoords] with x hx hqx
    have hdx : Lp.euclideanTuple (fun i => derivCoordCLM i V) x=WithLp.toLp 2 (fun i => derivCoordCLM i V x) :=
      PiLp.ext fun i => hx i
    rw [← hdx]
    exact PiLp.ext fun i => (hqx i).symm
  have heq := actualShiftedFluxCoordinate_equation_of_integral Ω J C hC (gradient f0) hgf.continuous V F
    (fun w => (hEquation w).2)
  obtain ⟨M,_,hphysical⟩ := exists_shifted_H2_physicalChartCutoff_of_weakEquation hΩ a hE hSymm
    J (gradient f0) (hJ.differentiable (by simp)) hgf C L hC hL m hm hmono ψ hψ
  obtain ⟨W,hW,_⟩ := hphysical V q F hq heq
  have hf2 : ContDiffOn ℝ (2 : ℕ) (fun x => ψ.toFun x*f0 x) Set.univ :=
    ((ψ.contDiff.mul hf0).of_le (by simp)).contDiffOn
  obtain ⟨Z,hZ⟩ := isLocallyWkpOn_of_contDiffOn isOpen_univ hf2 (2 : ENNReal)
    Ω hΩ.isOpen hΩb.isCompact_closure (subset_univ _)
  have hbaseV : (wkpBaseCoordinateCLM (V : WkpSpaceOn n 1 2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => wkpBaseCoordinateCLM U x-f0 x := by
    rw [hV,map_sub]
    filter_upwards [Lp.coeFn_sub (wkpBaseCoordinateCLM U) (wkpBaseCoordinateCLM G),hG] with x hx hgx
    simpa only [Pi.sub_apply,hgx] using hx
  have hadd : (wkpBaseCoordinateCLM (W+Z) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => wkpBaseCoordinateCLM W x+wkpBaseCoordinateCLM Z x := by
    rw [map_add]
    exact Lp.coeFn_add _ _
  refine ⟨W+Z,?_⟩
  filter_upwards [hadd,hW,hZ,hbaseV] with x ha hw hz hv
  change wkpBaseCoordinateCLM (W+Z) x=_
  rw [ha]
  change wkpBaseCoordinateCLM W x=ψ.toFun x*baseCoordCLM V x at hw
  change wkpBaseCoordinateCLM Z x=ψ.toFun x*f0 x at hz
  rw [hw,hz]
  change ψ.toFun x*wkpBaseCoordinateCLM (V : WkpSpaceOn n 1 2 Ω) x+ψ.toFun x*f0 x=_
  rw [hv]
  ring

end WeightedCalderon.Extension
