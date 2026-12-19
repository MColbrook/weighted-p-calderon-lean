module
public import GlobalW11CutoffRealization
public import PDE.Spaces.Sobolev.Approximation.Density.Constructors
public import PDE.Spaces.Sobolev.Boundary.Geometry.HalfSpace
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
import Mathlib.Tactic

/-! Construct the TRUE global W1,1 ACL input from actual halfspace data.
The zero extension of the ACTUAL W0 affine remainder, plus the genuine smooth
datum graph, is localized and lowered in exponent. Native weak-graph uniqueness
identifies every upper coordinate with W+H; zero extension proves the actual
below-plane datum identity. No extension, trace or W1,1 certificate is assumed.
Reuse: PDEAtlas Team Apache-2.0 native zero extension, weak graph uniqueness,
smooth graph, cutoff and finite-support exponent restriction at pinned commit
5667695a5658fd715b2b0066e961f33fe056b258. New assembly: Codex AI
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.ZeroTrace
open scoped ENNReal Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_halfspace_W11_realization {m : ℕ}
    (W H : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (hW : W∈wkp0SubmoduleOn)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hH : (wkpBaseCoordinateCLM H : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f)
    (ζ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (V : Set (EuclideanSpace ℝ (Fin (m+1))))
    (hζcore : ∀ x∈V,ζ.toFun =ᶠ[nhds x] 1) :
    ∃ U : WkpSpaceOn (m+1) 1 1 Set.univ,
      (∀ᵐ x ∂volume,x (Fin.last m)<0 →
        wkpBaseCoordinateCLM U x=ζ x*f x) ∧
      ∀ a : DerivIndex (m+1) 1,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈V → wkpCoordinateCLM a U x=wkpCoordinateCLM a (W+H) x := by
  let W0 : Wkp0SpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)) := ⟨W,hW⟩
  let Ew := zeroExtendWkp0 (HalfSpace.measurableSet_upper (m+1)) W0
  let F : WkpSpaceOn (m+1) 1 2 Set.univ := mkWkpSpaceOnOfContDiff f hf hfc
  let Z : WkpSpaceOn (m+1) 1 2 Set.univ := Ew+F
  have hFrep : (wkpBaseCoordinateCLM F : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[volume] f := by
    simpa [F,wkpBaseCoordinateCLM_apply,domainMeasure,baseIndex_toList,PDE.iteratedPartialDeriv] using
      mkWkpSpaceOnOfContDiff_apply_ae (n := m+1) (k := 1) (p := (2 : ENNReal))
        (Ω := Set.univ) f hf hfc (baseIndex (m+1) 1)
  have hZsum : ∀ᵐ x ∂volume,wkpBaseCoordinateCLM Z x=
      wkpBaseCoordinateCLM Ew x+wkpBaseCoordinateCLM F x := by
    have hh := Lp.coeFn_add (wkpBaseCoordinateCLM Ew) (wkpBaseCoordinateCLM F)
    simp only [domainMeasure,Measure.restrict_univ] at hh
    filter_upwards [hh] with x hx
    simpa only [Z,map_add,Pi.add_apply] using hx
  let RZ := restrictCLM (HalfSpace.measurableSet_upper (m+1))
    (subset_univ (HalfSpace.upper (m+1))) Z
  have hLe : domainMeasure (m+1) (HalfSpace.upper (m+1)) ≤ volume := by
    simpa only [domainMeasure,Measure.restrict_univ] using
      domainMeasure_le (subset_univ (HalfSpace.upper (m+1)))
  have hRZ : RZ=W+H := by
    apply wkpBaseCoordinateCLM_injective (HalfSpace.isOpen_upper (m+1))
    apply Lp.ext
    have hRest := restrictCLM_apply_ae (HalfSpace.measurableSet_upper (m+1))
      (subset_univ (HalfSpace.upper (m+1))) Z (baseIndex (m+1) 1)
    have hE := zeroExtendWkp0_coordinate_ae_on (HalfSpace.measurableSet_upper (m+1))
      W0 (baseIndex (m+1) 1)
    have hSum := Lp.coeFn_add (wkpBaseCoordinateCLM W) (wkpBaseCoordinateCLM H)
    filter_upwards [hRest,hE,hH,hSum,
      hZsum.filter_mono (ae_mono hLe),
      hFrep.filter_mono (ae_mono hLe)]
      with x hr he hh hs hz hf0
    change wkpBaseCoordinateCLM RZ x=wkpBaseCoordinateCLM (W+H) x
    calc
      _ = wkpBaseCoordinateCLM Z x := hr
      _ = wkpBaseCoordinateCLM Ew x+wkpBaseCoordinateCLM F x := hz
      _ = wkpBaseCoordinateCLM W x+wkpBaseCoordinateCLM H x := by
        have he0 : wkpBaseCoordinateCLM Ew x=wkpBaseCoordinateCLM W x := by
          simpa only [Ew,W0,wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply] using he
        rw [he0,hf0,hh]
      _ = _ := by simpa only [map_add,Pi.add_apply] using hs.symm
  obtain ⟨U,hUbase,hUcore⟩ := exists_global_W11_cutoff_core_realization Z ζ V hζcore
  refine ⟨U,?_,?_⟩
  · have hZero := zeroExtendWkp0_coordinate_ae_eq_zero
      (HalfSpace.measurableSet_upper (m+1)) W0 (baseIndex (m+1) 1)
    filter_upwards [hUbase,hZsum,hZero,hFrep] with x hu hz he hf0 hx
    have hn : x∉HalfSpace.upper (m+1) := by
      change ¬0<x (Fin.last m)
      linarith only [hx]
    have he0 : wkpBaseCoordinateCLM Ew x=0 := by
      simpa only [Ew,wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply] using he hn
    rw [hu,hz,he0,hf0,zero_add]
  · intro a
    have hRest := restrictCLM_apply_ae (HalfSpace.measurableSet_upper (m+1))
      (subset_univ (HalfSpace.upper (m+1))) Z a
    have hRest0 : (wkpCoordinateCLM a RZ : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] wkpCoordinateCLM a Z := by
      simpa only [RZ,wkpCoordinateCLM_apply] using hRest
    rw [hRZ] at hRest0
    filter_upwards [(hUcore a).filter_mono
      (ae_mono hLe),hRest0]
      with x hu hr hx
    exact (hu hx).trans hr.symm

end WeightedCalderon.CriticalRegularity
