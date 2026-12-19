module
public import PDE.Spaces.Sobolev.GraphSpace.Operators.Cutoff
public import PDE.Spaces.Sobolev.GraphSpace.Operators.ExponentRestriction
public import PDE.Spaces.Sobolev.Boundary.ZeroTrace.WkpExtensionByZero
public import PDE.Spaces.Sobolev.GraphSpace.Local.Restriction
import Mathlib.Tactic

/-! Genuine compact cutoff and finite-support exponent restriction produce an
ACTUAL global W1,1 graph from an actual H1 graph, preserving EVERY actual weak
coordinate on the true cutoff-one germ. This constructs the ACL input downstream;
no W1,1 or weak-derivative transport certificate is assumed.
Reuse: PDEAtlas Team Apache-2.0 cutoff product rule, finite-support exponent
restriction and graph coordinate uniqueness, pinned 5667695a5658fd715b2b0066e961f33fe056b258.
New assembly: Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false

theorem exists_global_W11_cutoff_core_realization {n : ℕ}
    (Z : WkpSpaceOn n 1 2 Set.univ)
    (ζ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (V : Set (EuclideanSpace ℝ (Fin n)))
    (hζcore : ∀ x∈V,ζ.toFun =ᶠ[nhds x] 1) :
    ∃ U : WkpSpaceOn n 1 1 Set.univ,
      ((wkpBaseCoordinateCLM U : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume] fun x => ζ x*wkpBaseCoordinateCLM Z x) ∧
      ∀ a : DerivIndex n 1,∀ᵐ x ∂volume,x∈V →
        wkpCoordinateCLM a U x=wkpCoordinateCLM a Z x := by
  let Y : WkpSpaceOn n 1 2 Set.univ := cutoffCLM ζ Z
  let K := tsupport ζ.toFun
  have hK : IsCompact K := ζ.hasCompactSupport
  have hfinite : domainMeasure n Set.univ K≠⊤ := by
    simpa only [domainMeasure,Measure.restrict_univ] using hK.measure_lt_top.ne
  have hsupp : HasCoordinateSupportIn K Y := by
    intro a
    rcases a.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨i,rfl⟩
    · exact cutoffCLM_base_tsupport_indicator_ae ζ Z
    · exact cutoffCLM_singleDeriv_tsupport_indicator_ae ζ Z i
  let U : WkpSpaceOn n 1 1 Set.univ :=
    lowerExponentOfFiniteMeasureSupport (by norm_num : (1 : ENNReal)≤2) K hfinite Y hsupp
  have hExp (a : DerivIndex n 1) :
      (wkpCoordinateCLM a U : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume] wkpCoordinateCLM a Y := by
    simpa only [U,wkpCoordinateCLM_apply,domainMeasure,Measure.restrict_univ] using
      lowerExponentOfFiniteMeasureSupport_apply_ae (by norm_num : (1 : ENNReal)≤2)
        K hfinite Y hsupp a
  have hBase : (wkpBaseCoordinateCLM U : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume] fun x => ζ x*wkpBaseCoordinateCLM Z x := by
    have he := hExp (baseIndex n 1)
    have hc := cutoffCLM_base_apply_ae ζ Z
    simp only [domainMeasure,Measure.restrict_univ] at hc
    exact he.trans hc
  refine ⟨U,hBase,?_⟩
  intro a
  rcases a.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨i,rfl⟩
  · filter_upwards [hBase] with x hx hxV
    have hz : ζ.toFun x=1 := (hζcore x hxV).self_of_nhds
    have hz' : ζ x=1 := hz
    simpa only [wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply,hz',one_mul] using hx
  · have hc := cutoffCLM_singleDeriv_apply_ae ζ Z i
    simp only [domainMeasure,Measure.restrict_univ] at hc
    filter_upwards [hExp (singleDerivIndex n i),hc] with x he hc hxV
    have hz : ζ.toFun x=1 := (hζcore x hxV).self_of_nhds
    have hd : PDE.iteratedPartialDeriv [i] ζ.toFun x=0 := by
      change fderiv ℝ ζ.toFun x (EuclideanSpace.single i 1)=0
      rw [(hζcore x hxV).fderiv_eq]
      simp
    rw [he]
    simpa only [Y,wkpCoordinateCLM_apply,hz,hd,one_mul,zero_mul,add_zero] using hc

end WeightedCalderon.CriticalRegularity
