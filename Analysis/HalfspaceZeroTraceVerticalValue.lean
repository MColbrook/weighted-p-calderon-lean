module
public import HalfspaceW11Realization
public import SobolevVerticalValueBound
import Mathlib.Tactic

/-! Genuine vertical integration for the SAME actual zero-trace affine state.
The global W1,1 graph and its below-plane datum identity are CONSTRUCTED from
actual W0 W plus smooth H data. Every true weak coordinate on the cylinder
core is identified with W+H. The proved ACL/Fubini bound then gives the actual
Sobolev value error <=M*height from its actual NORMAL weak derivative alone.
No continuous unknown, scalar gradient representative or asserted trace law
is assumed. Codex AI, reusing the imported
attributed actual zero-extension, weak graph and ACL proofs. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Slices
open scoped ENNReal Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

theorem actual_halfspace_zero_trace_vertical_value_bound_on_cylinder {m : ℕ}
    (W H : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (hW : W∈wkp0SubmoduleOn)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hH : (wkpBaseCoordinateCLM H : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f)
    (ζ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (V : Set (EuclideanSpace ℝ (Fin (m+1))))
    (hζcore : ∀ x∈V,ζ.toFun =ᶠ[nhds x] 1)
    (S : Set (EuclideanSpace ℝ (Fin m))) (hS : MeasurableSet S)
    (M T : ℝ) (hM : 0≤M) (hT : 0<T)
    (hCylinder : ∀ x : EuclideanSpace ℝ (Fin (m+1)),
      (splitCoordinate (Fin.last m) x).1∈S ∧ 0<x (Fin.last m) ∧ x (Fin.last m)≤T → x∈V)
    (hBoundary : ∀ y∈S,joinCoordinate (Fin.last m) (y,0)∈V)
    (hcap : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈V →
      |wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (W+H) x|≤M) :
    ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      (splitCoordinate (Fin.last m) x).1∈S ∧ 0<x (Fin.last m) ∧ x (Fin.last m)≤T →
      |wkpBaseCoordinateCLM (W+H) x-
        f (joinCoordinate (Fin.last m) ((splitCoordinate (Fin.last m) x).1,0))|≤M*x (Fin.last m) := by
  obtain ⟨U,hBelow,hCore⟩ := exists_actual_halfspace_W11_realization
    W H hW f hf hfc hH ζ V hζcore
  have hg : Continuous (fun x => ζ x*f x) := ζ.contDiff.continuous.mul hf.continuous
  have hCapVol := (ae_restrict_iff' (HalfSpace.measurableSet_upper (m+1))).mp hcap
  have hCoreN := (ae_restrict_iff' (HalfSpace.measurableSet_upper (m+1))).mp
    (hCore (singleDerivIndex (m+1) (Fin.last m)))
  have hCapU : ∀ᵐ x ∂volume,
      (splitCoordinate (Fin.last m) x).1∈S ∧ 0<x (Fin.last m) ∧ x (Fin.last m)≤T →
        |wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) U x|≤M := by
    filter_upwards [hCapVol,hCoreN] with x hc hu hx
    have hxU : x∈HalfSpace.upper (m+1) := hx.2.1
    have hxV : x∈V := hCylinder x hx
    exact (congrArg abs (hu hxU hxV)).trans_le (hc hxU hxV)
  have hValue := actual_global_sobolev_vertical_value_bound (Fin.last m)
    U (fun x => ζ x*f x) hg S hS M T hM hT hBelow hCapU
  filter_upwards [ae_restrict_of_ae hValue,hCore (baseIndex (m+1) 1)] with x hv hc hx
  have hxV : x∈V := hCylinder x hx
  have hBase : wkpBaseCoordinateCLM U x=wkpBaseCoordinateCLM (W+H) x := by
    simpa only [wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply] using hc hxV
  have hζ : ζ (joinCoordinate (Fin.last m) ((splitCoordinate (Fin.last m) x).1,0))=1 :=
    (hζcore _ (hBoundary _ hx.1)).self_of_nhds
  have hh := hv hx
  simpa only [hBase,hζ,one_mul] using hh

end WeightedCalderon.CriticalRegularity
