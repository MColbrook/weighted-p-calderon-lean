module

public import CappedInteriorCutoffH2
public import CappedNativeBoundaryH2
public import GeometricBoundary
public import LocalWeightApproximation
public import FiniteEuclideanLp

/-!
# Every fixed-cap source weak Dirichlet state has an actual global H2 graph

The true interior partition cutoff and finitely many actual boundary-chart
cutoffs construct H2 pieces of the already chosen native H1 unknown.  Their
finite sum and the actual partition identity identify its original base
AE; genuine weak-derivative uniqueness identifies the lower H1 graph
EXACTLY.  Source smooth boundary and local positive gamma construct every
atlas/log-extension premise.  No H2 unknown, local regularity or extension
certificate is supplied.  No uniform-in-cap H2 norm is asserted.
Author: Codex AI.  Reuse: attributed PDEAtlas Team
Apache-2.0 native graph/partition/cutoff tools; actual capped interior and
boundary H2, actual source logarithmic extension, Mathlib finite sums.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

 theorem exists_weighted_capped_global_H2 {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω)
    (hE : ∀ a,ContDiff ℝ 2 (fun x => A.chart a x))
    (hEi : ∀ a,ContDiff ℝ 2 (fun y => (A.chart a).symm y))
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ ∞ f)
    (G U : WkpSpaceOn n 1 2 Ω)
    (hG : (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[SobolevSpace.domainMeasure n Ω] f)
    (htrace : U-G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω))
    (hweak : ∀ v : Wkp0SpaceOn n 1 2 Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v) (SobolevSpace.domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x ∂SobolevSpace.domainMeasure n Ω)=0) :
    ∃ W : WkpSpaceOn n 2 2 Ω,lowerOrderCLM (by omega : 1 ≤ 2) W=U := by
  classical
  obtain ⟨W0,hW0⟩ := exists_weighted_capped_interior_cutoff_H2 A.isOpen A.bounded
    A.interiorCutoff A.interiorCutoff_support p ε L hp hε hL b hb hbc U hweak
  have hpieces (a : Fin A.N) : ∃ W : WkpSpaceOn n 2 2 Ω,
      (baseRepresentative W : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[SobolevSpace.domainMeasure n Ω]
        fun x => (A.boundaryCutoff a).toFun x*wkpBaseCoordinateCLM U x :=
    exists_weighted_capped_physical_boundary_H2 A A.bounded a (hE a) (hEi a)
      (A.boundaryCutoff a) (A.boundaryCutoff_support a) p ε L hp hε hL b hb hbc
        f hf G hG U htrace hweak
  choose W hW using hpieces
  let Y : WkpSpaceOn n 2 2 Ω := W0+∑ a : Fin A.N,W a
  have hY : (baseRepresentative Y : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n Ω] wkpBaseCoordinateCLM U := by
    change (wkpBaseCoordinateCLM (W0+∑ a : Fin A.N,W a) : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[_] _
    rw [map_add,map_sum]
    have hsum := WeightedCalderon.Nonlinear.finite_Lp_sum_coe_ae Finset.univ
      (fun a : Fin A.N => wkpBaseCoordinateCLM (W a))
    filter_upwards [Lp.coeFn_add (wkpBaseCoordinateCLM W0)
      (∑ a : Fin A.N,wkpBaseCoordinateCLM (W a)),hsum,hW0,ae_all_iff.mpr hW,
      ae_restrict_mem (μ := volume) A.isOpen.measurableSet] with x hadd hs h0 hi hx
    change wkpBaseCoordinateCLM W0 x=A.interiorCutoff.toFun x*wkpBaseCoordinateCLM U x at h0
    change ∀ a : Fin A.N,wkpBaseCoordinateCLM (W a) x=
      (A.boundaryCutoff a).toFun x*wkpBaseCoordinateCLM U x at hi
    rw [hadd,Pi.add_apply,hs,h0]
    have hsum' : (∑ a : Fin A.N,wkpBaseCoordinateCLM (W a) x)=
        ∑ a : Fin A.N,(A.boundaryCutoff a).toFun x*wkpBaseCoordinateCLM U x :=
      Finset.sum_congr rfl fun a _ => hi a
    rw [hsum',← Finset.sum_mul,← add_mul,A.cutoff_sum_eq_one x hx,one_mul]
  refine ⟨Y,?_⟩
  apply WkpSpaceOn.ext_of_base_ae A.isOpen
  change (baseRepresentative (lowerOrderCLM (by omega : 1 ≤ 2) Y) : EuclideanSpace ℝ (Fin n) → ℝ)
    =ᵐ[SobolevSpace.domainMeasure n Ω] baseRepresentative U
  rw [baseRepresentative_lowerOrderCLM]
  exact hY

 theorem exists_actual_original_weight_capped_global_H2 {n : ℕ} [Fact (0 < n)]
    (D : SmoothBoundedDomain n) (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f)
    (G U : WkpSpaceOn n 1 2 (D.carrier : Set (Space n)))
    (hG : (wkpBaseCoordinateCLM G : Space n → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (D.carrier : Set (Space n))] f)
    (htrace : U-G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := (D.carrier : Set (Space n))))
    (hweak : ∀ v : Wkp0SpaceOn n 1 2 (D.carrier : Set (Space n)),
      Integrable (nativeCappedFluxPair p γ ε L U v) (SobolevSpace.domainMeasure n (D.carrier : Set (Space n))) ∧
        (∫ x,nativeCappedFluxPair p γ ε L U v x ∂SobolevSpace.domainMeasure n (D.carrier : Set (Space n)))=0) :
    ∃ W : WkpSpaceOn n 2 2 (D.carrier : Set (Space n)),lowerOrderCLM (by omega : 1 ≤ 2) W=U := by
  obtain ⟨A,hA,hAi⟩ := D.smoothBoundary.hasContDiffGraphBoundary.exists_c1ExtensionAtlas
    (by simp) D.carrier.isOpen D.bounded
  obtain ⟨b,V,hb,hbc,hV,hclV,heq⟩ := Profile.exists_smoothPositiveWeight_compact_log_extension
    D.carrier γ hγ (closure (D.carrier : Set (Space n))) D.bounded.isCompact_closure (subset_refl _)
  apply exists_weighted_capped_global_H2 A (fun a => (hA a).of_le (by simp))
    (fun a => (hAi a).of_le (by simp)) p ε L hp hε hL b hb hbc f hf G U hG htrace
  have hweight : (fun x => Real.exp (b x))
      =ᵐ[SobolevSpace.domainMeasure n (D.carrier : Set (Space n))] γ := by
    filter_upwards [ae_restrict_mem (μ := volume) D.carrier.isOpen.measurableSet] with x hx
    exact heq x (hclV (subset_closure hx))
  intro Z
  have hpairs : nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z
      =ᵐ[SobolevSpace.domainMeasure n (D.carrier : Set (Space n))] nativeCappedFluxPair p γ ε L U Z := by
    filter_upwards [hweight] with x hx
    simp only [nativeCappedFluxPair,hx]
  exact ⟨(hweak Z).1.congr hpairs.symm,(integral_congr_ae hpairs).trans (hweak Z).2⟩

end WeightedCalderon.CriticalRegularity
