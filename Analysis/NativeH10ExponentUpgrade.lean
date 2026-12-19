module

public import NativeGradientExponent
public import NativeExponentTrace
public import PDE.Spaces.Sobolev.Boundary.ZeroTrace.WkpExtensionByZero
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Actual higher-exponent zero-trace graph from H10 and Lp weak derivatives

The higher scalar integrability is derived from the genuine H10 zero
extension and its literal higher-integrability weak derivatives.
The true native graph is reconstructed with those same rows.
The independently stated geometric trace compatibility then upgrades
zero trace. No higher-exponent scalar or trace certificate is assumed.
PDEAtlas Team's pinned Apache-2.0 zero extension, native weak-row
constructor and trace kernel are reused with Mathlib indicator calculus.
New assembly: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.ZeroTrace
open scoped ENNReal Sobolev Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem native_zeroTrace_congrExponent {n k : ℕ} {r s : ENNReal}
    [Fact (1 ≤ r)] [Fact (1 ≤ s)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (h : r = s) (T : WkpSpaceOn n k r Ω) :
    WkpSpaceOn.congrExponent h n k Ω T ∈
        wkp0SubmoduleOn (n := n) (k := k) (p := s) (Ω := Ω) ↔
      T ∈ wkp0SubmoduleOn (n := n) (k := k) (p := r) (Ω := Ω) := by
  subst s
  rfl

theorem exists_higher_native_graph_of_H10_derivatives
    {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (q : NNReal) (hq : 1 ≤ q) [Fact (1 ≤ (q : ENNReal))]
    (U : Wkp0SpaceOn n 1 2 Ω)
    (hgrad : ∀ i : Fin n,
      MemLp (wkpCoordinateCLM (singleDerivIndex n i) U.val : EuclideanSpace ℝ (Fin n) → ℝ)
        q (domainMeasure n Ω)) :
    ∃ V : WkpSpaceOn n 1 q Ω, ∀ b : DerivIndex n 1,
      (wkpCoordinateCLM b V : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
        (wkpCoordinateCLM b U.val : EuclideanSpace ℝ (Fin n) → ℝ) := by
  classical
  let d : DerivIndex n 1 → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun b => wkpCoordinateCLM b U.val
  let Z := zeroExtendWkp0 hΩ.measurableSet U
  let f : EuclideanSpace ℝ (Fin n) → ℝ := Ω.indicator (d (baseIndex n 1))
  let g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i => Ω.indicator (d (singleDerivIndex n i))
  have hZ (b : DerivIndex n 1) :
      (wkpCoordinateCLM b Z : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] Ω.indicator (d b) :=
    zeroExtendWkp0_coordinate_apply_ae hΩ.measurableSet U b
  have hf : MemLp f 2 volume := (memLp_congr_ae (hZ (baseIndex n 1))).mp (by
    simpa only [domainMeasure, Measure.restrict_univ] using
      Lp.memLp (wkpCoordinateCLM (baseIndex n 1) Z))
  have hfc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact hΩb.isCompact_closure
    intro x hx
    apply subset_closure
    by_contra hxΩ
    exact hx (by simp only [f, indicator_of_notMem hxΩ])
  have hg (i : Fin n) : MemLp (g i) q volume := by
    exact (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr (hgrad i)
  have hw (i : Fin n) : HasWeakDerivativeOn (n := n) univ [i] f (g i) := by
    have hb :
        (wkpCoordinateCLM (baseIndex n 1) Z : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[domainMeasure n univ] f := by
      simpa only [domainMeasure, Measure.restrict_univ] using hZ (baseIndex n 1)
    have hi :
        (wkpCoordinateCLM (singleDerivIndex n i) Z : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[domainMeasure n univ] g i := by
      simpa only [domainMeasure, Measure.restrict_univ] using hZ (singleDerivIndex n i)
    exact (hasWeakDerivativeOn_congr_ae hb hi).mp
      (by simpa only [wkpCoordinateCLM_apply, firstDerivIndex_one] using
        Z.property.hasWeakDerivativeOn_first (by norm_num) i)
  have hfp := memLp_of_compactSupport_weak_gradient hn q hq f hf hfc g hg hw
  have hbase : f =ᵐ[domainMeasure n Ω] d (baseIndex n 1) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact indicator_of_mem hx _
  have hm (b : DerivIndex n 1) : MemLp (d b) q (domainMeasure n Ω) := by
    rcases b.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨i,rfl⟩
    · exact (memLp_congr_ae hbase).mp (hfp.mono_measure Measure.restrict_le_self)
    · exact hgrad i
  let V : WkpSpaceOn n 1 q Ω := mkWkpSpaceOnOfWeakDerivatives
    (d (baseIndex n 1)) d rfl hm (fun b => U.val.property b)
  refine ⟨V,fun b => ?_⟩
  exact mkWkpSpaceOnOfWeakDerivatives_apply_ae
    (d (baseIndex n 1)) d rfl hm (fun b => U.val.property b) b

theorem exists_higher_native_zeroTrace_of_H10_derivatives
    {m : ℕ} (hn : 2 ≤ m+1) {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    [Boundary.C1ExtensionAtlas (m+1) Ω]
    [IsFiniteMeasure (domainMeasure (m+1) Ω)]
    (hΩb : Bornology.IsBounded Ω)
    (q : NNReal) (hq : 2 ≤ q) [Fact (1 ≤ (q : ENNReal))]
    (U : Wkp0SpaceOn (m+1) 1 2 Ω)
    (hgrad : ∀ i : Fin (m+1),
      MemLp (wkpCoordinateCLM (singleDerivIndex (m+1) i) U.val :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ) q (domainMeasure (m+1) Ω)) :
    ∃ V : Wkp0SpaceOn (m+1) 1 q Ω, ∀ b : DerivIndex (m+1) 1,
      (wkpCoordinateCLM b V.val : EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[domainMeasure (m+1) Ω]
        (wkpCoordinateCLM b U.val : EuclideanSpace ℝ (Fin (m+1)) → ℝ) := by
  have hq1 : (1 : NNReal) ≤ q := le_trans (by norm_num) hq
  obtain ⟨V,hV⟩ := exists_higher_native_graph_of_H10_derivatives hn
    (Boundary.C1ExtensionAtlas.isOpen (n := m+1) (Ω := Ω)) hΩb q hq1 U hgrad
  have h2q : (2 : ENNReal) ≤ q := by exact_mod_cast hq
  have hlow : lowerExponentOfFiniteMeasureCLM h2q V = U.val := by
    apply Subtype.ext
    apply PiLp.ext
    intro b
    apply Lp.ext
    exact (lowerExponentOfFiniteMeasure_apply_ae h2q V b).trans (hV b)
  letI : Fact (1 ≤ ENNReal.ofReal (q : ℝ)) := ⟨by simpa using (Fact.out : (1 : ENNReal) ≤ q)⟩
  have hqr : (q : ENNReal) = ENNReal.ofReal (q : ℝ) :=
    ENNReal.ofReal_coe_nnreal.symm
  have hr2 : ENNReal.ofReal (2 : ℝ) = (2 : ENNReal) := ENNReal.ofReal_ofNat 2
  let Vp := WkpSpaceOn.congrExponent hqr (m+1) 1 Ω V
  have hreal : (2 : ℝ) ≤ q := by exact_mod_cast hq
  let T := lowerExponentOfFiniteMeasureCLM (ENNReal.ofReal_le_ofReal hreal) Vp
  let T2 := WkpSpaceOn.congrExponent hr2 (m+1) 1 Ω T
  have hT2 : T2 = U.val := by
    apply Subtype.ext
    apply PiLp.ext
    intro b
    apply Lp.ext
    change (wkpCoordinateCLM b T2 : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) Ω]
        (wkpCoordinateCLM b U.val : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    rw [show (wkpCoordinateCLM b T2 : EuclideanSpace ℝ (Fin (m+1)) → ℝ) =
        (wkpCoordinateCLM b T : EuclideanSpace ℝ (Fin (m+1)) → ℝ) from
      WkpSpaceOn.coordinate_congrExponent hr2 T b]
    have ht := lowerExponentOfFiniteMeasure_apply_ae
      (ENNReal.ofReal_le_ofReal hreal) Vp b
    have hc : (wkpCoordinateCLM b Vp : EuclideanSpace ℝ (Fin (m+1)) → ℝ) =
        (wkpCoordinateCLM b V : EuclideanSpace ℝ (Fin (m+1)) → ℝ) :=
      WkpSpaceOn.coordinate_congrExponent hqr V b
    change (wkpCoordinateCLM b T : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) Ω]
        (wkpCoordinateCLM b Vp : EuclideanSpace ℝ (Fin (m+1)) → ℝ) at ht
    rw [hc] at ht
    exact ht.trans (hV b)
  have hT20 : T2 ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := Ω) := by
    rw [hT2]
    exact U.property
  have hT0 := (native_zeroTrace_congrExponent hr2 T).mp hT20
  have hVp0 := (native_zeroTrace_iff_lowerExponent (Ω := Ω) (q : ℝ) 2 hreal Vp).mpr hT0
  have hV0 : V ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := (q : ENNReal)) (Ω := Ω) :=
    (native_zeroTrace_congrExponent hqr V).mp hVp0
  exact ⟨⟨V,hV0⟩,hV⟩

end WeightedCalderon.CriticalRegularity
