module

public import NativeH10ExponentUpgrade
public import CappedMinimumExponent
public import PDE.Spaces.Sobolev.GraphSpace.Operators.Gradient

/-!
# The actual affine original-p graph from its minimum-exponent limit

A true native W1,min(p,2) scalar with actual Lp weak gradient and the
correct affine minimum-exponent trace is upgraded to the original W1p
space with that same trace. For p>2 the scalar Lp membership and true
zero trace are conclusions of the independently proved H10 upgrade.
No higher scalar or trace certificate is assumed. The actual Sobolev
rows, and hence the actual Euclidean gradient, are preserved a.e.
Reuse: PDEAtlas Team's pinned Apache-2.0 graph projections; Mathlib Lp.
The H10/exponent/trace upgrade was proved by Codex AI.
New affine assembly: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem native_gradient_eq_ae_of_coordinate_eq_ae {n : ℕ} {r s : ENNReal}
    [Fact (1 ≤ r)] [Fact (1 ≤ s)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (U : WkpSpaceOn n 1 r Ω) (V : WkpSpaceOn n 1 s Ω)
    (hrow : ∀ b : DerivIndex n 1,
      (wkpCoordinateCLM b U : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
        (wkpCoordinateCLM b V : EuclideanSpace ℝ (Fin n) → ℝ)) :
    (wkpGradientCLM U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n Ω] wkpGradientCLM V := by
  have hr : ∀ᵐ x ∂domainMeasure n Ω, ∀ i : Fin n,
      wkpCoordinateCLM (singleDerivIndex n i) U x = wkpCoordinateCLM (singleDerivIndex n i) V x :=
    ae_all_iff.mpr (fun i => hrow (singleDerivIndex n i))
  filter_upwards [wkpGradientCLM_apply_ae U, wkpGradientCLM_apply_ae V, hr] with x hu hv h
  ext i
  exact (hu i).trans ((h i).trans (hv i).symm)

theorem native_firstCoordinate_memLp_of_gradient_memLp {n : ℕ} {r s : ENNReal}
    [Fact (1 ≤ r)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (U : WkpSpaceOn n 1 r Ω)
    (hU : MemLp (fun x => wkpGradientCLM U x) s (domainMeasure n Ω)) (i : Fin n) :
    MemLp (wkpCoordinateCLM (singleDerivIndex n i) U : EuclideanSpace ℝ (Fin n) → ℝ)
      s (domainMeasure n Ω) := by
  have hi : MemLp (fun x => wkpGradientCLM U x i) s (domainMeasure n Ω) := by
    simpa only [Function.comp_def, EuclideanSpace.proj, PiLp.proj_apply] using
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp_memLp' hU
  apply (memLp_congr_ae ?_).mp hi
  filter_upwards [wkpGradientCLM_apply_ae U] with x hx
  exact hx i

theorem exists_native_affine_minimum_exponent_upgrade {m : ℕ} (hn : 2 ≤ m+1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    [Boundary.C1ExtensionAtlas (m+1) Ω] [IsFiniteMeasure (domainMeasure (m+1) Ω)]
    (hΩb : Bornology.IsBounded Ω) (p : ℝ) (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (Q W : WkpSpaceOn (m+1) 1 (cappedMinimumExponent p) Ω)
    (P : WkpSpaceOn (m+1) 1 (ENNReal.ofReal p) Ω)
    (hPQ : ∀ b : DerivIndex (m+1) 1,
      (wkpCoordinateCLM b P : EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[domainMeasure (m+1) Ω]
        (wkpCoordinateCLM b Q : EuclideanSpace ℝ (Fin (m+1)) → ℝ))
    (hW0 : W-Q ∈ wkp0SubmoduleOn (n := m+1) (k := 1)
      (p := (cappedMinimumExponent p : ENNReal)) (Ω := Ω))
    (hgrad : MemLp (fun x => wkpGradientCLM W x) (ENNReal.ofReal p) (domainMeasure (m+1) Ω)) :
    ∃ V : WkpSpaceOn (m+1) 1 (ENNReal.ofReal p) Ω,
      V-P ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := ENNReal.ofReal p) (Ω := Ω) ∧
      ∀ b : DerivIndex (m+1) 1,
        (wkpCoordinateCLM b V : EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[domainMeasure (m+1) Ω]
          (wkpCoordinateCLM b W : EuclideanSpace ℝ (Fin (m+1)) → ℝ) := by
  classical
  by_cases hp2 : p ≤ 2
  · have he : (cappedMinimumExponent p : ENNReal) = ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_coe_nnreal, cappedMinimumExponent_coe p hp, min_eq_left hp2]
    let V := WkpSpaceOn.congrExponent he (m+1) 1 Ω W
    let Qp := WkpSpaceOn.congrExponent he (m+1) 1 Ω Q
    have hQp : Qp = P := by
      apply Subtype.ext
      apply PiLp.ext
      intro b
      apply Lp.ext
      change (wkpCoordinateCLM b Qp : EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[domainMeasure (m+1) Ω]
        (wkpCoordinateCLM b P : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      rw [WkpSpaceOn.coordinate_congrExponent he Q b]
      exact (hPQ b).symm
    have hsub : V-Qp = WkpSpaceOn.congrExponent he (m+1) 1 Ω (W-Q) := by
      apply Subtype.ext
      apply PiLp.ext
      intro b
      apply Lp.ext
      change (wkpCoordinateCLM b (V-Qp) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) Ω]
          (wkpCoordinateCLM b (WkpSpaceOn.congrExponent he (m+1) 1 Ω (W-Q)) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      rw [map_sub, WkpSpaceOn.coordinate_congrExponent he (W-Q) b, map_sub]
      have hv : (wkpCoordinateCLM b V : EuclideanSpace ℝ (Fin (m+1)) → ℝ) =
          (wkpCoordinateCLM b W : EuclideanSpace ℝ (Fin (m+1)) → ℝ) :=
        WkpSpaceOn.coordinate_congrExponent he W b
      have hq : (wkpCoordinateCLM b Qp : EuclideanSpace ℝ (Fin (m+1)) → ℝ) =
          (wkpCoordinateCLM b Q : EuclideanSpace ℝ (Fin (m+1)) → ℝ) :=
        WkpSpaceOn.coordinate_congrExponent he Q b
      filter_upwards [Lp.coeFn_sub (wkpCoordinateCLM b V) (wkpCoordinateCLM b Qp),
        Lp.coeFn_sub (wkpCoordinateCLM b W) (wkpCoordinateCLM b Q)] with x hx hy
      simp only [Pi.sub_apply, hv, hq] at hx hy
      exact hx.trans hy.symm
    refine ⟨V, ?_, fun b => ?_⟩
    · rw [← hQp, hsub]
      exact (native_zeroTrace_congrExponent he (W-Q)).mpr hW0
    · rw [WkpSpaceOn.coordinate_congrExponent he W b]
  · have hp2' : 2 < p := lt_of_not_ge hp2
    have he : (cappedMinimumExponent p : ENNReal) = 2 := by
      rw [← ENNReal.ofReal_coe_nnreal, cappedMinimumExponent_coe p hp, min_eq_right hp2'.le]
      norm_num
    let T2 := WkpSpaceOn.congrExponent he (m+1) 1 Ω (W-Q)
    have hT20 : T2 ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := Ω) :=
      (native_zeroTrace_congrExponent he (W-Q)).mpr hW0
    have hTrow (b : DerivIndex (m+1) 1) :
        (wkpCoordinateCLM b T2 : EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[domainMeasure (m+1) Ω]
          (fun x => wkpCoordinateCLM b W x - wkpCoordinateCLM b P x) := by
      rw [WkpSpaceOn.coordinate_congrExponent he (W-Q) b, map_sub]
      filter_upwards [Lp.coeFn_sub (wkpCoordinateCLM b W) (wkpCoordinateCLM b Q), hPQ b] with x hx hq
      simpa only [Pi.sub_apply, hq] using hx
    let q := Real.toNNReal p
    have hq : (2 : NNReal) ≤ q := by
      exact_mod_cast (show (2 : ℝ) ≤ (q : ℝ) by
        simpa only [q, Real.coe_toNNReal _ (by linarith : 0 ≤ p)] using hp2'.le)
    have heq : (q : ENNReal) = ENNReal.ofReal p := by rfl
    letI : Fact (1 ≤ (q : ENNReal)) := ⟨by rw [heq]; exact Fact.out⟩
    have htmem (i : Fin (m+1)) :
        MemLp (wkpCoordinateCLM (singleDerivIndex (m+1) i) T2 : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
          q (domainMeasure (m+1) Ω) := by
      have hw := native_firstCoordinate_memLp_of_gradient_memLp W hgrad i
      have hm := hw.sub (Lp.memLp (wkpCoordinateCLM (singleDerivIndex (m+1) i) P))
      rw [heq]
      exact (memLp_congr_ae (hTrow _).symm).mp hm
    obtain ⟨Z,hZ⟩ := exists_higher_native_zeroTrace_of_H10_derivatives hn hΩb q hq ⟨T2,hT20⟩ htmem
    let Zp := WkpSpaceOn.congrExponent heq (m+1) 1 Ω Z.val
    have hZp : Zp ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := ENNReal.ofReal p) (Ω := Ω) :=
      (native_zeroTrace_congrExponent heq Z.val).mpr Z.property
    refine ⟨Zp+P, by simpa only [add_sub_cancel_right] using hZp, fun b => ?_⟩
    rw [map_add]
    have hz : (wkpCoordinateCLM b Zp : EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[domainMeasure (m+1) Ω]
        (fun x => wkpCoordinateCLM b W x - wkpCoordinateCLM b P x) := by
      rw [WkpSpaceOn.coordinate_congrExponent heq Z.val b]
      exact (hZ b).trans (hTrow b)
    filter_upwards [Lp.coeFn_add (wkpCoordinateCLM b Zp) (wkpCoordinateCLM b P), hz] with x hx hzx
    rw [hx]
    simp only [Pi.add_apply, hzx]
    exact sub_add_cancel _ _


end WeightedCalderon.CriticalRegularity
