module

public import NativeSuperlevelRestriction

/-!
# Actual doubly truncated negative native states

The difference `(mu-u)+ - (nu-u)+` is an actual H1 state. Its true base
representative is the capped negative part, and its actual derivative
vanishes outside the positive strip nu <= u < mu. On the lower set
u <= nu its value is exactly mu-nu. This permits relative ellipticity
only on the genuine positive derivative strip, without falsely extending
it to zero-gradient regions.
Author: Codex AI; reuse pinned PDEAtlas actual
native positive-part composition and its weak derivative theorem.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

def nativeLowerTruncation {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (k : ℝ) : WkpSpaceOn n 1 2 V :=
  lipschitzCompositionOn hV.isOpen Lp.lipschitzWith_pos_part (wkpConstant k-u)

def nativeNegativeStrip {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (ν μ : ℝ) : WkpSpaceOn n 1 2 V :=
  nativeLowerTruncation u μ-nativeLowerTruncation u ν

theorem native_constant_sub_base_ae {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (k : ℝ) :
    (wkpBaseCoordinateCLM (wkpConstant k-u) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n V] fun x => k-wkpBaseCoordinateCLM u x := by
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (wkpBaseCoordinateCLM (wkpConstant k)) (wkpBaseCoordinateCLM u),
    wkpConstant_base_ae (n := n) (p := 2) (Ω := V) k] with x hx hk
  exact hx.trans (congrArg (· - wkpBaseCoordinateCLM u x) hk)

theorem nativeLowerTruncation_base_ae {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (k : ℝ) :
    (wkpBaseCoordinateCLM (nativeLowerTruncation u k) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n V] fun x => max (k-wkpBaseCoordinateCLM u x) 0 :=
  (lipschitzCompositionOn_base_ae hV.isOpen Lp.lipschitzWith_pos_part
    (wkpConstant k-u)).trans ((native_constant_sub_base_ae u k).fun_comp (fun s => max s 0))

theorem nativeLowerTruncation_derivative_ae {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (k : ℝ) (i : Fin n) :
    (wkpCoordinateCLM (singleDerivIndex n i) (nativeLowerTruncation u k) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n V] fun x => if wkpBaseCoordinateCLM u x < k then
        -wkpCoordinateCLM (singleDerivIndex n i) u x else 0 := by
  have hd : (wkpCoordinateCLM (singleDerivIndex n i) (wkpConstant k-u) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n V] fun x => -wkpCoordinateCLM (singleDerivIndex n i) u x := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (wkpCoordinateCLM (singleDerivIndex n i) (wkpConstant k))
        (wkpCoordinateCLM (singleDerivIndex n i) u),
      wkpConstant_deriv_ae (n := n) (p := 2) (Ω := V) k i] with x hx hconst
    exact hx.trans ((congrArg (· - wkpCoordinateCLM (singleDerivIndex n i) u x) hconst).trans (zero_sub _))
  filter_upwards [lipschitzCompositionOn_posPart_derivative_ae (wkpConstant k-u) i,
    native_constant_sub_base_ae u k,hd] with x hx hbase hder
  change wkpCoordinateCLM (singleDerivIndex n i) (nativeLowerTruncation u k) x =
    (if 0 < wkpBaseCoordinateCLM (wkpConstant k-u) x then
      wkpCoordinateCLM (singleDerivIndex n i) (wkpConstant k-u) x else 0) at hx
  rw [hx,hbase,hder]
  simp only [sub_pos]

theorem nativeNegativeStrip_base_ae {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (ν μ : ℝ) :
    (wkpBaseCoordinateCLM (nativeNegativeStrip u ν μ) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n V] fun x => max (μ-wkpBaseCoordinateCLM u x) 0-max (ν-wkpBaseCoordinateCLM u x) 0 := by
  change (wkpBaseCoordinateCLM (nativeLowerTruncation u μ-nativeLowerTruncation u ν) :
    EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V] _
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (wkpBaseCoordinateCLM (nativeLowerTruncation u μ))
    (wkpBaseCoordinateCLM (nativeLowerTruncation u ν)),
    nativeLowerTruncation_base_ae u μ,nativeLowerTruncation_base_ae u ν] with x hx hμ hν
  exact hx.trans (congrArg₂ (· - ·) hμ hν)

theorem nativeNegativeStrip_derivative_ae {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (ν μ : ℝ) (hνμ : ν ≤ μ) (i : Fin n) :
    (wkpCoordinateCLM (singleDerivIndex n i) (nativeNegativeStrip u ν μ) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n V] fun x => if ν ≤ wkpBaseCoordinateCLM u x ∧ wkpBaseCoordinateCLM u x < μ then
        -wkpCoordinateCLM (singleDerivIndex n i) u x else 0 := by
  change (wkpCoordinateCLM (singleDerivIndex n i) (nativeLowerTruncation u μ-nativeLowerTruncation u ν) :
    EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V] _
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (wkpCoordinateCLM (singleDerivIndex n i) (nativeLowerTruncation u μ))
    (wkpCoordinateCLM (singleDerivIndex n i) (nativeLowerTruncation u ν)),
    nativeLowerTruncation_derivative_ae u μ i,nativeLowerTruncation_derivative_ae u ν i] with x hx hμ hν
  rw [hx]
  simp only [Pi.sub_apply]
  rw [hμ,hν]
  by_cases hvν : wkpBaseCoordinateCLM u x < ν
  · have hvμ := hvν.trans_le hνμ
    simp only [if_pos hvν,if_pos hvμ,not_le.mpr hvν,false_and,if_false,sub_self]
  · have hνv := le_of_not_gt hvν
    by_cases hvμ : wkpBaseCoordinateCLM u x < μ
    · simp only [if_pos hvμ,if_neg hvν,hνv,true_and,sub_zero]
    · have hnot : ¬(ν ≤ wkpBaseCoordinateCLM u x ∧ wkpBaseCoordinateCLM u x < μ) := fun h => hvμ h.2
      simp only [if_neg hvμ,if_neg hvν,if_neg hnot,sub_self]

theorem nativeNegativeStrip_bounds_ae {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (ν μ : ℝ) (hνμ : ν ≤ μ) :
    ∀ᵐ x ∂domainMeasure n V,
      0 ≤ wkpBaseCoordinateCLM (nativeNegativeStrip u ν μ) x ∧
      wkpBaseCoordinateCLM (nativeNegativeStrip u ν μ) x ≤ μ-ν ∧
      (wkpBaseCoordinateCLM u x ≤ ν → wkpBaseCoordinateCLM (nativeNegativeStrip u ν μ) x=μ-ν) ∧
      (μ ≤ wkpBaseCoordinateCLM u x → wkpBaseCoordinateCLM (nativeNegativeStrip u ν μ) x=0) := by
  filter_upwards [nativeNegativeStrip_base_ae u ν μ] with x hx
  rw [hx]
  by_cases hν : wkpBaseCoordinateCLM u x ≤ ν
  · rw [max_eq_left (sub_nonneg.mpr (hν.trans hνμ)),max_eq_left (sub_nonneg.mpr hν)]
    constructor
    · linarith
    constructor
    · linarith
    constructor
    · intro _; ring
    · intro hμ; have he : μ=ν := le_antisymm (hμ.trans hν) hνμ; linarith
  · have hν' := le_of_not_ge hν
    rw [max_eq_right (sub_nonpos.mpr hν')]
    by_cases hμ : wkpBaseCoordinateCLM u x ≤ μ
    · rw [max_eq_left (sub_nonneg.mpr hμ)]
      constructor
      · linarith
      constructor
      · linarith
      constructor
      · intro hh; exact (hν hh).elim
      · intro hh; linarith
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hμ)),sub_zero]
      refine ⟨le_rfl,sub_nonneg.mpr hνμ,?_,?_⟩
      · intro hh; exact (hν hh).elim
      · intro _; rfl


end WeightedCalderon.CriticalRegularity
