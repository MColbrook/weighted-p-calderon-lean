module

public import FiniteEuclideanLp
public import SmoothVectorQuadraticComposition
public import PowerSobolevReaction
public import PDE.Spaces.Sobolev.GraphSpace.Operators.WholeSpaceL2

/-!
# Continuous actual L2 and Euclidean L-infinity observations of vector Hm

The scalar Sobolev embedding is reused from the attributed PDEAtlas proof.
Finite coordinate assembly produces genuine Euclidean-valued Lp classes.
All observations have the actual whole-space weak-graph base representative.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GagliardoNirenberg
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n l m : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem wholeScalar_memLp_top (hm : (n : ℝ) < 2 * (m : ℝ))
    (U : WkpSpaceOn n m 2 univ) :
    MemLp (wkpBaseCoordinateCLM U : ℝ^n → ℝ) ∞ volume := by
  have hh := SobolevSpace.Product.memLp_coordinate_derivativeExponent hm
    (Nat.zero_le m) (baseIndex n 0) U
  simpa only [baseIndex_toList, List.length_nil, derivativeExponent_zero,
    DerivIndex.castOrder_baseIndex, domainMeasure, Measure.restrict_univ] using! hh

def wholeScalarInfinityLinear (hm : (n : ℝ) < 2 * (m : ℝ)) :
    WkpSpaceOn n m 2 univ →ₗ[ℝ] Lp ℝ ∞ (volume : Measure (ℝ^n)) where
  toFun U := (wholeScalar_memLp_top hm U).toLp (wkpBaseCoordinateCLM U)
  map_add' U V := by
    apply Lp.ext
    have hu := (wholeScalar_memLp_top hm U).coeFn_toLp
    have hv := (wholeScalar_memLp_top hm V).coeFn_toLp
    have huv := (wholeScalar_memLp_top hm (U+V)).coeFn_toLp
    have hadd : (wkpBaseCoordinateCLM (U+V) : ℝ^n → ℝ) =ᵐ[volume]
        (wkpBaseCoordinateCLM U : ℝ^n → ℝ) + wkpBaseCoordinateCLM V := by
      simpa only [map_add, domainMeasure, Measure.restrict_univ] using!
        Lp.coeFn_add (wkpBaseCoordinateCLM U) (wkpBaseCoordinateCLM V)
    filter_upwards [hu,hv,huv,hadd,Lp.coeFn_add
      ((wholeScalar_memLp_top hm U).toLp _) ((wholeScalar_memLp_top hm V).toLp _)]
      with x hux hvx huvx haddx hsumx
    exact huvx.trans (haddx.trans (by
      simpa only [Pi.add_apply, hux, hvx] using hsumx.symm))
  map_smul' c U := by
    apply Lp.ext
    have hu := (wholeScalar_memLp_top hm U).coeFn_toLp
    have hcu := (wholeScalar_memLp_top hm (c • U)).coeFn_toLp
    have hsmul : (wkpBaseCoordinateCLM (c • U) : ℝ^n → ℝ) =ᵐ[volume]
        c • (wkpBaseCoordinateCLM U : ℝ^n → ℝ) := by
      simpa only [map_smul, domainMeasure, Measure.restrict_univ] using!
        Lp.coeFn_smul c (wkpBaseCoordinateCLM U)
    filter_upwards [hu,hcu,hsmul,Lp.coeFn_smul c
      ((wholeScalar_memLp_top hm U).toLp _)] with x hux hcux hsmulx hsumx
    exact hcux.trans (hsmulx.trans (by
      simpa only [Pi.smul_apply, hux, RingHom.id_apply] using! hsumx.symm))

theorem exists_wholeScalarInfinity_bound (hm : (n : ℝ) < 2 * (m : ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ U : WkpSpaceOn n m 2 univ,
      ‖wholeScalarInfinityLinear hm U‖ ≤ B * ‖U‖ := by
  obtain ⟨B,hB,hbound⟩ := SobolevSpace.Product.exists_coordinate_lpNorm_bound hm
  refine ⟨B, (by linarith), ?_⟩
  intro U
  have hb := hbound 0 (Nat.zero_le m) (baseIndex n 0) U
  change ‖(wholeScalar_memLp_top hm U).toLp (wkpBaseCoordinateCLM U)‖ ≤ B * ‖U‖
  rw [Lp.norm_toLp, toReal_eLpNorm]
  simpa only [
    baseIndex_toList, List.length_nil, derivativeExponent_zero,
    DerivIndex.castOrder_baseIndex, domainMeasure, Measure.restrict_univ] using! hb

def wholeScalarInfinityCLM (hm : (n : ℝ) < 2 * (m : ℝ)) :
    WkpSpaceOn n m 2 univ →L[ℝ] Lp ℝ ∞ (volume : Measure (ℝ^n)) :=
  (wholeScalarInfinityLinear hm).mkContinuous
    (exists_wholeScalarInfinity_bound hm).choose
    (exists_wholeScalarInfinity_bound hm).choose_spec.2

theorem wholeScalarInfinityCLM_ae (hm : (n : ℝ) < 2 * (m : ℝ))
    (U : WkpSpaceOn n m 2 univ) :
    (wholeScalarInfinityCLM hm U : ℝ^n → ℝ) =ᵐ[volume] wkpBaseCoordinateCLM U :=
  (wholeScalar_memLp_top hm U).coeFn_toLp

def wholeScalarL2CLM : WkpSpaceOn n m 2 univ →L[ℝ] Lp ℝ 2 (volume : Measure (ℝ^n)) :=
  (wholeSpaceL2Equiv (n := n)).toLinearIsometry.toContinuousLinearMap.comp
    (wkpBaseCoordinateCLM (n := n) (m := m) (p := (2 : ℝ≥0∞)) (Ω := univ))

def wholeVectorObservation (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : WkpSpaceOn n m 2 univ →L[ℝ] Lp ℝ p (volume : Measure (ℝ^n))) :
    WholeVectorHs n l m →L[ℝ] Lp (ℝ^l) p (volume : Measure (ℝ^n)) :=
  (finiteEuclideanLp l p volume).comp
    (ContinuousLinearMap.pi (fun i : Fin l =>
      L.comp (PiLp.proj (𝕜 := ℝ) (p := (2 : ℝ≥0∞))
        (fun _ : Fin l => WkpSpaceOn n m 2 univ) i)))

theorem wholeVectorObservation_ae (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : WkpSpaceOn n m 2 univ →L[ℝ] Lp ℝ p (volume : Measure (ℝ^n)))
    (hL : ∀ U, (L U : ℝ^n → ℝ) =ᵐ[volume] wkpBaseCoordinateCLM U)
    (U : WholeVectorHs n l m) :
    (wholeVectorObservation p L U : ℝ^n → ℝ^l) =ᵐ[volume] wholeVectorBase U := by
  have hi : ∀ᵐ x ∂volume, ∀ i : Fin l,
      L (U.ofLp i) x = wkpBaseCoordinateCLM (U.ofLp i) x :=
    ae_all_iff.mpr (fun i => hL (U.ofLp i))
  filter_upwards [finiteEuclideanLp_ae p volume (fun i => L (U.ofLp i)),hi]
    with x hx hxi
  exact hx.trans (PiLp.ext (fun i => hxi i))

def wholeVectorL2CLM : WholeVectorHs n l m →L[ℝ] Lp (ℝ^l) 2 (volume : Measure (ℝ^n)) :=
  wholeVectorObservation 2 wholeScalarL2CLM

def wholeVectorInfinityCLM (hm : (n : ℝ) < 2 * (m : ℝ)) :
    WholeVectorHs n l m →L[ℝ] Lp (ℝ^l) ∞ (volume : Measure (ℝ^n)) :=
  wholeVectorObservation ∞ (wholeScalarInfinityCLM hm)

theorem wholeVectorL2CLM_ae (U : WholeVectorHs n l m) :
    (wholeVectorL2CLM U : ℝ^n → ℝ^l) =ᵐ[volume] wholeVectorBase U :=
  wholeVectorObservation_ae 2 wholeScalarL2CLM
    (fun V => by
      simpa only [wholeScalarL2CLM, ContinuousLinearMap.comp_apply] using!
          wholeSpaceL2Equiv_ae (wkpBaseCoordinateCLM V)) U

theorem wholeVectorInfinityCLM_ae (hm : (n : ℝ) < 2 * (m : ℝ))
    (U : WholeVectorHs n l m) :
    (wholeVectorInfinityCLM hm U : ℝ^n → ℝ^l) =ᵐ[volume] wholeVectorBase U :=
  wholeVectorObservation_ae ∞ (wholeScalarInfinityCLM hm)
    (wholeScalarInfinityCLM_ae hm) U


end

end WeightedCalderon.Nonlinear
