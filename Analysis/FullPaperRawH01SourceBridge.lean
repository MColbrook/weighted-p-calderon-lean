module
public import FullPaperH01SourceBridge
/-! Every raw full H1-zero-trace pair gives its UNIQUE genuine pure H01 graph
on ANY open set. No smooth-domain/atlas/boundedness hypothesis is added.
Actual native weak graph realization, simultaneous compact-test zero closure,
proved exponent casts and weak graph uniqueness are reused with attribution
from PDEAtlas and FullPaperH01SourceBridge. Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set Filter MeasureTheory WeightedCalderon SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem exists_unique_H01_of_memW12_hasZeroTrace {n : ℕ}
    (Omega : TopologicalSpace.Opens (Space n))
    (u : Space n → ℝ) (g : Space n → Space n)
    (hu : MemW1p Omega 2 u g) (hz : HasZeroTrace Omega 2 u g) :
    ∃! U : H01 Omega,
      h01Base U =ᵐ[domainMeasure Omega] u ∧
        h01Gradient U =ᵐ[domainMeasure Omega] g := by
  let hN := (memW1p_iff_source Omega 2 u g).mp hu
  have hzNative : WeakProblem.HasZeroTrace Omega 2 u g :=
    (zeroTrace_iff_source Omega 2 u g).mp hz
  have hZero := (WeakProblem.hasZeroTrace_iff_atlasW0 hN).mp hzNative
  let hTwo : ENNReal.ofReal (2 : ℝ)=(2 : ENNReal) := by norm_num
  let N := WeakProblem.sobolevExponentCast (Omega : Set (Space n)) hTwo hN.toAtlasSobolev
  have hZeroN : N∈(wkp0SubmoduleOn (n := n) (k := 1) (p := (2 : ENNReal))
      (Ω := (Omega : Set (Space n)))).toSubmodule :=
    (native_exponentCast_mem_zero_iff (Omega : Set (Space n)) hTwo
      hN.toAtlasSobolev).mpr hZero
  let W : Wkp0SpaceOn n 1 (2 : ENNReal) (Omega : Set (Space n)) := ⟨N,hZeroN⟩
  have hbase : h01Base (ofNativeH01 W) =ᵐ[domainMeasure Omega] u := by
    rw [h01Base_eq_native,toNative_ofNative_H01]
    change (wkpBaseCoordinateCLM (WeakProblem.sobolevExponentCast
      (Omega : Set (Space n)) hTwo hN.toAtlasSobolev) : Space n → ℝ)
        =ᵐ[domainMeasure Omega] u
    rw [native_exponentCast_base_eq]
    exact hN.toAtlasSobolev_value_ae
  have hgrad : h01Gradient (ofNativeH01 W) =ᵐ[domainMeasure Omega] g := by
    have hRead := h1Gradient_eq_native_ae (ofNativeH01 W).val
    change h01Gradient (ofNativeH01 W) =ᵐ[domainMeasure Omega]
      (wkpGradientCLM (toNativeH01 (ofNativeH01 W)).val : Space n → Space n) at hRead
    rw [toNative_ofNative_H01] at hRead
    apply hRead.trans
    change (wkpGradientCLM (WeakProblem.sobolevExponentCast
      (Omega : Set (Space n)) hTwo hN.toAtlasSobolev) : Space n → Space n)
        =ᵐ[domainMeasure Omega] g
    rw [native_exponentCast_gradient_eq]
    exact hN.toAtlasSobolev_gradient_ae
  refine ⟨ofNativeH01 W,⟨hbase,hgrad⟩,?_⟩
  rintro V ⟨hVbase,_hVgrad⟩
  have hEq : toNativeH01 V=toNativeH01 (ofNativeH01 W) := by
    apply Subtype.ext
    apply WkpSpaceOn.ext_of_base_ae Omega.isOpen
    change h01Base V =ᵐ[domainMeasure Omega] h01Base (ofNativeH01 W)
    exact hVbase.trans hbase.symm
  simpa only [ofNative_toNative_H01] using
    congrArg (fun Z => ofNativeH01 Z) hEq

end PalomarPaper
end
